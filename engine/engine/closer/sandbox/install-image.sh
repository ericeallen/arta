#!/usr/bin/env bash
# Installs a closer image: copies the named files under DIR and writes IMAGE.manifest, whose
# SHA-256 is the image digest the launcher requires. Prints the digest.
#   install-image.sh DIR SRC:REL [SRC:REL ...]
#   install-image.sh DIR - < PAIRS        (one SRC:REL per line, for images too large for argv)
# With ARTA_INSTALL_LINK=1, files are hard-linked from their sources (same file system, sources
# read-only), so reinstalling over a previous image's data does not copy it.
#
# DIR appears whole or not at all. The image is built in a stage beside DIR,
# `.install-image.*`, locked with flock while its installer lives, and published by one rename that
# replaces nothing. A failed install removes its stage; one killed outright leaves it, and a later
# install into the same parent removes every stage whose lock is free and which has not changed for
# 10 minutes.
set -euo pipefail
dir=$1; shift
[[ ! -e $dir && ! -L $dir ]] || { echo "install-image: $dir exists" >&2; exit 1; }
stage= finished=0
# Only this subtree is ever removed recursively. A published image (even one named like a stage)
# has its manifest at the root, and an unrelated sibling's files do not belong to this installer.
payload_name=.arta-install-payload
remove_stage() {
  local payload=$1/$payload_name
  if [[ -d $payload && ! -L $payload ]]; then
    # Hard-linked files still belong to their sources. Unlinking them needs writable directories.
    find "$payload" -type d -exec chmod u+w {} + && rm -rf -- "$payload" || return 1
  fi
  rmdir -- "$1"
}
trap 'status=$?
  if [[ -n $stage ]]; then remove_stage "$stage" || status=1; fi
  if [[ $finished != 1 && $status == 0 ]]; then
    echo "install-image: stopped before its end" >&2
    exit 2
  fi
  exit "$status"' EXIT
parent=$(dirname -- "$dir")
mkdir -p -- "$parent"
# The descriptor survives a concurrent rename or removal. Check age before taking a lock
# (the creator may still be between mktemp and flock), then confirm it under the lock.
aged_stage() { find -H /proc/self/fd/9 -maxdepth 0 -mmin +10 -print; }
for old in "$parent"/.install-image.*; do
  [[ ${old##*/} =~ ^\.install-image\.[[:alnum:]]{8}$ && -d $old && ! -L $old && -O $old ]] || continue
  (
    if ! { exec 9< "$old"; } 2>/dev/null; then
      [[ ! -e $old && ! -L $old ]] && exit 0  # another installer finished or reclaimed it
      echo "install-image: cannot open stage $old" >&2
      exit 1
    fi
    aged=$(aged_stage)
    [[ -n $aged ]] || exit 0
    flock -n 9 || exit 0
    # Read age and contents under the lease. A crash before mkdir or after publication leaves
    # an empty wrapper. Every other abandoned wrapper contains only the private payload.
    aged=$(aged_stage)
    [[ -n $aged ]] || exit 0
    other=$(find -H /proc/self/fd/9 -mindepth 1 -maxdepth 1 ! \( -name "$payload_name" -type d \) -print -quit)
    [[ -z $other && $old -ef /proc/self/fd/9 ]] || exit 0
    remove_stage "$old"
  )
done
fresh_stage=$(mktemp -d "$parent/.install-image.XXXXXXXX")
exec 9< "$fresh_stage"
# Allow a brief scan by an older installer. The trap owns only the stage we locked.
flock -w 10 9
[[ $fresh_stage -ef /proc/self/fd/9 ]]
stage=$fresh_stage
payload=$stage/$payload_name
# mkdir applies the caller's umask to the published root. The wrapper stays private.
mkdir -- "$payload"
install_one() {
  local src=${1%%:*} rel=${1#*:}
  case $rel in /*|*..*|''|IMAGE.manifest) echo "install-image: bad path $rel" >&2; exit 1;; esac
  mkdir -p "$payload/$(dirname "$rel")"
  if [[ ${ARTA_INSTALL_LINK:-} == 1 ]]; then ln "$(realpath "$src")" "$payload/$rel"; else cp -L "$src" "$payload/$rel"; fi
}
if [[ $# -eq 1 && $1 == - ]]; then
  while IFS= read -r pair; do install_one "$pair"; done
else
  for pair in "$@"; do install_one "$pair"; done
fi
# The manifest covers exactly the files installed: every regular file under DIR, no links.
if [[ -n $(find "$payload" ! -type f ! -type d -print -quit) ]]; then
  echo "install-image: $dir holds something other than files and directories" >&2; exit 1
fi
(cd "$payload" && find . -type f ! -path ./IMAGE.manifest.tmp -printf '%P\0' | LC_ALL=C sort -z | xargs -0 -r sha256sum) > "$payload/IMAGE.manifest.tmp"
mv "$payload/IMAGE.manifest.tmp" "$payload/IMAGE.manifest"
chmod -R a-w "$payload"
# One renameat2(RENAME_NOREPLACE): DIR is published only if nothing, not even an empty directory,
# took its name meanwhile.
mv -T --update=none-fail -- "$payload" "$dir"
sha256sum "$dir/IMAGE.manifest" | cut -d' ' -f1
finished=1
