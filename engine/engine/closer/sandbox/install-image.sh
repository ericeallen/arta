#!/usr/bin/env bash
# Installs a closer image: copies the named files under DIR and writes IMAGE.manifest, whose
# SHA-256 is the image digest the launcher requires. Prints the digest.
#   install-image.sh DIR SRC:REL [SRC:REL ...]
#   install-image.sh DIR - < PAIRS        (one SRC:REL per line, for images too large for argv)
# With ARTA_INSTALL_LINK=1, files are hard-linked from their sources (same file system, sources
# read-only), so reinstalling over a previous image's data does not copy it.
set -euo pipefail
dir=$1; shift
[[ ! -e $dir ]] || { echo "install-image: $dir exists" >&2; exit 1; }
mkdir -p "$dir"
install_one() {
  local src=${1%%:*} rel=${1#*:}
  case $rel in /*|*..*|''|IMAGE.manifest) echo "install-image: bad path $rel" >&2; exit 1;; esac
  mkdir -p "$dir/$(dirname "$rel")"
  if [[ ${ARTA_INSTALL_LINK:-} == 1 ]]; then ln "$(realpath "$src")" "$dir/$rel"; else cp -L "$src" "$dir/$rel"; fi
}
if [[ $# -eq 1 && $1 == - ]]; then
  while IFS= read -r pair; do install_one "$pair"; done
else
  for pair in "$@"; do install_one "$pair"; done
fi
# The manifest covers exactly the files installed: every regular file under DIR, no links.
if [[ -n $(find "$dir" ! -type f ! -type d -print -quit) ]]; then
  echo "install-image: $dir holds something other than files and directories" >&2; exit 1
fi
(cd "$dir" && find . -type f ! -path ./IMAGE.manifest.tmp -printf '%P\0' | LC_ALL=C sort -z | xargs -0 -r sha256sum) > "$dir/IMAGE.manifest.tmp"
mv "$dir/IMAGE.manifest.tmp" "$dir/IMAGE.manifest"
chmod -R a-w "$dir"
sha256sum "$dir/IMAGE.manifest" | cut -d' ' -f1
