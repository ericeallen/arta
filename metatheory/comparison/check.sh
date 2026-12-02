#!/bin/sh
# Both references are source archives, so this also works in a release export.
set -eu
tmp=$(mktemp -d .lake/ArtaCompare.XXXXXX)
trap 'rm -rf "$tmp"' EXIT
case "$#:${1:-}" in
  0:) set -- --review comparison/changes.tsv "$tmp/ArtaReviewed" ;;
  1:--list-changes) ;;
  *) echo "usage: sh comparison/check.sh [--list-changes]" >&2; exit 2 ;;
esac
build_reference() {
  pkg="$tmp/$1"
  # Keep each reference's compiled artifacts separate. Always extract fresh sources.
  mkdir -p "$pkg" ".lake/$1/.lake"
  ln -s "$PWD/.lake/$1/.lake" "$pkg/.lake"
  tar -xzf "comparison/$2.tar.gz" -C "$pkg"
  case "$1" in
    ArtaBefore) python3 comparison/transport.py "$pkg" ;;
    ArtaReviewed) patch -s -f -F 0 -p1 -d "$pkg" < comparison/host-fields.patch ;;
  esac
  cp comparison/lakefile.toml lean-toolchain "$pkg/"
  lake -d "$pkg" -q build
}
# The first archive predates the readability rewrite. The second contains the universe-scope repair.
build_reference ArtaBefore b323f33
if [ "$1" = --review ]; then build_reference ArtaReviewed 2ad61ae; fi
lake env lean -DwarningAsError=true comparison/RecordIso.lean
lake env lean -DwarningAsError=true --run comparison/Compare.lean "$tmp/ArtaBefore" "$@"
