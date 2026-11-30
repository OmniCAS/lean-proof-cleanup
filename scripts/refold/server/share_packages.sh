#!/usr/bin/env bash
# One package set per (toolchain, Mathlib revision) under WORKSPACE/packages; every working copy
# links to it, so working copies hold only their own sources and build output and can be removed
# without losing a Mathlib build. Moves a project's own .lake/packages there (same file system:
# a rename) and leaves a link behind, repoints other copies, then checks that Lake still regards
# Mathlib as up to date. Nothing is rebuilt and nothing is fetched.
# Usage: share_packages.sh WORKSPACE PROJECT SET_NAME TOOLCHAIN_DIR [LINKED_COPY ...]
#   SET_NAME      <toolchain>-mathlib-<first ten digits of the upstream Mathlib revision>,
#                 e.g. v4.34.0-rc2-mathlib-85e3a25e00
#   LINKED_COPY   other working copies (WORKSPACE/work/NAME) that use the same set
# A new working copy with the same toolchain and manifest needs only
#   ln -s WORKSPACE/packages/SET_NAME/packages .lake/packages
# and the manifest revisions of the set (lake-manifest.snapshot.json, kept next to it).
# Do not run while a build is using PROJECT.
set -euo pipefail
WS=$1; NAME=$2; SET=$WS/packages/$3; TC=$4; shift 4
P=$WS/work/$NAME/.lake/packages
if [ -L "$P" ]; then
  echo "$NAME: already a link to $(readlink "$P")"
else
  mkdir -p "$SET"
  [ -e "$SET/packages" ] && { echo "$SET/packages exists already"; exit 1; }
  mv "$P" "$SET/packages"
  ln -s "$SET/packages" "$P"
  cp "$WS/work/$NAME/lake-manifest.json" "$SET/lake-manifest.snapshot.json"
  [ -f "$WS/work/$NAME/lake-manifest.upstream.json" ] && cp "$WS/work/$NAME/lake-manifest.upstream.json" "$SET/"
  echo "$NAME: moved to $SET/packages"
fi
for c in "$@"; do
  ln -sfn "$SET/packages" "$WS/work/$c/.lake/packages"
  echo "$c: linked"
done
cd "$WS/work/$NAME"
mkdir -p "$WS/logs"
if PATH=$TC/bin:$PATH unshare -r -n nice -n 10 lake build --no-build Mathlib > "$WS/logs/share-$NAME.log" 2>&1; then
  echo "$NAME: MATHLIB_UP_TO_DATE"
else
  echo "$NAME: MATHLIB_WOULD_REBUILD"; tail -3 "$WS/logs/share-$NAME.log"; exit 1
fi
