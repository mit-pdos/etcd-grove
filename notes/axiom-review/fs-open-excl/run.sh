#!/bin/bash
# Run oexcl_review_test.go on a filesystem of configuration C (as run-models-on-c.sh does).
#   notes/axiom-review/fs-open-excl/run.sh [go test args...]
set -eu
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source "$HERE/../fs-config/mkfs-mount.sh"
W=$(mktemp -d); chmod 0755 "$W"
DEV=
cleanup() { st=$?; mountpoint -q "$W/mnt" && sudo umount "$W/mnt"; [ -n "$DEV" ] && sudo losetup -d "$DEV"; rm -rf "$W"; exit $st; }
trap cleanup EXIT
DEV=$(c_mkfs "$W/c.img")
c_mount "$DEV" "$W/mnt"
c_check "$W/mnt"
cd "$HERE"
SEMANTICS_C_DIR="$W/mnt" go test -count=1 "$@" .
