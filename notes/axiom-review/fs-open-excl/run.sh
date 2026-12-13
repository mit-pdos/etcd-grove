#!/bin/bash
# Run oexcl_review_test.go on a filesystem of the stock-ext4 configuration (as run-models-on-stock-ext4.sh does).
#   notes/axiom-review/fs-open-excl/run.sh [go test args...]
set -eu
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source "$HERE/../fs-config/mkfs-mount.sh"
W=$(mktemp -d); chmod 0755 "$W"
DEV=
cleanup() { st=$?; mountpoint -q "$W/mnt" && sudo umount "$W/mnt"; [ -n "$DEV" ] && sudo losetup -d "$DEV"; rm -rf "$W"; exit $st; }
trap cleanup EXIT
DEV=$(stock_mkfs "$W/c.img")
stock_mount "$DEV" "$W/mnt"
stock_check "$W/mnt"
cd "$HERE"
SEMANTICS_STOCK_EXT4_DIR="$W/mnt" go test -count=1 "$@" .
