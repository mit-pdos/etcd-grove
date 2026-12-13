#!/bin/bash
# Runs oswmeas (main.go) on fresh stock-ext4 filesystems (fs-config's mkfs-mount.sh, check.sh), under strace;
# needs sudo and strace. Output of 2026-12-04: ../run2-c.out.
set -eu
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
REPO=$(cd "$HERE/../../../.." && pwd)
source "$REPO/notes/axiom-review/fs-config/mkfs-mount.sh"
cd "$HERE"
GOTOOLCHAIN=go1.27.3 go version
GOTOOLCHAIN=go1.27.3 go build -o oswmeas .
for case in enospc multichunk; do
  W=$(mktemp -d)
  size=1G; [ $case = multichunk ] && size=3G
  DEV=$(stock_mkfs "$W/c.img" $size)
  stock_mount "$DEV" "$W/mnt"
  echo "=== $case (image $size)"
  stock_check "$W/mnt"
  if [ $case = enospc ]; then
    avail=$(df -B1 --output=avail "$W/mnt" | tail -1)
    fallocate -l $((avail - 8*1024*1024)) "$W/mnt/filler"
    echo "avail after filler: $(df -B1 --output=avail "$W/mnt" | tail -1)"
  fi
  set +e
  strace -f -qq -s 0 -e trace=write,pwrite64 -e signal=none -o "$W/strace" ./oswmeas $case "$W/mnt"
  rc=$?
  set -e
  echo "rc=$rc"
  echo "--- the last write(2)/pwrite64(2) calls on the file (fd >= 3):"
  grep -E 'write(64)?\(([3-9]|[1-9][0-9]),' "$W/strace" | tail -8
  sudo umount "$W/mnt"; sudo losetup -d "$DEV"; rm -rf "$W"
done
