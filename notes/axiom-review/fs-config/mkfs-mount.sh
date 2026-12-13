#!/bin/bash
# Make and mount a filesystem of the target stock-ext4 configuration (README.md) on a loop device.
# Every experiment of notes/axiom-review/ sources it, so that each one tests the stock-ext4 configuration and nothing else.
#
#   source mkfs-mount.sh
#   DEV=$(stock_mkfs IMG [SIZE])   a sparse image file IMG (default 1G: mke2fs's "default" type, not
#                              "small"), `mkfs.ext4` with its defaults (4 KiB blocks, extents,
#                              has_journal, no bigalloc, no fast_commit, no casefold); prints the
#                              loop device
#   stock_mount DEV DIR [OPTS]     mounts DEV on DIR with ext4's default options (data=ordered,
#                              dioread_nolock, delalloc, barrier); OPTS may only add what the stock-ext4 configuration allows
#                              (commit=N) or what an experiment contrasts with the stock-ext4 configuration (dioread_lock),
#                              which the experiment then says
#   stock_check DIR [--allow OPT]  check.sh: exits 1 unless DIR (and this process) is the stock-ext4 configuration
#   stock_recover DEV [OPTS]       recovers a crash image as a boot does: a kernel mount (journal
#                              replay, orphan cleanup) and an unmount, so that debugfs then reads the
#                              recovered image (never `e2fsck -fy`, which can repair what the kernel
#                              would keep); OPTS as for stock_mount (journal_path=… for an external
#                              journal)
stock_mkfs() {
  local img=${1:?image} size=${2:-1G}
  rm -f "$img"; truncate -s "$size" "$img"
  local dev; dev=$(sudo losetup --find --show "$img")
  sudo mkfs.ext4 -q -F "$dev" >/dev/null
  echo "$dev"
}
stock_mount() {
  local dev=${1:?device} dir=${2:?mountpoint} opts=${3:-}
  mkdir -p "$dir"
  if [ -n "$opts" ]; then sudo mount -t ext4 -o "$opts" "$dev" "$dir"; else sudo mount -t ext4 "$dev" "$dir"; fi
  sudo chmod 777 "$dir"
}
stock_check() { "$(dirname "${BASH_SOURCE[0]}")/check.sh" "$@"; }
stock_recover() {
  local dev=${1:?device} opts=${2:-} dir
  dir=$(mktemp -d)
  if [ -n "$opts" ]; then sudo mount -t ext4 -o "$opts" "$dev" "$dir"; else sudo mount -t ext4 "$dev" "$dir"; fi
  sudo umount "$dir"; rmdir "$dir"
}
