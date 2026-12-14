#!/bin/bash
# The size a crash leaves after DB.grow-style truncates, and bbolt's file after a crash
# (examples/osfs/semantics/data_truncate_grow_whole_pages.go), on the stock-ext4 configuration (README.md).
# The workload (examples/osfs/semantics/truncgrow, a static binary given as TRUNCGROW) runs on a
# fresh stock-ext4 filesystem over a dm linear table; the device is frozen at random moments
# (`dmsetup suspend --nolockfs`: the contents as a power loss leaves them, as trunc-size.sh), copied
# and resumed. Each copy is then mounted as a boot does (journal replay, orphan list) and
# `truncgrow check` prints the file's size, "aligned" or "UNALIGNED" (and, MODE bolt, whether
# bbolt opens it and reads every key).
#
#   MODE grow: the file synced at 16384; then a loop, with no sync, of ftruncates up a page at a
#              time to 16384+4096*j (j = 1..64, 10 ms apart), back to 16384. Exits 1 unless every
#              recovered size is 16384 or a target (the model since 37a88a324f; before it, any
#              size between 16384 and the largest target since the sync was allowed).
#   MODE mixed: the file synced at 16384; then a loop, with no sync, of appends (pwrite at the end,
#              delayed allocation), an in-place pwrite and ftruncates down, up and to the same
#              size (truncgrow's doc comment). Exits 1 unless every recovered size is in the set
#              the model allows (szCrash): 16384, [16384, 22384], 20007, 40961, [40961, 45961],
#              18000; before 37a88a324f, any size in [16384, 45961].
#   MODE szcx: S7r's workload (2026-11-29, truncgrow's doc comment): appends, a truncate up while
#              the on-disk size lags, a write past the end after a truncate down, fdatasync. Exits
#              1 unless every recovered size is in [16384, 30100] or 40961.
#   MODE pwinfl: a 32 MiB pwrite in flight while syncfs(2) forces writeback
#              (data_inflight_pwrite_size.go). Exits 1 unless every size is in [16384, 33570816].
#   MODE trinfl: an ftruncate of a synced 32 MiB+1234 file down to 20007 in flight
#              (data_inflight_truncate_size.go). Exits 1 unless every size is 33555666 or 20007.
#   MODE bolt: bbolt itself, commits growing the file (DB.grow: ftruncate, fsync). Exits 1 if a
#              size is unaligned or bbolt fails to open or read the file.
#
# Usage: TRUNCGROW=/path/to/truncgrow trunc-grow.sh WORKDIR grow|mixed|szcx|pwinfl|trinfl|bolt [N]   (N crashes, default 100)
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/mkfs-mount.sh"
D=${1:?workdir}; MODE=${2:?grow|mixed|szcx|pwinfl|trinfl|bolt}; N=${3:-100}
TG=${TRUNCGROW:?path to the truncgrow binary}
mkdir -p "$D"; IMG=$D/c.img
sudo umount "$D/mnt" 2>/dev/null; sudo dmsetup remove ctgrow 2>/dev/null
L=$(stock_mkfs "$IMG")
TOT=$(sudo blockdev --getsz "$L")
echo "0 $TOT linear $L 0" | sudo dmsetup create ctgrow
stock_mount /dev/mapper/ctgrow "$D/mnt" commit=1
stock_check "$D/mnt" || exit 1
F=$D/mnt/f
"$TG" "$MODE" "$F" &
LOOP=$!
sleep 1
for k in $(seq 1 "$N"); do
  python3 -c "import random, time; time.sleep(random.uniform(0.05, 1.5))"
  sudo dmsetup suspend --nolockfs ctgrow
  sudo cp --sparse=always "$IMG" "$D/crash$k.img"
  sudo dmsetup resume ctgrow
done
kill $LOOP; wait $LOOP 2>/dev/null
sudo umount "$D/mnt"; sudo dmsetup remove ctgrow; sudo losetup -d "$L"; rm -f "$IMG"
bad=0; OUT=$D/results.txt; : > "$OUT"
mkdir -p "$D/rmnt"
for k in $(seq 1 "$N"); do
  L2=$(sudo losetup --find --show "$D/crash$k.img")
  sudo mount -t ext4 "$L2" "$D/rmnt"
  if [ "$MODE" = bolt ]; then R=$(sudo "$TG" check -bolt "$D/rmnt/f"); else R=$(sudo "$TG" check "$D/rmnt/f"); fi
  sudo umount "$D/rmnt"; sudo losetup -d "$L2"; sudo rm -f "$D/crash$k.img"
  echo "crash $k: $R" | tee -a "$OUT"
  case "$R" in *FAILED*) bad=1 ;; esac
  # grow and bolt: every size whole pages; the other modes' targets are unaligned on purpose
  if [ "$MODE" = grow ] || [ "$MODE" = bolt ]; then case "$R" in *UNALIGNED*) bad=1 ;; esac; fi
  if [ "$MODE" = grow ]; then
    SZ=$(echo "$R" | awk '{print $2}')
    if [ $(( (SZ - 16384) % 4096 )) -ne 0 ] || [ "$SZ" -lt 16384 ] || [ "$SZ" -gt $((16384 + 4096*64)) ]; then
      echo "crash $k: size $SZ: NOT a target"; bad=1
    fi
  fi
  if [ "$MODE" = mixed ]; then
    SZ=$(echo "$R" | awk '{print $2}')
    if ! { [ "$SZ" -ge 16384 ] && [ "$SZ" -le 22384 ]; } && ! { [ "$SZ" -ge 40961 ] && [ "$SZ" -le 45961 ]; } \
       && [ "$SZ" != 20007 ] && [ "$SZ" != 18000 ]; then
      echo "crash $k: size $SZ: NOT in the model's set"; bad=1
    fi
  fi
  SZ=$(echo "$R" | awk '{print $2}')
  case "$MODE" in
    szcx) { [ "$SZ" -ge 16384 ] && [ "$SZ" -le 30100 ]; } || [ "$SZ" = 40961 ] || { echo "crash $k: size $SZ: NOT in the model's set"; bad=1; } ;;
    pwinfl) { [ "$SZ" -ge 16384 ] && [ "$SZ" -le 33570816 ]; } || { echo "crash $k: size $SZ: NOT in the model's set"; bad=1; } ;;
    trinfl) [ "$SZ" = 33555666 ] || [ "$SZ" = 20007 ] || { echo "crash $k: size $SZ: NOT in the model's set"; bad=1; } ;;
  esac
done
echo "sizes (count size):"; awk '{print $4}' "$OUT" | sort -n | uniq -c
echo "unaligned (expected in mixed): $(grep -c UNALIGNED "$OUT"); failed: $(grep -c FAILED "$OUT"); absent: $(grep -c absent "$OUT")"
exit $bad
