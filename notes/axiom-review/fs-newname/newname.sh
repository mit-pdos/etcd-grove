#!/bin/bash
# fs-newname: run one newnameops scenario on a filesystem of the stock-ext4 configuration behind dm-log-writes,
# then nreplay.py rebuilds the disk at every flush/FUA point of the log (the states a crash can
# leave on a device that honours flushes), recovers each by a kernel mount (as a boot), and checks
# that after the returned fsync of the new file its name (and every byte) is there. The method is
# fs-link/link.sh's (and fs-v2-r5/meta/meta.sh's), with these scenarios.
# Needs: sudo, a loop device, device-mapper with the log-writes target (dm-log-writes), go.
# Usage: newname.sh WORKDIR SCENARIO [MOUNTOPTS (default commit=60)] [SLEEP_MS]
#   SCENARIO: fsync | fdatasync | empty | empty-fdatasync | newdir | nosync (newnameops.go)
set -u
H=$(cd "$(dirname "$0")" && pwd)
. "$H/../fs-config/mkfs-mount.sh"
D=${1:?workdir}; SC=${2:?scenario}; OPTS=${3:-commit=60}; SLEEP=${4:-}
mkdir -p "$D"
sudo umount "$D/mnt" 2>/dev/null; sudo dmsetup remove nnlw 2>/dev/null
(cd "$H" && GOTOOLCHAIN=${GOTOOLCHAIN:-go1.27.3} go build -o "$D/newnameops" newnameops.go) || exit 1
L=$(stock_mkfs "$D/c.img")
# the starting state (an empty root), made durable before the log starts
stock_mount "$L" "$D/mnt"
sync; sudo umount "$D/mnt"
sudo cp --sparse=always "$D/c.img" "$D/base.img"
truncate -s 0 "$D/log.img"; truncate -s 2G "$D/log.img"
LL=$(sudo losetup --find --show "$D/log.img")
SZ=$(sudo blockdev --getsz "$L")
echo "0 $SZ log-writes $L $LL" | sudo dmsetup create nnlw
stock_mount /dev/mapper/nnlw "$D/mnt" "$OPTS"
stock_check "$D/mnt" || exit 1
sudo dmsetup message nnlw 0 mark start
sudo env LWMARK=nnlw "$D/newnameops" "$D/mnt" "$SC" $SLEEP > "$D/ops.$SC.txt" || exit 1
sleep 1
sudo dmsetup message nnlw 0 mark umount
sudo umount "$D/mnt"
sudo dmsetup message nnlw 0 mark end 2>/dev/null
sudo dmsetup remove nnlw
sudo losetup -d "$L"
sudo python3 -I "$H/nreplay.py" "$D/base.img" "$LL" "$SC" "$D"
sudo losetup -d "$LL"
