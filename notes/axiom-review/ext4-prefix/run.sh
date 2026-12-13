#!/bin/bash
# run.sh TAG SC N R KMAX [SYNCFS_US=3000] [GAP_US=50] [HOG=busy_us:sleep_us, e.g. 5000:500, or none]
# One run: fresh ext4 (the stock-ext4 configuration mkfs/mount defaults + commit=1) on a loop device behind
# dm-log-writes (log on a 2nd loop device), pfx workload with the B thread + jbd2 kthread + hog on CPU
# $CPUB, bpftrace, then replay.py at every flush/FUA point. Cleans up exactly the devices it made.
set -u
W=/home/ubuntu/.claude-C/jobs/e54b0dba/tmp/prefixm
TAG=$1 SC=$2 N=$3 R=$4 KMAX=$5 SYNCUS=${6:-3000} GAPUS=${7:-50} HOG=${8:-5000:500}
CPUB=15 LW=pfxlw
D=$W/runs/$TAG; mkdir -p $D $W/mnt
DATA=$W/data.img LOG=$W/log.img BASE=$W/base.img
LD="" LL="" HOGPID="" BTPID="" MAPPED=0
cleanup() {
  [ -n "$HOGPID" ] && sudo kill $HOGPID 2>/dev/null
  [ -n "$BTPID" ] && sudo kill -INT $BTPID 2>/dev/null && sleep 1
  mountpoint -q $W/mnt && sudo umount $W/mnt
  [ $MAPPED = 1 ] && sudo dmsetup remove $LW && MAPPED=0
  [ -n "$LD" ] && sudo losetup -d $LD && echo "detached $LD" >> $D/devs.txt
  [ -n "$LL" ] && sudo losetup -d $LL && echo "detached $LL" >> $D/devs.txt
  LD="" LL=""
}
trap cleanup EXIT
avail=$(df --output=avail -BG / | tail -1 | tr -dc 0-9); [ "$avail" -ge 40 ] || { echo "only ${avail}G free"; exit 1; }
rm -f $DATA $LOG $BASE
truncate -s 1G $DATA
LD=$(sudo losetup --find --show $DATA); echo "data $LD" >> $D/devs.txt
sudo mkfs.ext4 -q -F $LD >/dev/null
sudo mount -t ext4 -o commit=1 $LD $W/mnt && sudo chmod 777 $W/mnt
./check.sh $W/mnt > $D/check0.txt || { cat $D/check0.txt; exit 1; }
./pfx setup $W/mnt $SC $N $R $KMAX || exit 1
sync; sudo umount $W/mnt
cp --sparse=always $DATA $BASE
truncate -s 1G $LOG
LL=$(sudo losetup --find --show $LOG); echo "log $LL" >> $D/devs.txt
SZ=$(sudo blockdev --getsz $LD)
echo "0 $SZ log-writes $LD $LL" | sudo dmsetup create $LW && MAPPED=1
sudo mount -t ext4 -o commit=1 /dev/mapper/$LW $W/mnt
./check.sh $W/mnt > $D/check.txt || { cat $D/check.txt; exit 1; }
DM=$(basename $(readlink -f /dev/mapper/$LW))
JP=$(pgrep -x "jbd2/$DM-8"); echo "jbd2 $DM pid $JP" >> $D/devs.txt
if [ "$HOG" != none ]; then
  sudo taskset -p -c $CPUB $JP > /dev/null && sudo chrt -f -p 2 $JP
fi
sudo bpftrace -q trace.bt > $D/trace.txt 2>&1 & BTPID=$!
sleep 4
if [ "$HOG" != none ]; then
  sudo ./hog $CPUB ${HOG%:*} ${HOG#*:} 900 & HOGPID=$!
  sleep 0.2
fi
sudo dmsetup message $LW 0 mark start
T0=$(date +%s)
sudo timeout 840 ./pfx run $W/mnt $SC $N $R $KMAX $CPUB $SYNCUS $GAPUS $LW $D/ops.txt; RC=$?
echo "pfx rc=$RC secs=$(( $(date +%s) - T0 ))" | tee $D/runinfo.txt
[ -n "$HOGPID" ] && sudo kill $HOGPID; HOGPID=""
sleep 2
sudo umount $W/mnt
sudo dmsetup message $LW 0 mark end
sudo kill -INT $BTPID; wait $BTPID 2>/dev/null; BTPID=""
sudo dmsetup remove $LW; MAPPED=0
sudo losetup -d $LD && echo "detached $LD" >> $D/devs.txt; LD=""
sudo losetup -d $LL && echo "detached $LL" >> $D/devs.txt; LL=""
rm -f $DATA
du -h --apparent-size $LOG >> $D/runinfo.txt; du -h $LOG >> $D/runinfo.txt
[ $RC = 0 ] || exit 1
sudo python3 -I $W/replay.py $BASE $LOG $SC $D 2>&1 | tee $D/replay.txt
rm -f $LOG $BASE
