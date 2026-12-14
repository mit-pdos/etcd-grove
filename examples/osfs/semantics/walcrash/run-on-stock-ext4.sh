#!/bin/bash
# Run walcrash's scenarios (main.go, ../doc.go "etcd's first start over a crashed WAL") on filesystems
# of the target stock-ext4 configuration, made by notes/axiom-review/fs-config/mkfs-mount.sh on loop devices
# and checked by its check.sh. Each scenario prints its steps' output and a verdict line.
#
# Crashes: K = a process kill (SIGKILL by `walcrash trace`, the page cache kept); P0 = a power loss
# with the journal held (mount commit=300; the image copied while the process is stopped in the
# window: what ext4 had committed before the window's rename, and nothing after it); P1 = a power
# loss after a journal commit in the window (mount commit=1; the image copied 3 s into the stop).
# A power-loss image is recovered by a kernel mount (stock_recover, as a boot) before the restart.
#
# Needs: sudo, loop devices, go (the pinned go1.27.3). Usage: run-on-stock-ext4.sh WORKDIR
# NOLOOP=1 run-on-stock-ext4.sh WORKDIR: where no loop device can be made, runs only the kill variants (K,
# wn1, wt1) in WORKDIR's own filesystem, after check.sh on it; a run whose check fails is NOT a
# measurement on the stock-ext4 configuration (its verdicts say so), only a preliminary one.
set -u
H=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$H/../../../.." && pwd)
. "$ROOT/notes/axiom-review/fs-config/mkfs-mount.sh"
D=${1:?workdir}; mkdir -p "$D"; D=$(cd "$D" && pwd)
export TMPDIR=${TMPDIR:-/shared/tmp}
W=$D/walcrash
(cd "$ROOT/examples" && GOTOOLCHAIN=go1.27.3 go build -o "$W" ./osfs/semantics/walcrash) || exit 1
echo "host: $(uname -r), $(go version 2>/dev/null | awk '{print $3}')"

N=0
ONC=yes
if [ "${NOLOOP:-}" = 1 ]; then
  stock_check "$(findmnt -no TARGET -T "$D")" | sed 's/^/  /'
  [ "${PIPESTATUS[0]}" = 0 ] || { ONC=NO; echo "WARNING: $D is not a checked stock-ext4 file system: a preliminary run, not a measurement on the stock-ext4 configuration"; }
fi
newfs() { # newfs NAME MOUNTOPTS: a fresh stock-ext4 filesystem mounted at $D/NAME.mnt; sets IMG, DEV, M
  if [ "${NOLOOP:-}" = 1 ]; then M=$D/$1.dir; rm -rf "$M"; mkdir -p "$M"; return; fi
  IMG=$D/$1.img; M=$D/$1.mnt
  sudo umount "$M" 2>/dev/null
  DEV=$(stock_mkfs "$IMG"); stock_mount "$DEV" "$M" "$2"
  stock_check "$M" | sed 's/^/  /'; [ "${PIPESTATUS[0]}" = 0 ] || { echo "not the stock-ext4 configuration: stop"; exit 1; }
}
dropfs() { [ "${NOLOOP:-}" = 1 ] && return; sudo umount "$M"; sudo losetup -d "$DEV"; }
crashfs() { # after a P run: unmount the live fs, recover the copied image, mount it at $M
  dropfs
  DEV=$(sudo losetup --find --show "$IMG.crash"); stock_recover "$DEV"; stock_mount "$DEV" "$M" ""
}
filt() { grep -v bcrypt; }

echo "== reference: a fresh first start"
newfs ref ""
"$W" newserver "$M/d" 2>&1 | filt | sed 's/^/  /'
"$W" inspect "$M/d" > "$D/ref.txt"; sed 's/^/  /' "$D/ref.txt"
dropfs

restart_check() { # restart_check LABEL: restart on $M/d, compare with the reference
  echo "  -- the crash state"; "$W" inspect "$M/d" | sed 's/^/    /'
  echo "  -- restart (NewServer)"; "$W" newserver "$M/d" 2>&1 | filt | tee "$D/$1.restart" | sed 's/^/    /'
  "$W" inspect "$M/d" > "$D/$1.after"
  if grep -q '^branch=fresh$' "$D/$1.restart" && ! grep -q '^branch=restart$' "$D/$1.restart" &&
     diff "$D/ref.txt" "$D/$1.after" > "$D/$1.diff"; then
    echo "VERDICT (on the stock-ext4 configuration: $ONC) $1: PASS (fresh branch; final state equals a fresh start's)"
  else
    echo "VERDICT (on the stock-ext4 configuration: $ONC) $1: FAIL"; sed 's/^/    /' "$D/$1.after"; sed 's/^/    diff: /' "$D/$1.diff"
  fi
}

run_window() { # run_window LABEL SETUP(0/1): SETUP 1 = a blank WAL and a fresh backend first
  local label=$1 setup=$2
  local vs="K P0 P1"; [ "${NOLOOP:-}" = 1 ] && vs=K
  for v in $vs; do
    echo "== $label/$v"
    case $v in K) newfs "$label-$v" "" ;; P0) newfs "$label-$v" commit=300 ;; P1) newfs "$label-$v" commit=1 ;; esac
    if [ "$setup" = 1 ]; then
      echo "  -- setup: a first start that exits before raft's first Save (Create returned)"
      "$W" newserver "$M/d" 2>&1 | filt | sed 's/^/    /'; sync -f "$M"
    fi
    local hook=""
    case $v in P0) hook="sudo cp --sparse=always $IMG $IMG.crash" ;; P1) hook="sleep 3; sudo cp --sparse=always $IMG $IMG.crash" ;; esac
    echo "  -- the crashing run (NewServer under trace)"
    "$W" trace "$hook" -- "$W" newserver "$M/d" 2>&1 | filt | sed 's/^/    /'
    case $v in P0|P1) crashfs ;; esac
    restart_check "$label-$v"
    dropfs
  done
}

# 1. wal.Create killed between its rename and the parent's fsync (the gen-1 first start)
run_window create 0
# 2. wal.Discard (bootstrap's, over a blank WAL) killed between its rename and syncDir
run_window discard 1

# 3. WN-1: a populated backend, wal.Create, wal.Discard killed after its rename
echo "== wn1/K"
newfs wn1 ""
echo "  -- setup: NewServer, Start, Put wn1-key, Stop (a populated backend); the WAL removed; wal.Create"
"$W" serveput "$M/d" wn1-key 2>&1 | filt | sed 's/^/    /'
rm -rf "$M/d/member/wal"
"$W" create "$M/d/member/wal" 2>&1 | filt | sed 's/^/    /'; sync -f "$M"
echo "  -- wal.Discard under trace"
"$W" trace "" -- "$W" discard "$M/d/member/wal" 2>&1 | filt | sed 's/^/    /'
echo "  -- the crash state"; "$W" inspect "$M/d" | sed 's/^/    /'
echo "  -- restart (NewServer)"; "$W" newserver "$M/d" 2>&1 | filt | tee "$D/wn1.restart" | sed 's/^/    /'
"$W" inspect "$M/d" > "$D/wn1.after"; sed 's/^/    /' "$D/wn1.after"
if grep -q '^exist(wal)=false$' "$D/wn1.restart" && ! grep -q removeBackendDurably "$D/wn1.restart" &&
   grep -q '^branch=fresh$' "$D/wn1.restart" && grep -Eq '^bucket key +keys=[1-9]' "$D/wn1.after"; then
  echo "VERDICT (on the stock-ext4 configuration: $ONC) wn1: COUNTEREXAMPLE REPRODUCED (Exist false, backend kept, Key bucket non-empty after a fresh-branch start)"
else
  echo "VERDICT (on the stock-ext4 configuration: $ONC) wn1: NOT REPRODUCED"
fi
dropfs

# 4. WT-1: a blank WAL with A's Type byte torn, B and S whole
echo "== wt1"
newfs wt1 ""
echo "  -- setup: a first start that exits before raft's first Save"
"$W" newserver "$M/d" 2>&1 | filt | sed 's/^/    /'
echo "  -- Save(Commit 1), Save(Commit 5), SaveSnapshot(Index 5); A's Type byte set to 0"
"$W" tornsaves "$M/d/member/wal" 2>&1 | filt | sed 's/^/    /'
echo "  -- restart (NewServer)"
"$W" newserver "$M/d" > "$D/wt1.restart" 2>&1; st=$?
filt < "$D/wt1.restart" | grep -v '^\s' | head -12 | sed 's/^/    /'; echo "    exit status $st"
if grep -q 'holds saved state; keeping it' "$D/wt1.restart" && grep -q 'failed to recover v3 backend from snapshot' "$D/wt1.restart" && [ $st = 2 ]; then
  echo "VERDICT (on the stock-ext4 configuration: $ONC) wt1: COUNTEREXAMPLE REPRODUCED (WAL kept, restart branch, RecoverSnapshotBackend error, Logger.Panic)"
else
  echo "VERDICT (on the stock-ext4 configuration: $ONC) wt1: NOT REPRODUCED"
fi
dropfs
