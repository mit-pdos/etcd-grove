// Copyright 2026 The etcd Authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

package storage

import (
	"bufio"
	"os"
	"os/signal"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"

	"go.uber.org/zap/zaptest"

	"go.etcd.io/etcd/server/v3/etcdserver/api/snap"
	"go.etcd.io/etcd/server/v3/storage/wal"
	"go.etcd.io/etcd/server/v3/storage/wal/walpb"
	"go.etcd.io/raft/v3/raftpb"
)

// tailPos returns the file offset of this process's open descriptor on the
// WAL's newest segment (/proc/self/fdinfo), i.e. where the next write goes.
func tailPos(t *testing.T, walDir string) int64 {
	t.Helper()
	names, err := filepath.Glob(filepath.Join(walDir, "*.wal"))
	if err != nil || len(names) == 0 {
		t.Fatalf("no wal files: %v", err)
	}
	sort.Strings(names)
	tail := names[len(names)-1]
	fds, err := os.ReadDir("/proc/self/fd")
	if err != nil {
		t.Fatal(err)
	}
	for _, fd := range fds {
		link, err := os.Readlink(filepath.Join("/proc/self/fd", fd.Name()))
		if err != nil || link != tail {
			continue
		}
		f, err := os.Open(filepath.Join("/proc/self/fdinfo", fd.Name()))
		if err != nil {
			t.Fatal(err)
		}
		defer f.Close()
		sc := bufio.NewScanner(f)
		for sc.Scan() {
			if v, ok := strings.CutPrefix(sc.Text(), "pos:"); ok {
				pos, err := strconv.ParseInt(strings.TrimSpace(v), 10, 64)
				if err != nil {
					t.Fatal(err)
				}
				return pos
			}
		}
	}
	t.Fatalf("no open descriptor on %s", tail)
	return 0
}

// TestStorageSyncAfterFailedSnapshotWrite drives the Storage as the etcdserver
// does on a follower that receives a snapshot from the leader while its apply
// goroutine takes its own snapshot:
//
//   - raft goroutine (raft.go, start): SaveSnap(received), then Save(HardState
//     with commit = the received snapshot's index; same term, no entries, so
//     the WAL buffers it without syncing), then Sync ("Force WAL to fsync its
//     hard state before Release()"), then Release;
//   - apply goroutine (EtcdServer.snapshot): SaveSnap(own snapshot), between
//     the raft goroutine's Save and Sync. Its write fails (here EFBIG, through
//     RLIMIT_FSIZE; ENOSPC or EDQUOT on a full disk behave the same), and the
//     server panics after SaveSnap returns.
//
// The raft goroutine's Sync then reports success, so it goes on to Release.
// The test checks that the hard state Sync claimed durable is in the WAL.
func TestStorageSyncAfterFailedSnapshotWrite(t *testing.T) {
	signal.Ignore(syscall.SIGXFSZ) // so that a write past the limit returns EFBIG

	lg := zaptest.NewLogger(t)
	dir := t.TempDir()
	walDir, snapDir := filepath.Join(dir, "wal"), filepath.Join(dir, "snap")
	if err := os.Mkdir(snapDir, 0o700); err != nil {
		t.Fatal(err)
	}
	w, err := wal.Create(lg, walDir, nil)
	if err != nil {
		t.Fatal(err)
	}
	st := NewStorage(lg, w, snap.New(lg, snapDir))

	mkSnap := func(i uint64) *raftpb.Snapshot {
		return &raftpb.Snapshot{Metadata: &raftpb.SnapshotMetadata{
			Index: new(i), Term: new(uint64(1)), ConfState: &raftpb.ConfState{Voters: []uint64{1, 2, 3}},
		}}
	}

	// History: entries 1..10 committed at term 1, the member applied up to 10.
	ents := make([]*raftpb.Entry, 0, 10)
	for i := uint64(1); i <= 10; i++ {
		ents = append(ents, &raftpb.Entry{Term: new(uint64(1)), Index: new(i), Data: []byte("x")})
	}
	if err := st.Save(&raftpb.HardState{Term: new(uint64(1)), Vote: new(uint64(2)), Commit: new(uint64(10))}, ents); err != nil {
		t.Fatal(err)
	}

	// The raft goroutine's Ready: a snapshot at 100 received from the leader.
	received := mkSnap(100)
	if err := st.SaveSnap(received); err != nil { // synced
		t.Fatal(err)
	}
	hs := &raftpb.HardState{Term: new(uint64(1)), Vote: new(uint64(2)), Commit: new(uint64(100))}
	if err := st.Save(hs, nil); err != nil { // buffered: raft.MustSync is false
		t.Fatal(err)
	}

	// The next write to the WAL's tail fails. Wait for the file pipeline's
	// preallocation of the next segment first (it would fail too).
	for deadline := time.Now().Add(5 * time.Second); ; {
		fi, err := os.Stat(filepath.Join(walDir, "0.tmp"))
		if err == nil && fi.Size() == wal.SegmentSizeBytes {
			break
		}
		if time.Now().After(deadline) {
			t.Fatalf("file pipeline did not preallocate: %v", err)
		}
		time.Sleep(10 * time.Millisecond)
	}
	var old syscall.Rlimit
	if err := syscall.Getrlimit(syscall.RLIMIT_FSIZE, &old); err != nil {
		t.Fatal(err)
	}
	lim := old
	lim.Cur = uint64(tailPos(t, walDir))
	if err := syscall.Setrlimit(syscall.RLIMIT_FSIZE, &lim); err != nil {
		t.Fatal(err)
	}

	// The apply goroutine's own snapshot (EtcdServer.snapshot), at its applied index 10.
	applyErr := st.SaveSnap(mkSnap(10))

	if err := syscall.Setrlimit(syscall.RLIMIT_FSIZE, &old); err != nil {
		t.Fatal(err)
	}
	if applyErr == nil {
		t.Fatal("the apply goroutine's SaveSnap did not fail; the test did not set up the failure")
	}
	t.Logf("apply goroutine: SaveSnap failed: %v (the server panics here)", applyErr)

	// The raft goroutine carries on: Sync, then Release.
	if err := st.Sync(); err != nil {
		t.Logf("raft goroutine: Sync failed: %v (the server exits; nothing claimed durable)", err)
		return
	}
	t.Logf("raft goroutine: Sync returned nil; it now calls Release(%d)", received.Metadata.GetIndex())
	if err := st.Release(received); err != nil {
		t.Fatal(err)
	}

	// The process dies (the apply goroutine's panic). What does a restart read?
	snaps, err := wal.ValidSnapshotEntries(lg, walDir)
	if err != nil {
		t.Fatal(err)
	}
	var start walpb.Snapshot
	if len(snaps) > 0 {
		start.Index, start.Term = new(snaps[len(snaps)-1].GetIndex()), new(snaps[len(snaps)-1].GetTerm())
	}
	r, err := wal.OpenForRead(lg, walDir, &start)
	if err != nil {
		t.Fatal(err)
	}
	defer r.Close()
	_, rst, rents, err := r.ReadAll()
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("restart: valid snapshots %d, starting at index %d, hard state commit %d, %d entries",
		len(snaps), start.GetIndex(), rst.GetCommit(), len(rents))
	if rst.GetCommit() != hs.GetCommit() {
		t.Errorf("Sync returned nil, but the WAL's hard state has commit %d, not the %d saved before it",
			rst.GetCommit(), hs.GetCommit())
	}
}
