// Package walreadallgap is the Go evidence for notes/axiom-review/row3-reader-packet.md, "Fork ReadAll
// regression" (R3-11, 2026-11-28; nonissues/etcd-fork-wal-readall-gap-after-received-snapshot.md): a
// reachable WAL history that the fork's ReadAll (upamanyus/etcd 6293455e0 + ce3dbc097, "walsnap",
// in every later pin) refuses with ErrSliceOutOfRange, where upstream etcd's ReadAll reads it as the log
// raft holds. At the etcd pin (examples/go.mod).
//
// The crash is a real one, as in ../row3reader: a child process (this test binary, re-run with
// GAP_PHASE set) writes one phase's records through the WAL's public API and dies with os.Exit, without
// Close, right after its last synced call. Terms: t1 = 1 (the old leader L_old), t2 = 2 (L_new, whose
// snapshot F receives), t3 = 3 (the leader that overwrites F's log from 10).
//
//	phase 1: F follows L_old: Save(hs{t1, C5}, 1..12@t1). L_new (t2) commits 10@t2 and sends F
//	         MsgSnap(10@t2); raftNode writes SaveSnap(10) (the .snap file, then the WAL record, synced:
//	         raft.go:266-272) and F is killed before Save(hs{t2, C5}) (raft.go:276).
//	phase 2: F restarts as bootstrap does (newest valid snapshot: 0, since 10 > commit 5; Open;
//	         ReadAll): log 1..12@t1, term t1. L_old, still leader of t1 for F, appends 13..14:
//	         Save(hs{t1, C5}, 13..14@t1). Killed.
//	phase 3: F restarts (same read: 1..14). The t3 leader (its log 10@t2 not compacted) probes F, finds
//	         the conflict at 10 and appends 10..15: Save(hs{t3, C10}, 10@t2, 11..15@t3). Killed.
//	check:   bootstrap's read: newest valid snapshot 10 (10 <= commit 10), Open, ReadAll.
//
// Upstream's ReadAll gives commit 10, entries 11..15 (term 3): raft's log (snapshot 10 + 11..15). The
// fork's gives ErrSliceOutOfRange: entries 1..10 truncate to [], 11..12 give [11 12], the start record
// (10 > commit 5) clears them to [], and entry 13 is then 2 past the end (bootstrap's lg.Fatal).
//
// TestReadAllGapSnapshotResent is the variant where L_new itself reaches F again: its log is compacted
// past 10, so it sends MsgSnap(10) again (phase 3b: SaveSnap(10), Save(hs{t2, C10}) with no entries).
// raft's log is then the snapshot at 10 and nothing above it. The fork's ReadAll fails the same way (at
// entry 13, before the second record); upstream's returns 11..14 of term 1 above a snapshot of term 2
// (nonissues/etcd-wal-stale-entries-above-snapshot.md, the bug the fork's change fixed).
//
// TestReadAllGapAfterReceivedSnapshot asserts upstream's (correct) read, so it FAILS on the fork's
// ReadAll and passes on upstream's. Run: cd examples && go test ./axiomcx/walreadallgap/ -v
package walreadallgap

import (
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"testing"

	"go.etcd.io/etcd/server/v3/storage/wal"
	"go.etcd.io/etcd/server/v3/storage/wal/walpb"
	"go.etcd.io/raft/v3/raftpb"
	"go.uber.org/zap"
)

func u(x uint64) *uint64 { return &x }

func ents(lo, hi, term uint64) []*raftpb.Entry {
	var es []*raftpb.Entry
	for i := lo; i <= hi; i++ {
		es = append(es, &raftpb.Entry{Index: u(i), Term: u(term)})
	}
	return es
}

func must(err error) {
	if err != nil {
		panic(err)
	}
}

// restart is bootstrap's WAL read in write mode (the newest valid snapshot, Open, ReadAll); it returns
// the WAL ready for appending and checks the read is the one the phase expects.
func restart(lg *zap.Logger, wd string, wantLast uint64) *wal.WAL {
	ss, err := wal.ValidSnapshotEntries(lg, wd)
	must(err)
	newest := ss[len(ss)-1]
	if newest.GetIndex() != 0 {
		panic("restart did not open at snapshot 0")
	}
	w, err := wal.Open(lg, wd, newest)
	must(err)
	_, st, es, err := w.ReadAll()
	must(err)
	if st.GetTerm() != 1 || st.GetCommit() != 5 || len(es) == 0 || es[len(es)-1].GetIndex() != wantLast {
		panic("unexpected restart read")
	}
	return w
}

// The child: run one phase's writes, then die without Close.
func TestMain(m *testing.M) {
	lg := zap.NewNop()
	wd := os.Getenv("GAP_DIR")
	switch os.Getenv("GAP_PHASE") {
	case "1":
		w, err := wal.Create(lg, wd, []byte("md"))
		must(err)
		must(w.Save(&raftpb.HardState{Term: u(1), Commit: u(5)}, ents(1, 12, 1)))
		// L_new's snapshot at 10 (term 2): raftNode's SaveSnap writes the WAL record, synced
		must(w.SaveSnapshot(&walpb.Snapshot{Index: u(10), Term: u(2), ConfState: &raftpb.ConfState{}}))
		os.Exit(0) // killed before Save(hs{t2, C5})
	case "2":
		w := restart(lg, wd, 12)
		// L_old (term 1) appends 13..14; it cannot commit past 5
		must(w.Save(&raftpb.HardState{Term: u(1), Commit: u(5)}, ents(13, 14, 1)))
		os.Exit(0)
	case "3":
		w := restart(lg, wd, 14)
		// the t3 leader overwrites from 10 (F's 10@t1 conflicts with the committed 10@t2)
		es := append(ents(10, 10, 2), ents(11, 15, 3)...)
		must(w.Save(&raftpb.HardState{Term: u(3), Commit: u(10)}, es))
		os.Exit(0)
	case "t":
		tornChild() // tornsave_test.go
	case "3b":
		w := restart(lg, wd, 14)
		// the variant: L_new (its log compacted past 10) sends MsgSnap(10) again; raftNode's SaveSnap,
		// then Save of the Ready's hard state, with no entries
		must(w.SaveSnapshot(&walpb.Snapshot{Index: u(10), Term: u(2), ConfState: &raftpb.ConfState{}}))
		must(w.Save(&raftpb.HardState{Term: u(2), Commit: u(10)}, nil))
		os.Exit(0)
	}
	os.Exit(m.Run())
}

func child(t *testing.T, wd, phase string) { childEnv(t, wd, phase, "") }

// childEnv is child with GAP_TORN set to torn (tornsave_test.go).
func childEnv(t *testing.T, wd, phase, torn string) {
	cmd := exec.Command(os.Args[0])
	cmd.Env = append(os.Environ(), "GAP_DIR="+wd, "GAP_PHASE="+phase, "GAP_TORN="+torn)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("phase %s: %v\n%s", phase, err, out)
	}
}

func TestReadAllGapAfterReceivedSnapshot(t *testing.T) {
	lg := zap.NewNop()
	wd := filepath.Join(t.TempDir(), "wal")
	child(t, wd, "1")
	child(t, wd, "2")
	child(t, wd, "3")

	ss, err := wal.ValidSnapshotEntries(lg, wd)
	if err != nil {
		t.Fatal(err)
	}
	newest := ss[len(ss)-1]
	if newest.GetIndex() != 10 || newest.GetTerm() != 2 {
		t.Fatalf("newest valid snapshot %d@%d, want 10@2", newest.GetIndex(), newest.GetTerm())
	}
	w, err := wal.Open(lg, wd, newest) // write mode, as bootstrap
	if err != nil {
		t.Fatal(err)
	}
	defer w.Close()
	_, st, es, err := w.ReadAll()
	if err != nil {
		if errors.Is(err, wal.ErrSliceOutOfRange) {
			t.Fatalf("ReadAll at snapshot 10 refuses a reachable WAL (bootstrap's lg.Fatal): %v", err)
		}
		t.Fatalf("ReadAll: %v", err)
	}
	t.Logf("ReadAll at snapshot 10: term %d commit %d", st.GetTerm(), st.GetCommit())
	for _, e := range es {
		t.Logf("  entry %d@%d", e.GetIndex(), e.GetTerm())
	}
	if st.GetTerm() != 3 || st.GetCommit() != 10 || len(es) != 5 {
		t.Fatalf("want term 3, commit 10, entries 11..15@3")
	}
	for i, e := range es {
		if e.GetIndex() != uint64(11+i) || e.GetTerm() != 3 {
			t.Fatalf("want entries 11..15@3")
		}
	}
}

func TestReadAllGapSnapshotResent(t *testing.T) {
	lg := zap.NewNop()
	wd := filepath.Join(t.TempDir(), "wal")
	child(t, wd, "1")
	child(t, wd, "2")
	child(t, wd, "3b")

	ss, err := wal.ValidSnapshotEntries(lg, wd)
	if err != nil {
		t.Fatal(err)
	}
	newest := ss[len(ss)-1]
	w, err := wal.Open(lg, wd, newest)
	if err != nil {
		t.Fatal(err)
	}
	defer w.Close()
	_, st, es, err := w.ReadAll()
	if err != nil {
		t.Fatalf("ReadAll at snapshot %d: %v", newest.GetIndex(), err)
	}
	t.Logf("ReadAll at snapshot %d: term %d commit %d, %d entries", newest.GetIndex(), st.GetTerm(), st.GetCommit(), len(es))
	for _, e := range es {
		t.Logf("  entry %d@%d", e.GetIndex(), e.GetTerm())
	}
	if newest.GetIndex() != 10 || st.GetCommit() != 10 || len(es) != 0 {
		t.Fatalf("want snapshot 10, commit 10, no entries (raft's log)")
	}
}
