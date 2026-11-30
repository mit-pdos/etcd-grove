// Package row3reader is the Go evidence for notes/axiom-review/row3-reader-packet.md: bootstrap's
// restart contract (bootstrapRestartContract, wal.restartOk) stated over the READER (walRead Hs = some σ,
// Hs the files' history) instead of the eager fold (walFoldChkFrom walFresh Hs = some σ). At the etcd pin
// (examples/go.mod).
//
// The crash is a real one: a child process (this test binary, re-run with ROW3_PHASE set) writes the
// records and dies with os.Exit, without Close, right after the synced call, as a kill would leave it.
//
// TestSnapBeforeSaveCrash: Save(commit 5, entries 1..5), SaveSnapshot(3), then raftNode's order for a
// received snapshot (raft.go:266-291): SaveSnap(10) (synced, wal.go:1423), and the process dies before
// Save(hs{commit 10}). The reader (ValidSnapshotEntries + Open + ReadAll, what bootstrap runs) gives
// base 3, commit 5, entries [4 5]: walRead's σ (walKeep drops the record at 10 > commit 5). The eager
// fold would give base 10 and no entries.
//
// TestDanglingSnapRevived (what the downstream restart proof must model): the restarted member (raft at
// base 3, commit 5) appends entries 6..12 at commit 12 and dies again. The reader now keeps the record at
// 10 (10 <= 12): base 10, commit 12, entries [11 12]. So a dangling snapshot record is not gone: a later
// commit revives it (walReadAt Hs c for c >= 10), which the crash invariant's HistReads must allow.
//
// Run: cd examples && go test ./axiomcx/row3reader/ -v
package row3reader

import (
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

func ents(lo, hi uint64) []*raftpb.Entry {
	var es []*raftpb.Entry
	for i := lo; i <= hi; i++ {
		es = append(es, &raftpb.Entry{Index: u(i), Term: u(1)})
	}
	return es
}

func snap(i uint64) *walpb.Snapshot {
	return &walpb.Snapshot{Index: u(i), Term: u(1), ConfState: &raftpb.ConfState{}}
}

func must(err error) {
	if err != nil {
		panic(err)
	}
}

// The child: run one phase's writes, then die without Close.
func TestMain(m *testing.M) {
	lg := zap.NewNop()
	wd := os.Getenv("ROW3_DIR")
	switch os.Getenv("ROW3_PHASE") {
	case "1":
		w, err := wal.Create(lg, wd, []byte("md"))
		must(err)
		must(w.Save(&raftpb.HardState{Term: u(1), Commit: u(5)}, ents(1, 5)))
		must(w.SaveSnapshot(snap(3)))
		must(w.SaveSnapshot(snap(10))) // the received snapshot's SaveSnap: synced
		os.Exit(0)                     // killed before Save(hs{commit 10})
	case "cx":
		// the review's counterexample (coordinator-E, #50, 2026-11-28T17:16:52Z)
		w, err := wal.Create(lg, wd, []byte("md"))
		must(err)
		must(w.Save(&raftpb.HardState{Term: u(1), Commit: u(1)}, ents(1, 6)))
		must(w.SaveSnapshot(snap(3)))
		must(w.Save(&raftpb.HardState{Term: u(1), Commit: u(4)}, nil))
		must(w.SaveSnapshot(snap(4)))
		must(w.Close())
		os.Exit(0)
	case "m1":
		// R3-38: the received snapshot at 10 has the term (1) the durable log has at 10, and the log has
		// entries above it (raft restores it when its unstable log conflicts at or below 10, `raft.restore`'s
		// matchTerm over the unstable log; those unstable entries never reached the WAL)
		w, err := wal.Create(lg, wd, []byte("md"))
		must(err)
		must(w.Save(&raftpb.HardState{Term: u(1), Commit: u(5)}, ents(1, 12)))
		must(w.SaveSnapshot(snap(10))) // the received snapshot's SaveSnap: synced
		os.Exit(0)                     // killed before Save(hs{commit 10})
	case "m2":
		// the restart: the record at 10 dropped (10 > commit 5), raft at log 1..12, commit 5; the leader's log
		// agrees through 12 and it commits 11: a commit-only Save
		ss, err := wal.ValidSnapshotEntries(lg, wd)
		must(err)
		w, err := wal.Open(lg, wd, ss[len(ss)-1])
		must(err)
		_, _, es, err := w.ReadAll()
		must(err)
		if len(es) != 12 {
			panic("restart's read is not 1..12")
		}
		must(w.Save(&raftpb.HardState{Term: u(1), Commit: u(11)}, nil))
		must(w.Sync())
		os.Exit(0)
	case "2":
		// the restart, as bootstrap opens it: the newest valid snapshot, ReadAll (write mode)
		ss, err := wal.ValidSnapshotEntries(lg, wd)
		must(err)
		w, err := wal.Open(lg, wd, ss[len(ss)-1])
		must(err)
		_, _, _, err = w.ReadAll()
		must(err)
		// raft restarted at base 3, commit 5: the leader sends 6..12, committed at 12
		must(w.Save(&raftpb.HardState{Term: u(1), Commit: u(12)}, ents(6, 12))) // MustSync: synced
		os.Exit(0)
	}
	os.Exit(m.Run())
}

func child(t *testing.T, wd, phase string) {
	cmd := exec.Command(os.Args[0])
	cmd.Env = append(os.Environ(), "ROW3_DIR="+wd, "ROW3_PHASE="+phase)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("phase %s: %v\n%s", phase, err, out)
	}
}

// read runs bootstrap's WAL read (read-only open, as a check) and returns the newest valid snapshot
// index, the commit and the entries' indices.
func read(t *testing.T, wd string) (uint64, uint64, []uint64) {
	lg := zap.NewNop()
	ss, err := wal.ValidSnapshotEntries(lg, wd)
	if err != nil {
		t.Fatal(err)
	}
	newest := ss[len(ss)-1]
	w, err := wal.OpenForRead(lg, wd, newest)
	if err != nil {
		t.Fatal(err)
	}
	defer w.Close()
	_, st, es, err := w.ReadAll()
	if err != nil {
		t.Fatalf("ReadAll: %v", err)
	}
	var idx []uint64
	for _, e := range es {
		idx = append(idx, e.GetIndex())
	}
	return newest.GetIndex(), st.GetCommit(), idx
}

func eq(a, b []uint64) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

func TestSnapBeforeSaveCrash(t *testing.T) {
	wd := filepath.Join(t.TempDir(), "wal")
	child(t, wd, "1")
	b, c, es := read(t, wd)
	t.Logf("reader: base %d commit %d entries %v (eager fold: base 10, no entries)", b, c, es)
	if b != 3 || c != 5 || !eq(es, []uint64{4, 5}) {
		t.Fatalf("reader differs from walRead's sigma (base 3, commit 5, [4 5])")
	}
}

func TestDanglingSnapRevived(t *testing.T) {
	wd := filepath.Join(t.TempDir(), "wal")
	child(t, wd, "1")
	child(t, wd, "2")
	b, c, es := read(t, wd)
	t.Logf("reader after the restarted Save(commit 12, 6..12): base %d commit %d entries %v", b, c, es)
	if b != 10 || c != 12 || !eq(es, []uint64{11, 12}) {
		t.Fatalf("expected the dangling record at 10 revived: base 10, commit 12, [11 12]")
	}
}

// op is one record of the history (Lean's WalOp): a Save (hard state's commit, entries lo..hi) or a
// SaveSnapshot at an index.
type op struct {
	snap           bool
	commit, lo, hi uint64
	idx            uint64
}

// commitLeFrom is Lean's `walCommitLeFrom walFresh` (WalHistLemmas.lean): along the history's eager fold
// (`walFoldChkFrom`: a Save appends its entries after truncating at its first; a snapshot record at or
// above the base sets the base and keeps the entries above it if it is at or below the commit, else drops
// them all, `walSaveSnap`, WalRecsCore.lean), every prefix's commit is at or below its last index.
func commitLeFrom(H []op) bool {
	base, commit := uint64(0), uint64(0)
	var es []uint64
	last := func() uint64 {
		if len(es) > 0 {
			return es[len(es)-1]
		}
		return base
	}
	for _, o := range H {
		if o.snap {
			if o.idx < base {
				continue
			}
			var keep []uint64
			if o.idx <= commit {
				for _, e := range es {
					if e > o.idx {
						keep = append(keep, e)
					}
				}
			}
			base, es = o.idx, keep
		} else {
			if o.lo <= o.hi {
				var keep []uint64
				for _, e := range es {
					if e < o.lo {
						keep = append(keep, e)
					}
				}
				es = keep
				for i := o.lo; i <= o.hi; i++ {
					es = append(es, i)
				}
			}
			commit = o.commit
		}
		if commit > last() {
			return false
		}
	}
	return true
}

// TestReviewCounterexampleF1 (row 3's F1, 2026-11-28): the review's history. Without F1, `walFilesC`
// admitted it (`walRead Hs` = base 4, commit 4, no entries; `walReadFacts` holds), but Go's read (what
// `bootstrap` runs: the newest valid snapshot, `Open`, `ReadAll`) gives entries [5 6]: `ReadAll` drops entries
// only at the start snapshot's own record, the reader at every kept one. With F1 (`walCommitLeFrom walFresh
// Hs`, now in `walFilesC`) the precondition excludes it: the snapshot record at 3 is above the commit 1, so
// the eager fold drops the entries, and the third record's commit 4 is above its last index 3.
func TestReviewCounterexampleF1(t *testing.T) {
	wd := filepath.Join(t.TempDir(), "wal")
	child(t, wd, "cx")
	b, c, es := read(t, wd)
	t.Logf("Go's read: base %d commit %d entries %v (walRead: base 4, commit 4, no entries)", b, c, es)
	if b != 4 || c != 4 || !eq(es, []uint64{5, 6}) {
		t.Fatalf("Go's read is not the review's (base 4, commit 4, [5 6])")
	}
	H := []op{{commit: 1, lo: 1, hi: 6}, {snap: true, idx: 3}, {commit: 4, lo: 1, hi: 0}, {snap: true, idx: 4}}
	if commitLeFrom(H) {
		t.Fatalf("F1 admits the counterexample's history")
	}
	// the histories of the other tests meet F1
	if !commitLeFrom([]op{{commit: 5, lo: 1, hi: 5}, {snap: true, idx: 3}, {snap: true, idx: 10}}) {
		t.Fatalf("F1 excludes TestSnapBeforeSaveCrash's history")
	}
}

// TestDanglingSnapMatchRevived (R3-38, row3-reader-packet.md): TestDanglingSnapRevived's history with the
// dangling record's term the durable log's at its index (1 at 10) and entries above it (11, 12). The restarted
// member (log 1..12, commit 5) commits 11 with no new entry. The next restart keeps the record at 10 (10 <= 11)
// and `ReadAll` clears the entries at it (10 > the commit 5 saved before it, the fork's clearing): base 10,
// commit 11, no entries, so the commit is above the last index and raft's restart refuses the state
// (`loadState`: "state.commit 11 is out of range [10, 10]"). Upstream's `ReadAll` (no clearing) reads 11, 12.
func TestDanglingSnapMatchRevived(t *testing.T) {
	wd := filepath.Join(t.TempDir(), "wal")
	child(t, wd, "m1")
	child(t, wd, "m2")
	b, c, es := read(t, wd)
	t.Logf("reader after the restarted Save(commit 11): base %d commit %d entries %v", b, c, es)
	if b != 10 || c != 11 || len(es) != 0 {
		t.Fatalf("expected base 10, commit 11, no entries")
	}
}
