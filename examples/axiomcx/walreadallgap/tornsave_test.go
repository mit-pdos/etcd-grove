package walreadallgap

// TestReadAllDropsTornSaveAfterReceivedSnapshot is the Go evidence for
// notes/axiom-review/row3-reader-packet.md, R3-16/R3-17 (2026-11-29): a Save past the end of the log (completed, or
// torn), after a received snapshot's record, which the fixed ReadAll (fork fff4e9f06, the examples/go.mod
// pin) drops, reading the WAL successfully. (First run as /shared/tmp/r3-11/etcd-fixtest's
// server/storage/wal/r317_test.go, inside the wal package; here through the public API.)
//
//	child "t": Save(hs{t1, C0}, 1..3), SaveSnapshot(3) (received: 3 >= last 3, applied at commit 0),
//	           Save(hs{t1, C3}, 4..5), SaveSnapshot(10) (a second received snapshot), then
//	           Save(empty hs, [11]) (the fork's Save writes entry 11, then the current state). Killed.
//	mode 0:    as written: 11 is past the end of [4 5] with the flag on (set by the start's record at 3,
//	           above commit 0), so it is dropped by the flag.
//	mode 1:    the second half of that last Save's records zeroed (a torn Save: the state record lost, 11's
//	           frame torn or whole), so it is dropped by the pending rule (no record follows it).
//	check:     bootstrap's read: newest valid snapshot 3 (10 > every saved commit), Open/OpenForRead
//	           at 3, ReadAll.
//
// The fixed ReadAll returns err nil, state {t1, C3}, entries [4 5] in both modes: 4..5 come from a Save
// that returned (durable), 11 from one that never did (never acknowledged), and the record at 10 is
// ignored (not the start). The tester's reference (ref.go, the Lean reader text) gives the same read here,
// through its flag (on since the record at 3 cleared the entries above the commit); where the flag is off
// it fails a read the Go accepts (the packet's "Reader trusted text: before/after", R3-18 note).
// Run: cd examples && go test ./axiomcx/walreadallgap/ -run TornSave -v

import (
	"os"
	"path/filepath"
	"testing"

	"go.etcd.io/etcd/server/v3/storage/wal"
	"go.etcd.io/etcd/server/v3/storage/wal/walpb"
	"go.etcd.io/raft/v3/raftpb"
	"go.uber.org/zap"
)

// tornChild writes the history (all but the torn Save when GAP_TORN is unset) and dies without Close.
func tornChild() {
	lg := zap.NewNop()
	wd := os.Getenv("GAP_DIR")
	w, err := wal.Create(lg, wd, []byte("md"))
	must(err)
	snap := func(i uint64) *walpb.Snapshot {
		return &walpb.Snapshot{Index: u(i), Term: u(1), ConfState: &raftpb.ConfState{Voters: []uint64{1}}}
	}
	must(w.Save(&raftpb.HardState{Term: u(1), Commit: u(0)}, ents(1, 3, 1)))
	must(w.SaveSnapshot(snap(3)))
	must(w.Save(&raftpb.HardState{Term: u(1), Commit: u(3)}, ents(4, 5, 1)))
	must(w.SaveSnapshot(snap(10)))
	if os.Getenv("GAP_TORN") != "" {
		must(w.Save(&raftpb.HardState{}, ents(11, 11, 1)))
	}
	os.Exit(0)
}

// frameEnd is the end of the WAL's last record: frames are 8-byte aligned and every record here ends
// in a nonzero byte, the rest of the preallocated file being zeros.
func frameEnd(t *testing.T, wd string) (string, int64) {
	names, err := filepath.Glob(filepath.Join(wd, "*.wal"))
	if err != nil || len(names) != 1 {
		t.Fatalf("wal files %v: %v", names, err)
	}
	b, err := os.ReadFile(names[0])
	must(err)
	n := len(b)
	for n > 0 && b[n-1] == 0 {
		n--
	}
	return names[0], int64((n + 7) / 8 * 8)
}

func tornRun(t *testing.T, mode int) {
	base := t.TempDir()
	wd0, wd := filepath.Join(base, "prefix"), filepath.Join(base, "wal")
	childEnv(t, wd0, "t", "")
	childEnv(t, wd, "t", "1")
	if mode == 1 {
		_, off := frameEnd(t, wd0)
		name, end := frameEnd(t, wd)
		if end <= off {
			t.Fatalf("no torn record: [%d,%d)", off, end)
		}
		f, err := os.OpenFile(name, os.O_RDWR, 0)
		must(err)
		mid := off + (end-off)/2
		_, err = f.WriteAt(make([]byte, end-mid), mid)
		must(err)
		must(f.Close())
	}
	lg := zap.NewNop()
	ss, err := wal.ValidSnapshotEntries(lg, wd)
	must(err)
	if newest := ss[len(ss)-1]; newest.GetIndex() != 3 {
		t.Fatalf("mode %d: newest valid snapshot %d, want 3", mode, newest.GetIndex())
	}
	for _, ro := range []bool{true, false} {
		var r *wal.WAL
		if ro {
			r, err = wal.OpenForRead(lg, wd, ss[len(ss)-1])
		} else {
			r, err = wal.Open(lg, wd, ss[len(ss)-1])
		}
		must(err)
		_, st, es, err := r.ReadAll()
		var idx []uint64
		for _, e := range es {
			idx = append(idx, e.GetIndex())
		}
		t.Logf("mode %d readonly %v: err=%v state(term %d commit %d) ents=%v", mode, ro, err, st.GetTerm(), st.GetCommit(), idx)
		if err != nil || st.GetTerm() != 1 || st.GetCommit() != 3 || len(idx) != 2 || idx[0] != 4 || idx[1] != 5 {
			t.Errorf("mode %d readonly %v: want err nil, state {1 3}, ents [4 5]", mode, ro)
		}
		r.Close()
	}
}

func TestReadAllDropsTornSaveAfterReceivedSnapshot(t *testing.T) {
	tornRun(t, 0)
	tornRun(t, 1)
}
