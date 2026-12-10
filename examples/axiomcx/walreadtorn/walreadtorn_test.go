// Package walreadtorn is the Go evidence for notes/axiom-review/wal-torn-save-read.md (2026-12-10,
// mit-pdos/etcd-grove#84): what the pinned fork's ReadAll and Unsaved (upamanyus/etcd 94728676f, the
// examples/go.mod pin) read from a WAL whose last Save a kill interrupted between its entry records
// and its state record, and from the same WAL with that Save complete.
//
// A child process (this test binary, re-run with TORN_PHASE set) writes a history through the WAL's
// public API and dies with os.Exit, without Close (a kill: the page cache keeps every byte written).
// The test then removes or tears the last Save's state record in the file, which is the file a kill
// leaves when it lands after the Save's entry records reached the file and before its state record
// did (Save writes the entries, then the state record: wal.go:1517-1531). Frames are walked by their
// length words (encodeFrameSize, encoder.go:100), so the cut is exact.
//
//	phase "first":  Create; Save(hs{Term 1, Vote 1, Commit 0}, 1..3@1).
//	phase "firstE": Create; Save(empty hs, 1..3@1): the state record is the empty state (w.state).
//	phase "second": Create; Save(hs{1, 1, 0}, 1..2@1); Save(empty hs, 3..4@1): the last Save keeps
//	                the hard state, as raft's Ready does when it carries entries and no new hard state.
//	tear "none":    the file as written: every Save complete.
//	tear "state":   the last frame (the last Save's state record) zeroed whole: the entry records
//	                whole, no record after them.
//	tear "sectors": for each 512-byte sector boundary b inside the last Save's records, the file
//	                from b on zeroed: the byte prefixes a kill leaves (the encoder writes its buffer
//	                in whole pages, encoder.go's pageWriter, and a page boundary is a sector boundary)
//	                and a power loss on a sector-atomic disk leaves of an unsynced Save written in
//	                order. Entries carry 700 bytes of data, so a Save spans several sectors.
//
// (Zeroing mid-sector, inside one frame, is neither: the decoder's torn-write check, isTornEntry,
// is per sector, and such an image fails the read with a proto error, which the model allows of an
// image outside its crash set: GooseLang/Ext/AbsDisk/Impl.lean's header, W1.)
//
// For each, bootstrap's read (ValidSnapshotEntries, Open at the newest, ReadAll, with its one Repair
// on io.ErrUnexpectedEOF; and OpenForRead) and Unsaved are reported. Measured (go1.27.3, the pin): a torn last Save reads back as no Save (its
// entries are dropped: ReadAll's pending, wal.go:597-621), and a torn first Save is Unsaved; a complete
// Save of entries with the empty hard state reads back with its entries, and makes the WAL saved.
// Run: cd examples && go test ./axiomcx/walreadtorn/ -v
package walreadtorn

import (
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"testing"

	"go.etcd.io/etcd/server/v3/storage/wal"
	"go.etcd.io/raft/v3/raftpb"
	"go.uber.org/zap"
)

func u(x uint64) *uint64 { return &x }

func ents(lo, hi, term uint64) []*raftpb.Entry {
	var es []*raftpb.Entry
	for i := lo; i <= hi; i++ {
		es = append(es, &raftpb.Entry{Index: u(i), Term: u(term), Data: append([]byte(fmt.Sprintf("e%d:", i)), make([]byte, 700)...)})
	}
	return es
}

func must(err error) {
	if err != nil {
		panic(err)
	}
}

// The child: write the phase's history, then die without Close.
func TestMain(m *testing.M) {
	lg := zap.NewNop()
	wd := os.Getenv("TORN_DIR")
	switch os.Getenv("TORN_PHASE") {
	case "first":
		w, err := wal.Create(lg, wd, []byte("md"))
		must(err)
		must(w.Save(&raftpb.HardState{Term: u(1), Vote: u(1), Commit: u(0)}, ents(1, 3, 1)))
		os.Exit(0)
	case "firstE":
		w, err := wal.Create(lg, wd, []byte("md"))
		must(err)
		must(w.Save(&raftpb.HardState{}, ents(1, 3, 1)))
		os.Exit(0)
	case "second":
		w, err := wal.Create(lg, wd, []byte("md"))
		must(err)
		must(w.Save(&raftpb.HardState{Term: u(1), Vote: u(1), Commit: u(0)}, ents(1, 2, 1)))
		must(w.Save(&raftpb.HardState{}, ents(3, 4, 1)))
		os.Exit(0)
	}
	os.Exit(m.Run())
}

func child(t *testing.T, wd, phase string) {
	cmd := exec.Command(os.Args[0])
	cmd.Env = append(os.Environ(), "TORN_DIR="+wd, "TORN_PHASE="+phase)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("phase %s: %v\n%s", phase, err, out)
	}
}

// frames returns the WAL's one segment and the [start, end) of each frame, by the length words.
func frames(t *testing.T, wd string) (string, [][2]int64) {
	names, err := filepath.Glob(filepath.Join(wd, "*.wal"))
	if err != nil || len(names) != 1 {
		t.Fatalf("wal files %v: %v", names, err)
	}
	b, err := os.ReadFile(names[0])
	must(err)
	var fs [][2]int64
	off := int64(0)
	for off+8 <= int64(len(b)) {
		lf := binary.LittleEndian.Uint64(b[off : off+8])
		if lf == 0 {
			break
		}
		n := int64(lf & 0x00ffffffffffffff)
		pad := int64(0)
		if lf>>63 == 1 {
			pad = int64((lf >> 56) & 0x7)
		}
		end := off + 8 + n + pad
		fs = append(fs, [2]int64{off, end})
		off = end
	}
	return names[0], fs
}

func zero(name string, from, to int64) {
	f, err := os.OpenFile(name, os.O_RDWR, 0)
	must(err)
	_, err = f.WriteAt(make([]byte, to-from), from)
	must(err)
	must(f.Close())
}

type read struct {
	unsaved    bool
	unsavedErr error
	repaired   bool
	err        error
	term, vote uint64
	commit     uint64
	idx        []uint64
}

func (r read) String() string {
	return fmt.Sprintf("Unsaved=(%v, %v) repaired=%v ReadAll: err=%v state{term %d vote %d commit %d} ents=%v",
		r.unsaved, r.unsavedErr, r.repaired, r.err, r.term, r.vote, r.commit, r.idx)
}

// readBack is bootstrap's read: Unsaved, then ValidSnapshotEntries, Open at the newest and ReadAll; in
// write mode, as openWALFromSnapshot (bootstrap.go:829-852), an io.ErrUnexpectedEOF is repaired
// (wal.Repair) once and the read retried (repaired reports it). Read-only: OpenForRead and ReadAll.
func readBack(t *testing.T, wd string, ro bool) read {
	lg := zap.NewNop()
	var r read
	r.unsaved, r.unsavedErr = wal.Unsaved(lg, wd)
	ss, err := wal.ValidSnapshotEntries(lg, wd)
	if err != nil {
		r.err = err
		return r
	}
	for {
		var w *wal.WAL
		if ro {
			w, err = wal.OpenForRead(lg, wd, ss[len(ss)-1])
		} else {
			w, err = wal.Open(lg, wd, ss[len(ss)-1])
		}
		if err != nil {
			r.err = err
			return r
		}
		_, st, es, err := w.ReadAll()
		w.Close()
		if err != nil && !ro && !r.repaired && errors.Is(err, io.ErrUnexpectedEOF) {
			if !wal.Repair(lg, wd) {
				r.err = fmt.Errorf("repair failed after %w", err)
				return r
			}
			r.repaired = true
			continue
		}
		r.err = err
		r.term, r.vote, r.commit = st.GetTerm(), st.GetVote(), st.GetCommit()
		for _, e := range es {
			r.idx = append(r.idx, e.GetIndex())
		}
		return r
	}
}

// lastSave is how many frames the phase's last Save wrote (its entries and its state record).
var lastSave = map[string]int{"first": 4, "firstE": 4, "second": 3}

// run writes the phase in a fresh directory, tears it at the cut (-1: none; else zero the file from
// the cut on), and reads it back both ways (the write-mode read last, which it returns).
func run(t *testing.T, phase string, cut func(fs [][2]int64) int64, label string) read {
	wd := filepath.Join(t.TempDir(), "wal")
	child(t, wd, phase)
	name, fs := frames(t, wd)
	if c := cut(fs); c >= 0 {
		zero(name, c, fs[len(fs)-1][1])
	}
	var out read
	for _, ro := range []bool{true, false} {
		r := readBack(t, wd, ro)
		t.Logf("%-6s %-14s readonly=%-5v %v", phase, label, ro, r)
		out = r
	}
	return out
}

func none(fs [][2]int64) int64  { return -1 }
func state(fs [][2]int64) int64 { return fs[len(fs)-1][0] }

// sectorCuts are the sector boundaries strictly inside the phase's last Save's records.
func sectorCuts(t *testing.T, phase string) []int64 {
	wd := filepath.Join(t.TempDir(), "probe")
	child(t, wd, phase)
	_, fs := frames(t, wd)
	lo, hi := fs[len(fs)-lastSave[phase]][0], fs[len(fs)-1][1]
	var cs []int64
	for b := (lo/512 + 1) * 512; b < hi; b += 512 {
		cs = append(cs, b)
	}
	if lo%512 == 0 {
		cs = append([]int64{lo}, cs...)
	}
	return cs
}

// torn runs every torn image of the phase's last Save: the state record lost, and each sector prefix.
func torn(t *testing.T, phase string, ok func(read) bool, want string) {
	if r := run(t, phase, state, "state lost"); !ok(r) {
		t.Errorf("%s, state record lost: want %s: %v", phase, want, r)
	}
	for _, c := range sectorCuts(t, phase) {
		c := c
		if r := run(t, phase, func([][2]int64) int64 { return c }, fmt.Sprintf("cut at %d", c)); !ok(r) {
			t.Errorf("%s, cut at %d: want %s: %v", phase, c, want, r)
		}
	}
}

func eq(a []uint64, b ...uint64) bool {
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

// A first Save torn between its entry records and its state record reads back as no Save, and the
// WAL is Unsaved; complete, it reads back whole and is saved.
func TestTornFirstSave(t *testing.T) {
	if r := run(t, "first", none, "complete"); r.err != nil || r.unsaved || r.term != 1 || !eq(r.idx, 1, 2, 3) {
		t.Errorf("first, complete: %v", r)
	}
	torn(t, "first", func(r read) bool {
		return r.err == nil && r.unsaved && r.unsavedErr == nil && r.term == 0 && r.vote == 0 && r.commit == 0 && len(r.idx) == 0
	}, "Unsaved (true, nil), state {0 0 0}, no entries")
}

// A complete first Save of entries with the empty hard state reads back with its entries (its state
// record, the empty state, follows them) and makes the WAL saved; torn, it reads back as no Save.
func TestFirstSaveEmptyHardState(t *testing.T) {
	if r := run(t, "firstE", none, "complete"); r.err != nil || r.unsaved || r.term != 0 || !eq(r.idx, 1, 2, 3) {
		t.Errorf("firstE, complete: want Unsaved false, entries [1 2 3]: %v", r)
	}
	torn(t, "firstE", func(r read) bool {
		return r.err == nil && r.unsaved && r.unsavedErr == nil && len(r.idx) == 0
	}, "Unsaved (true, nil), no entries")
}

// A later Save of entries with the empty hard state: complete, its entries are read; torn, the read is
// the earlier Save's.
func TestTornSecondSave(t *testing.T) {
	if r := run(t, "second", none, "complete"); r.err != nil || r.unsaved || r.term != 1 || !eq(r.idx, 1, 2, 3, 4) {
		t.Errorf("second, complete: want entries [1 2 3 4]: %v", r)
	}
	torn(t, "second", func(r read) bool {
		return r.err == nil && !r.unsaved && r.term == 1 && r.vote == 1 && eq(r.idx, 1, 2)
	}, "Unsaved false, state {1 1 0}, entries [1 2]")
}
