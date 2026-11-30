// Package walmarker: the evidence that the R3-38 marker contract's reader matches Go (the review of
// notes/axiom-review/r3-38-marker-contract.md, 2026-11-30). A differential test of the Lean text (walLive,
// walRead, walCommitLe, walNeedsDropFrom, walRestartHist, transcribed to Go below) against the fork's real
// WAL at fc5c79be47b2 (the examples' go.mod pin), restarted the way bootstrap's openWALFromSnapshot does
// (ValidSnapshotEntries newest, Open, ReadAll, Repair once, RecordSnapshotDrop).
//
// Default run (go test): a short random run and the fixed traces. The long runs of the review:
// go test -run TestRandom -walmarker.n 600 -walmarker.seed 38 [-walmarker.torn] [-walmarker.smallseg]
// [-walmarker.purge] [-walmarker.nonmono] (seeds 38, 2, 3, 4, 9 in the notes' table).
package walmarkerf4

import (
	"bytes"
	"errors"
	"flag"
	"fmt"
	"io"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"sort"
	"strings"
	"testing"

	"go.etcd.io/etcd/client/pkg/v3/fileutil"
	"go.etcd.io/etcd/server/v3/storage/wal"
	"go.etcd.io/etcd/server/v3/storage/wal/walpb"
	"go.etcd.io/raft/v3/raftpb"
	"go.uber.org/zap"
	"google.golang.org/protobuf/proto"
)

type HS struct{ T, V, C uint64 }
type Ent struct{ I, T uint64 }

const (
	KSave = iota
	KSnap
	KDrop
)

type Op struct {
	K      int
	MI, MT uint64
	H      HS
	Es     []Ent
}

func (o Op) String() string {
	switch o.K {
	case KSnap:
		return fmt.Sprintf("Snap(%d@%d)", o.MI, o.MT)
	case KDrop:
		return fmt.Sprintf("Drop(C%d)", o.H.C)
	}
	s := fmt.Sprintf("Save(T%d,C%d;", o.H.T, o.H.C)
	for _, e := range o.Es {
		s += fmt.Sprintf(" %d@%d", e.I, e.T)
	}
	return s + ")"
}

// ---------------- the drafted Lean model ----------------

type Sigma struct {
	H      HS
	HasSn  bool
	BI, BT uint64
	Es     []Ent
}

func (s Sigma) last() uint64 { return s.BI + uint64(len(s.Es)) }

func hsEmpty(h HS) bool { return h == HS{} }
func phsNext(p, h HS) HS {
	if hsEmpty(h) {
		return p
	}
	return h
}

// walLastHS: .drop ignored
func lastHS(I []Op) HS {
	p := HS{}
	for _, o := range I {
		if o.K == KSave {
			p = phsNext(p, o.H)
		}
	}
	return p
}

func saveSnap(s Sigma, mi, mt uint64) Sigma {
	if mi < s.BI {
		return s
	}
	n := s
	n.BI, n.BT, n.HasSn = mi, mt, true
	if mi <= s.H.C {
		k := mi - s.BI
		if k >= uint64(len(s.Es)) {
			n.Es = nil
		} else {
			n.Es = append([]Ent(nil), s.Es[k:]...)
		}
	} else {
		n.Es = nil
	}
	return n
}

func snapDisc(s Sigma, d bool, mi uint64) bool {
	if mi < s.BI {
		return d
	}
	return s.H.C < mi || (mi == s.BI && d)
}

func readEnt(b uint64, es []Ent, d bool, e Ent) ([]Ent, bool, bool) {
	if e.I <= b {
		return nil, false, true
	}
	off := e.I - b - 1
	if off <= uint64(len(es)) {
		n := append(append([]Ent(nil), es[:off]...), e)
		return n, d, true
	}
	if d {
		return es, d, true
	}
	return nil, false, false
}

// walFoldChkFrom walFresh, with every prefix (drop: skipped)
func foldChk(H []Op) (*Sigma, []*Sigma) {
	s := Sigma{}
	d := false
	c0 := s
	pref := []*Sigma{&c0}
	for _, o := range H {
		switch o.K {
		case KDrop:
			continue
		case KSnap:
			nd := snapDisc(s, d, o.MI)
			s = saveSnap(s, o.MI, o.MT)
			d = nd
		case KSave:
			es, dd := s.Es, d
			for _, e := range o.Es {
				var ok bool
				es, dd, ok = readEnt(s.BI, es, dd, e)
				if !ok {
					return nil, pref
				}
			}
			s.H = phsNext(s.H, o.H)
			s.Es = es
			d = dd
		}
		c := s
		c.Es = append([]Ent(nil), s.Es...)
		pref = append(pref, &c)
	}
	return &s, pref
}

func dropsAfter(mi uint64, R []Op) bool {
	for _, o := range R {
		if o.K == KDrop && o.H.C < mi {
			return true
		}
	}
	return false
}

func walLive(H []Op) []Op {
	var out []Op
	for i, o := range H {
		switch o.K {
		case KDrop:
		case KSnap:
			if !dropsAfter(o.MI, H[i+1:]) {
				out = append(out, o)
			}
		default:
			out = append(out, o)
		}
	}
	return out
}

func keep(c uint64, L []Op) []Op {
	var out []Op
	for _, o := range L {
		switch o.K {
		case KSnap:
			if o.MI <= c {
				out = append(out, o)
			}
		case KSave:
			out = append(out, o)
		}
	}
	return out
}

func walRead(I []Op) *Sigma { s, _ := foldChk(keep(lastHS(I).C, walLive(I))); return s }

func commitLeFrom(L []Op) bool {
	_, pref := foldChk(L)
	for _, p := range pref {
		if p.H.C > p.last() {
			return false
		}
	}
	return true
}

func walCommitLe(I []Op) bool { return commitLeFrom(keep(lastHS(I).C, walLive(I))) }

func needsDropFrom(I []Op, k int) bool {
	if k > len(I) {
		k = len(I)
	}
	c := lastHS(I).C
	R := I[k:]
	for j := len(R) - 1; j >= 0; j-- {
		if R[j].K == KDrop {
			return false
		}
		if R[j].K == KSnap && c < R[j].MI {
			return true
		}
	}
	return false
}

func restartHist(I []Op, k int) []Op {
	if needsDropFrom(I, k) {
		return append(append([]Op(nil), I...), Op{K: KDrop, H: lastHS(I)})
	}
	return I
}

func readFacts(s *Sigma) bool {
	for j, e := range s.Es {
		if e.I != s.BI+1+uint64(j) {
			return false
		}
	}
	if !(s.BI <= s.H.C && s.H.C <= s.last()) {
		return false
	}
	if !s.HasSn && !(s.BI == 0 && s.BT == 0) {
		return false
	}
	return true
}

func pre(I []Op) (*Sigma, bool) {
	s := walRead(I)
	if s == nil || !walCommitLe(I) || !readFacts(s) || s.H.C < 1 || s.H.T == 0 {
		return s, false
	}
	return s, true
}

func commitsMono(I []Op) bool {
	var c uint64
	for _, o := range I {
		if o.K == KSave && !hsEmpty(o.H) {
			if o.H.C < c {
				return false
			}
			c = o.H.C
		}
	}
	return true
}

// ---------------- the real WAL ----------------

var lg = zap.NewNop()

func toEnts(es []Ent) []*raftpb.Entry {
	var out []*raftpb.Entry
	for _, e := range es {
		out = append(out, &raftpb.Entry{Index: new(e.I), Term: new(e.T), Type: new(raftpb.EntryNormal), Data: []byte(fmt.Sprintf("d%d.%d", e.I, e.T))})
	}
	return out
}

func applyOp(w *wal.WAL, o Op) error {
	if o.K == KSnap {
		return w.SaveSnapshot(&walpb.Snapshot{Index: new(o.MI), Term: new(o.MT), ConfState: &raftpb.ConfState{}})
	}
	return w.Save(&raftpb.HardState{Term: new(o.H.T), Vote: new(o.H.V), Commit: new(o.H.C)}, toEnts(o.Es))
}

type GoRead struct {
	Err    error
	H      HS
	SI, ST uint64
	Es     []Ent
}

// bootRestart: openWALFromSnapshot (with recoverSnapshot's newest valid entry). Returns the WAL
// open in write mode (nil on error, a Fatal).
func bootRestart(dir string) (GoRead, *wal.WAL) {
	snaps, err := wal.ValidSnapshotEntries(lg, dir)
	if err != nil {
		return GoRead{Err: err}, nil
	}
	var ws walpb.Snapshot
	if len(snaps) > 0 {
		idx := 0
		for i, s := range snaps {
			if s.GetIndex() >= snaps[idx].GetIndex() {
				idx = i
			}
		}
		ws.Index, ws.Term = new(snaps[idx].GetIndex()), new(snaps[idx].GetTerm())
	}
	repaired := false
	for {
		w, err := wal.Open(lg, dir, &ws)
		if err != nil {
			return GoRead{Err: err}, nil
		}
		_, st, ents, err := w.ReadAll()
		if err != nil {
			w.Close()
			if repaired || !errors.Is(err, io.ErrUnexpectedEOF) {
				return GoRead{Err: err}, nil
			}
			if !wal.Repair(lg, dir) {
				return GoRead{Err: err}, nil
			}
			repaired = true
			continue
		}
		if err := w.RecordSnapshotDrop(); err != nil {
			w.Close()
			return GoRead{Err: err}, nil
		}
		r := GoRead{H: HS{st.GetTerm(), st.GetVote(), st.GetCommit()}, SI: ws.GetIndex(), ST: ws.GetTerm()}
		for _, e := range ents {
			r.Es = append(r.Es, Ent{e.GetIndex(), e.GetTerm()})
		}
		return r, w
	}
}

func agree(s *Sigma, g GoRead) bool {
	if g.H != s.H || g.SI != s.BI || g.ST != s.BT || len(g.Es) != len(s.Es) {
		return false
	}
	for i := range g.Es {
		if g.Es[i] != s.Es[i] {
			return false
		}
	}
	return true
}

// decodeHist: the files' records as ops, and for each file the number of ops before it.
// Create's Snap(0,0) dropped; a cut's repeated state is a Save(state, []) (a no-op of the model).
func decodeHist(dir string) ([]Op, []string, []int) {
	ns, _ := filepath.Glob(filepath.Join(dir, "*.wal"))
	sort.Strings(ns)
	var ops []Op
	var pend []Ent
	var starts []int
	first := true
	flush := func() {
		if len(pend) > 0 {
			ops = append(ops, Op{K: KSave, Es: pend})
			pend = nil
		}
	}
	for _, n := range ns {
		starts = append(starts, len(ops))
		b, err := os.ReadFile(n)
		if err != nil {
			break
		}
		off := 0
		for off+8 <= len(b) {
			var lf int64
			for i := 7; i >= 0; i-- {
				lf = lf<<8 | int64(b[off+i])
			}
			if lf == 0 {
				break
			}
			rb, pb := int64(uint64(lf)&^(uint64(0xff)<<56)), int64(0)
			if lf < 0 {
				pb = int64((uint64(lf) >> 56) & 0x7)
			}
			if off+8+int(rb+pb) > len(b) {
				break
			}
			var r walpb.Record
			if err := proto.Unmarshal(b[off+8:off+8+int(rb)], &r); err != nil {
				break
			}
			off += 8 + int(rb+pb)
			switch r.GetType() {
			case wal.SnapshotType:
				flush()
				var s walpb.Snapshot
				proto.Unmarshal(r.GetData(), &s)
				if first && s.GetIndex() == 0 && s.GetTerm() == 0 {
					first = false
					continue
				}
				first = false
				ops = append(ops, Op{K: KSnap, MI: s.GetIndex(), MT: s.GetTerm()})
			case wal.EntryType:
				var e raftpb.Entry
				proto.Unmarshal(r.GetData(), &e)
				pend = append(pend, Ent{e.GetIndex(), e.GetTerm()})
			case wal.StateType:
				var h raftpb.HardState
				proto.Unmarshal(r.GetData(), &h)
				ops = append(ops, Op{K: KSave, H: HS{h.GetTerm(), h.GetVote(), h.GetCommit()}, Es: pend})
				pend = nil
			case wal.SnapDropType:
				flush()
				h, err := wal.UnmarshalSnapDrop(r.GetData())
				if err != nil {
					ops = append(ops, Op{K: KDrop, H: HS{C: 1 << 62}})
					continue
				}
				ops = append(ops, Op{K: KDrop, H: HS{h.GetTerm(), h.GetVote(), h.GetCommit()}})
			}
		}
	}
	return ops, ns, starts
}

// the op index the read of a restart at start index si starts at (Open's searchIndex)
func readPos(ns []string, starts []int, si uint64) int {
	for i := len(ns) - 1; i >= 0; i-- {
		var seq, idx uint64
		fmt.Sscanf(filepath.Base(ns[i]), "%016x-%016x.wal", &seq, &idx)
		if si >= idx {
			return starts[i]
		}
	}
	return 0
}

func copyDir(t *testing.T, src, dst string) {
	if out, err := exec.Command("cp", "-a", src, dst).CombinedOutput(); err != nil {
		t.Fatalf("cp: %v %s", err, out)
	}
}

func tailFile(dir string) string {
	ns, _ := filepath.Glob(filepath.Join(dir, "*.wal"))
	sort.Strings(ns)
	return ns[len(ns)-1]
}

func sameSig(a, b *Sigma) bool {
	if a == nil || b == nil {
		return a == nil && b == nil
	}
	x, y := *a, *b
	if len(x.Es) == 0 {
		x.Es = nil
	}
	if len(y.Es) == 0 {
		y.Es = nil
	}
	return reflect.DeepEqual(x, y)
}

type Stats struct {
	images, pre, goErr, readMism, histBad, needs0Neq, needsKNeq, lemmaBad, cleBad, drops, decodeNeq int
	tornImgs, tornBad, dropTorn, dropTornBad, restarts, restartErr                                  int
	purges                                                                                          int
	gImgs, gDrop, gAdmit, gF4Bad, gCleNeq, gCleFalse, gNeedsDrop, excl, exclG, oldNotNew, newNotOld int
	postN, postBad, postCleBad, postGrace int
	firsts                                                                                          []string
}

func (st *Stats) note(tag, s string) {
	for _, f := range st.firsts {
		if strings.HasPrefix(f, tag) {
			return
		}
	}
	st.firsts = append(st.firsts, tag+": "+s)
}

// checkImage: the real restart on a copy whose (tracked, whole) history is I.
func checkImage(t *testing.T, img string, I []Op, purged bool, st *Stats) {
	st.images++
	dec0, ns, starts := decodeHist(img)
	if !purged && (!sameSig(walRead(dec0), walRead(I)) || lastHS(dec0) != lastHS(I) || walCommitLe(dec0) != walCommitLe(I)) {
		st.decodeNeq++
		st.note("decodeNeq", fmt.Sprintf("I=%v dec=%v", I, dec0))
	}
	// F4: walFiles' eager-fold conjuncts over walLive, on the images a graceful Close can leave
	// (walRecs_closeAU's hb: the live eager fold's base within its commit)
	if !purged {
		hasDrop := false
		for _, o := range I {
			if o.K == KDrop {
				hasDrop = true
			}
		}
		live := walLive(I)
		lf, _ := foldChk(live)
		rf, _ := foldChk(I)
		rd := walRead(I)
		oldOK := rd != nil && sameSig(rf, rd) && commitLeFrom(I)
		newOK := rd != nil && sameSig(lf, rd) && commitLeFrom(live)
		if oldOK && !newOK {
			st.oldNotNew++
			st.note("oldNotNew", fmt.Sprintf("I=%v", I))
		}
		if newOK && !oldOK {
			st.newNotOld++
		}
		if rd != nil && sameSig(rf, rd) && !sameSig(lf, rd) {
			st.excl++
		}
		if lf != nil && lf.BI <= lf.H.C {
			st.gImgs++
			if hasDrop {
				st.gDrop++
			}
			if !sameSig(lf, rd) {
				st.gF4Bad++
				st.note("gF4Bad", fmt.Sprintf("I=%v live=%+v read=%+v", I, lf, rd))
			} else if rf == nil || !sameSig(rf, rd) {
				st.gAdmit++
			}
			if rd != nil && sameSig(rf, rd) && !sameSig(lf, rd) {
				st.exclG++
			}
			if commitLeFrom(live) != walCommitLe(I) {
				st.gCleNeq++
				st.note("gCleNeq", fmt.Sprintf("I=%v", I))
			}
			if !commitLeFrom(live) {
				st.gCleFalse++
			}
			if needsDropFrom(I, 0) {
				st.gNeedsDrop++
				st.note("gNeedsDrop", fmt.Sprintf("I=%v", I))
			}
		}
	}
	s, ok := pre(I)
	if !ok {
		return
	}
	st.pre++
	g, w := bootRestart(img)
	if w != nil {
		w.Close()
	}
	if g.Err != nil {
		st.goErr++
		return
	}
	if !agree(s, g) {
		st.readMism++
		st.note("readMism", fmt.Sprintf("mono=%v I=%v\n   lean=%+v\n   go=%+v", commitsMono(I), I, *s, g))
	}
	dec1, _, _ := decodeHist(img)
	wrote := len(dec1) == len(dec0)+1 && dec1[len(dec1)-1].K == KDrop
	if !wrote && len(dec1) != len(dec0) {
		st.histBad++
		st.note("histBad", fmt.Sprintf("I=%v before=%v after=%v", I, dec0, dec1))
	}
	if wrote {
		st.drops++
		if dec1[len(dec1)-1].H != lastHS(I) {
			st.histBad++
			st.note("dropHS", fmt.Sprintf("I=%v drop=%v", I, dec1[len(dec1)-1]))
		}
	}
	if needsDropFrom(I, 0) != wrote {
		st.needs0Neq++
		st.note("needs0Neq", fmt.Sprintf("wrote=%v I=%v", wrote, I))
	}
	kd := readPos(ns, starts, g.SI)
	if needsDropFrom(dec0, kd) != wrote {
		st.needsKNeq++
		st.note("needsKNeq", fmt.Sprintf("wrote=%v k=%d dec=%v", wrote, kd, dec0))
	}
	I2 := I
	if wrote {
		I2 = append(append([]Op(nil), I...), dec1[len(dec1)-1])
	}
	if !sameSig(walRead(I2), walRead(I)) {
		st.lemmaBad++
		st.note("lemmaBad", fmt.Sprintf("I=%v", I))
	}
	// F4/walRecs after the restart: the live eager fold of the history after bootstrap is what Go read
	if !purged {
		st.postN++
		lf2, _ := foldChk(walLive(I2))
		if !sameSig(lf2, s) || !agree(lf2, g) {
			st.postBad++
			st.note("postBad", fmt.Sprintf("I2=%v live=%+v go=%+v", I2, lf2, g))
		}
		if !commitLeFrom(walLive(I2)) {
			st.postCleBad++
			st.note("postCleBad", fmt.Sprintf("I2=%v", I2))
		}
		if lf2 != nil && lf2.BI <= lf2.H.C {
			st.postGrace++
		}
	}
	if !walCommitLe(I2) {
		st.cleBad++
		st.note("cleBad", fmt.Sprintf("I2=%v", I2))
	}
	// a crash inside RecordSnapshotDrop: the drop record torn; the next restart must read walRead I
	if wrote {
		for trial := 0; trial < 2; trial++ {
			st.dropTorn++
			t2 := img + "-dt"
			copyDir(t, img, t2)
			f := tailFile(t2)
			fi, _ := os.Stat(f)
			_ = fi
			// find the end of the data (the drop record is the last one): cut within its last bytes
			b, _ := os.ReadFile(f)
			end := len(bytes.TrimRight(b, "\x00"))
			cut := end - 1 - rand.Intn(20)
			if trial == 0 {
				os.Truncate(f, int64(cut))
			} else {
				fh, _ := os.OpenFile(f, os.O_WRONLY, 0)
				fh.WriteAt(make([]byte, end-cut), int64(cut))
				fh.Close()
			}
			g2, w2 := bootRestart(t2)
			if w2 != nil {
				w2.Close()
			}
			if g2.Err == nil && !agree(s, g2) {
				st.dropTornBad++
				st.note("dropTornBad", fmt.Sprintf("I=%v go=%+v", I, g2))
			}
			dec2, _, _ := decodeHist(t2)
			if g2.Err == nil && !(reflect.DeepEqual(dec2, dec0) || reflect.DeepEqual(dec2, dec1)) {
				st.dropTornBad++
				st.note("dropTornHist", fmt.Sprintf("I=%v dec=%v", I, dec2))
			}
			os.RemoveAll(t2)
		}
	}
}

type Cfg struct {
	mono, torn, purge bool
}

// a session: ops with restarts (bootstrap, as etcd's) between; commit/term as raft would continue
func runOne(t *testing.T, r *rand.Rand, cfg Cfg, st *Stats) {
	base, _ := os.MkdirTemp(t.TempDir(), "run")
	defer os.RemoveAll(base)
	dir := filepath.Join(base, "wal")
	w, err := wal.Create(lg, dir, []byte("md"))
	if err != nil {
		t.Fatal(err)
	}
	var I []Op // the tracked history (Lean's WalHist)
	purged := false
	maxI, term, commit := uint64(0), uint64(1), uint64(0)
	n := 4 + r.Intn(12)
	imgN := 0
	for k := 0; k < n; k++ {
		x := r.Intn(20)
		switch {
		case x < 3: // restart (crash or clean: the files are the same after Sync)
			w.Close()
			dec0, _, _ := decodeHist(dir)
			g, nw := bootRestart(dir)
			st.restarts++
			if nw == nil {
				st.restartErr++
				return
			}
			w = nw
			dec1, _, _ := decodeHist(dir)
			if len(dec1) == len(dec0)+1 {
				I = append(I, dec1[len(dec1)-1])
			}
			commit, term = g.H.C, g.H.T
			if term == 0 {
				term = 1
			}
			maxI = g.SI + uint64(len(g.Es))
			continue
		case x < 7: // SaveSnapshot: a received one (above commit, maybe dangling) or the apply loop's
			var o Op
			if r.Intn(2) == 0 && commit > 0 {
				o = Op{K: KSnap, MI: uint64(1 + r.Intn(int(commit))), MT: term}
			} else {
				o = Op{K: KSnap, MI: commit + uint64(1+r.Intn(6)), MT: term}
			}
			if err := applyOp(w, o); err != nil {
				return
			}
			I = append(I, o)
			if o.MI > commit && r.Intn(2) == 0 { // raft's Save after a received snapshot
				commit = o.MI
				if maxI < o.MI {
					maxI = o.MI
				}
				h := Op{K: KSave, H: HS{T: term, C: commit}}
				if err := applyOp(w, h); err != nil {
					return
				}
				I = append(I, h)
			}
			if cfg.purge && o.MI <= commit && r.Intn(2) == 0 {
				w.ReleaseLockTo(o.MI)
				ns, _ := filepath.Glob(filepath.Join(dir, "*.wal"))
				sort.Strings(ns)
				for _, f := range ns[:len(ns)-1] {
					l, err := fileutil.TryLockFile(f, os.O_WRONLY, fileutil.PrivateFileMode)
					if err != nil {
						break
					}
					os.Remove(f)
					l.Close()
					purged = true
					st.purges++
				}
			}
		default:
			if r.Intn(5) == 0 {
				term++
			}
			var es []Ent
			if r.Intn(4) > 0 {
				a := uint64(1 + r.Intn(int(maxI)+1))
				if a <= commit { // raft never overwrites committed entries
					a = commit + 1
				}
				b := a + uint64(r.Intn(4))
				es = make([]Ent, 0)
				for i := a; i <= b; i++ {
					es = append(es, Ent{i, term})
				}
				maxI = b
			}
			if cfg.mono {
				if maxI > commit && r.Intn(2) == 0 {
					commit += uint64(1 + r.Intn(int(maxI-commit)))
				}
			} else if r.Intn(4) == 0 {
				commit = uint64(r.Intn(int(maxI) + 2))
			} else if maxI > commit && r.Intn(2) == 0 {
				commit += uint64(1 + r.Intn(int(maxI-commit)))
			}
			o := Op{K: KSave, H: HS{T: term, C: commit}, Es: es}
			if err := applyOp(w, o); err != nil {
				return
			}
			I = append(I, o)
		}
		if err := w.Sync(); err != nil {
			t.Fatal(err)
		}
		imgN++
		img := filepath.Join(base, fmt.Sprintf("img%d", imgN))
		copyDir(t, dir, img)
		checkImage(t, img, I, purged, st)
		os.RemoveAll(img)
		if cfg.torn && I[len(I)-1].K == KSave && len(I[len(I)-1].Es) > 0 {
			img := filepath.Join(base, "torn")
			copyDir(t, dir, img)
			f := tailFile(img)
			b, _ := os.ReadFile(f)
			end := len(bytes.TrimRight(b, "\x00"))
			cut := end - 1 - rand.Intn(120)
			if cut < 0 {
				cut = 0
			}
			os.Truncate(f, int64(cut))
			st.tornImgs++
			g, w2 := bootRestart(img)
			if w2 != nil {
				w2.Close()
			}
			if g.Err == nil {
				good := false
				for j := len(I); j >= 0 && !good; j-- {
					if s, ok := pre(I[:j]); ok && agree(s, g) {
						good = true
					}
					if s := walRead(I[:j]); s != nil && agree(s, g) {
						good = true
					}
				}
				_, okB := pre(I[:len(I)-1])
				_, okA := pre(I)
				if !good && !purged && okB && okA {
					st.tornBad++
					st.note("tornBad", fmt.Sprintf("I=%v go=%+v", I, g))
				}
			}
			os.RemoveAll(img)
		}
	}
	w.Close()
}

var (
	flagN        = flag.Int("walmarkerf4.n", 40, "random sessions (the review's long runs: 600 or 1500)")
	flagSeed     = flag.Int64("walmarkerf4.seed", 38, "random seed")
	flagTorn     = flag.Bool("walmarkerf4.torn", true, "tear tails after a Save")
	flagSmallSeg = flag.Bool("walmarkerf4.smallseg", false, "400-byte segments (cuts)")
	flagPurge    = flag.Bool("walmarkerf4.purge", false, "purges (ReleaseLockTo, then remove)")
	flagNonMono  = flag.Bool("walmarkerf4.nonmono", false, "allow decreasing saved commits")
)

func TestRandom(t *testing.T) {
	seed := *flagSeed
	iters := *flagN
	cfg := Cfg{mono: !*flagNonMono, torn: *flagTorn, purge: *flagPurge}
	old := wal.SegmentSizeBytes
	wal.SegmentSizeBytes = 1 << 20
	if *flagSmallSeg {
		wal.SegmentSizeBytes = 400
	}
	defer func() { wal.SegmentSizeBytes = old }()
	r := rand.New(rand.NewSource(seed))
	st := &Stats{}
	for it := 0; it < iters; it++ {
		runOne(t, r, cfg, st)
	}
	t.Logf("seed=%d cfg=%+v small=%v N=%d restarts=%d (err %d) purges=%d | images=%d pre=%d goErr=%d drops=%d | readMism=%d histBad=%d needs0Neq=%d needsKNeq=%d lemmaBad=%d cleBad=%d decodeNeq=%d | torn=%d tornBad=%d dropTorn=%d dropTornBad=%d",
		seed, cfg, *flagSmallSeg, iters, st.restarts, st.restartErr, st.purges, st.images, st.pre, st.goErr, st.drops,
		st.readMism, st.histBad, st.needs0Neq, st.needsKNeq, st.lemmaBad, st.cleBad, st.decodeNeq, st.tornImgs, st.tornBad, st.dropTorn, st.dropTornBad)
	t.Logf("F4: graceful(hb) images=%d withDrop=%d admittedNew=%d F4bad=%d cleNeq=%d cleFalse=%d needsDrop=%d | all images: oldNotNew=%d newNotOld=%d exclAny=%d exclGraceful=%d | post-restart n=%d liveFoldBad=%d liveCleBad=%d hbAfter=%d",
		st.gImgs, st.gDrop, st.gAdmit, st.gF4Bad, st.gCleNeq, st.gCleFalse, st.gNeedsDrop, st.oldNotNew, st.newNotOld, st.excl, st.exclG, st.postN, st.postBad, st.postCleBad, st.postGrace)
	if st.gF4Bad+st.gCleNeq+st.gNeedsDrop+st.postBad+st.postCleBad > 0 {
		t.Errorf("F4 check failed")
	}
	for _, f := range st.firsts {
		t.Log(f)
	}
	// The contract's claims, on every image meeting its pre: the read, the history after the restart, the
	// drop decision (from 0 and from the read position), the lemma, commit-le, crash images.
	if st.readMism+st.histBad+st.needs0Neq+st.needsKNeq+st.lemmaBad+st.cleBad+st.tornBad+st.dropTornBad > 0 {
		t.Errorf("the drafted reader disagrees with Go (see the counts and the first cases above)")
	}
}

// Fixed traces.
func sv(t, c uint64, es ...Ent) Op { return Op{K: KSave, H: HS{T: t, C: c}, Es: es} }
func sn(i, t uint64) Op            { return Op{K: KSnap, MI: i, MT: t} }
func rg(a, b, t uint64) []Ent {
	var o []Ent
	for i := a; i <= b; i++ {
		o = append(o, Ent{i, t})
	}
	return o
}

const RESTART = -1

func TestTraces(t *testing.T) {
	R := Op{K: RESTART}
	cases := []struct {
		name string
		H    []Op
	}{
		// R3-38: a dangling received snapshot 10@1 (crash before its Save), restart (drop), commit later passes 10
		{"R3-38", []Op{sv(1, 5, rg(1, 6, 1)...), sn(10, 1), R, sv(2, 6, rg(7, 13, 2)...), sv(2, 13), R}},
		{"R3-38 two restarts", []Op{sv(1, 5, rg(1, 6, 1)...), sn(10, 1), R, R, sv(2, 13, rg(7, 13, 2)...), R}},
		{"R3-34-like (snap then save, F1)", []Op{sv(1, 1, rg(1, 6, 1)...), sn(3, 1), sv(1, 4), sn(4, 1), R}},
		// decreasing commit: a decided start record dropped later (open point 1)
		{"decr: decided start dropped", []Op{sv(1, 1, rg(1, 6, 1)...), sn(4, 1), sv(1, 4), sv(1, 2), R, sv(1, 5), sn(4, 1), R}},
		{"decr: decided start dropped, no 2nd rec", []Op{sv(1, 1, rg(1, 6, 1)...), sn(4, 1), sv(1, 4), sv(1, 2), R, sv(1, 5), R}},
		// open point 2: dangling record in a file before the read's file (purge not needed)
		// R3-34: dangling 10@2 over 1..12@1 (commit 5), restart, the t3 leader overwrites from 8 and commits 15
		{"R3-34", []Op{sv(1, 5, rg(1, 12, 1)...), sn(10, 2), R, sv(3, 15, rg(8, 15, 3)...), R}},
		{"R3-34 crash-restart-crash", []Op{sv(1, 5, rg(1, 12, 1)...), sn(10, 2), R, R, sv(3, 15, rg(8, 15, 3)...), sn(12, 3), sv(3, 15), R}},
		// a decided received snapshot re-received after a drop of an earlier dangling copy
		{"dangling then same idx decided", []Op{sv(1, 5, rg(1, 6, 1)...), sn(10, 2), R, sn(10, 2), sv(2, 10), sv(2, 12, rg(11, 12, 2)...), R}},
		{"stale drop F1-like", []Op{sv(1, 3, rg(1, 6, 1)...), sn(8, 1), R, sv(2, 8, rg(7, 9, 2)...), sn(8, 1), sv(2, 8), R}},
	}
	for _, c := range cases {
		st := &Stats{}
		base, _ := os.MkdirTemp(t.TempDir(), "tr")
		dir := filepath.Join(base, "wal")
		w, _ := wal.Create(lg, dir, []byte("md"))
		var I []Op
		for _, o := range c.H {
			if o.K == RESTART {
				w.Close()
				dec0, _, _ := decodeHist(dir)
				img := filepath.Join(base, "img")
				copyDir(t, dir, img)
				checkImage(t, img, I, false, st)
				os.RemoveAll(img)
				g, nw := bootRestart(dir)
				if nw == nil {
					t.Logf("%s: restart error %v", c.name, g.Err)
					break
				}
				w = nw
				dec1, _, _ := decodeHist(dir)
				if len(dec1) == len(dec0)+1 {
					I = append(I, dec1[len(dec1)-1])
				}
				s := walRead(I)
				t.Logf("%s: restart go=%+v lean=%+v", c.name, g, s)
				continue
			}
			if err := applyOp(w, o); err != nil {
				t.Logf("%s: op err %v", c.name, err)
				break
			}
			I = append(I, o)
			w.Sync()
		}
		w.Close()
		os.RemoveAll(base)
		t.Logf("%s: I=%v pre-images=%d readMism=%d histBad=%d needs0Neq=%d needsKNeq=%d cleBad=%d %v", c.name, I, st.pre, st.readMism, st.histBad, st.needs0Neq, st.needsKNeq, st.cleBad, st.firsts)
		bad := st.readMism + st.histBad + st.needs0Neq + st.needsKNeq + st.cleBad
		if strings.HasPrefix(c.name, "decr:") {
			// review F1: decreasing saved commits, which walCommitMono excludes; the first is the
			// counterexample (a decided start record dropped later)
			if !commitsMono(I) {
				t.Logf("%s: not walCommitMono (excluded by the contract's pre)", c.name)
			}
			continue
		}
		if bad > 0 {
			t.Errorf("%s: the drafted reader disagrees with Go", c.name)
		}
	}
}

// open point 2/3: a dangling record in a file before the read's file (enti lowered by an overwrite,
// a cut names the next file below the record's index).
func TestEarlierFile(t *testing.T) {
	old := wal.SegmentSizeBytes
	defer func() { wal.SegmentSizeBytes = old }()
	for _, seg := range []int64{200, 300, 400, 600} {
		wal.SegmentSizeBytes = seg
		base, _ := os.MkdirTemp(t.TempDir(), "ef")
		dir := filepath.Join(base, "wal")
		w, _ := wal.Create(lg, dir, []byte("md"))
		H := []Op{sv(1, 3, rg(1, 3, 1)...), sn(8, 1), sv(1, 3, rg(4, 5, 1)...), sv(1, 7, rg(6, 7, 1)...), sn(7, 1), sv(1, 7)}
		var I []Op
		for _, o := range H {
			applyOp(w, o)
			I = append(I, o)
			w.Sync()
		}
		w.Close()
		ns, _ := filepath.Glob(filepath.Join(dir, "*.wal"))
		for i := range ns {
			ns[i] = filepath.Base(ns[i])
		}
		dec0, _, starts := decodeHist(dir)
		g, nw := bootRestart(dir)
		dec1, _, _ := decodeHist(dir)
		wrote := len(dec1) > len(dec0)
		t.Logf("seg=%d files=%v starts=%v go=%+v wroteDrop=%v needsDropFrom(I,0)=%v", seg, ns, starts, g, wrote, needsDropFrom(I, 0))
		// the cut-naming argument (wal.go:1266-1272): Go's decision, over the files it read, is the whole
		// history's
		if wrote != needsDropFrom(I, 0) {
			t.Errorf("seg=%d: Go wrote a drop: %v, walNeedsDrop: %v", seg, wrote, needsDropFrom(I, 0))
		}
		if nw == nil {
			continue
		}
		if wrote {
			I = append(I, dec1[len(dec1)-1])
		}
		Iref := I
		if !wrote && needsDropFrom(I, 0) { // the tester's whole-image rule
			Iref = append(append([]Op(nil), I...), Op{K: KDrop, H: lastHS(I)})
		}
		o := sv(1, 9, rg(8, 9, 1)...)
		applyOp(nw, o)
		I = append(I, o)
		Iref = append(append([]Op(nil), Iref...), o)
		nw.Close()
		g2, w2 := bootRestart(dir)
		if w2 != nil {
			w2.Close()
		}
		t.Logf("   2nd restart go=%+v\n   walRead(actual hist)=%+v\n   walRead(tester-rule hist)=%+v", g2, walRead(I), walRead(Iref))
		if g2.Err == nil && !agree(walRead(I), g2) {
			t.Errorf("seg=%d: the second restart's read differs from walRead", seg)
		}
		os.RemoveAll(base)
	}
}
