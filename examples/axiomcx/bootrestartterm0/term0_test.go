package bootrestartterm0

// TestRestartTermZero (joint review of int-b2-fix/2026-11-28 @ 3ce80bc0c6, section A, rows 3/4): the restart
// contract's bootOkR claims `ciRaftTerm γA.ci σ.hs.Term'` (Hrt), `applyThread γA ⟨i, i, 0, false⟩` (Hthr: the
// cindex field holds the stored index i) and `isCI cil γA.ci (srvCITriple0 γ.cl)`, whose pair-mutex invariant
// holds `k = 0 ∨ srvCITriple0 cl k t rt`, and srvCITriple0 includes `rt ≠ 0`. Together: i ≠ 0 → σ.hs.Term ≠ 0.
// The contract's premises (srvFiles, walReadFacts, σ.b ≤ i ≤ σ.commit, the image, srvCIPair of the stored pair)
// say nothing of σ.hs.Term. This test gives a stopped member's WAL one more Save of a hard state with term 0
// (same commit, through etcd's own wal package) and restarts: bootstrap succeeds, the cindex's consistentIndex
// is the stored index (non-zero) and its raftTerm is 0, so the post's pair invariant is false of the heap.
// (Not a panic: the Go side of a premise gap. A Lean counterexample would need the restart contract's
// premises, a committed entry of the cluster among them.)

import (
	"reflect"
	"testing"
	"time"

	"go.uber.org/zap"

	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/etcdserver"

	"go.etcd.io/etcd/server/v3/storage/wal"
	"go.etcd.io/raft/v3/raftpb"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/walarea"
)

func ciFields(s *etcdserver.EtcdServer) (ci, term, raftTerm uint64) {
	c := reflect.ValueOf(s).Elem().FieldByName("consistIndex").Elem().Elem()
	return c.FieldByName("consistentIndex").Uint(), c.FieldByName("term").Uint(), c.FieldByName("raftTerm").Uint()
}

func TestRestartTermZero(t *testing.T) {
	t.Chdir(t.TempDir())
	walarea.Reset(t, name)
	lg := zap.NewNop()
	s, err := buildMember(lg)
	if err != nil {
		t.Fatal(err)
	}
	s.Start()
	stop(s)

	walDir := etcdstart.WALBase + "/" + name + ".etcd" + "/wal"
	snaps, err := wal.ValidSnapshotEntries(lg, walDir)
	if err != nil {
		t.Fatal(err)
	}
	last := snaps[len(snaps)-1]
	w, err := wal.Open(lg, walDir, last)
	if err != nil {
		t.Fatal(err)
	}
	_, st, ents, err := w.ReadAll()
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("before: term=%d vote=%d commit=%d ents=%d", st.GetTerm(), st.GetVote(), st.GetCommit(), len(ents))
	hs := &raftpb.HardState{Term: new(uint64(0)), Vote: new(uint64(0)), Commit: new(st.GetCommit())}
	if err := w.Save(hs, nil); err != nil {
		t.Fatal(err)
	}
	w.Close()

	// NewServer = bootstrap + construction; nothing in the construction touches the cindex's fields
	// (no SetRaftTerm / SetConsistentIndex before NewServer returns).
	s2, err := buildMember(lg)
	if err != nil {
		t.Fatalf("restart returned an error: %v", err)
	}
	ci, term, rt := ciFields(s2)
	t.Logf("after NewServer: consistentIndex=%d term=%d raftTerm=%d", ci, term, rt)
	if ci != 0 && rt == 0 {
		t.Logf("CONFIRMED: stored index %d != 0 with raftTerm 0: bootOkR's pair invariant (k = 0 or rt != 0) is false", ci)
	} else {
		t.Fatalf("not exhibited: ci=%d rt=%d", ci, rt)
	}
}

const (
	name       = "bootrestartterm0"
	peerAddr   = "127.0.0.1:23841"
	clientAddr = "127.0.0.1:23842"
)

func buildMember(lg *zap.Logger) (*etcdserver.EtcdServer, error) {
	peer := types.URLs{{Scheme: "http", Host: peerAddr}}
	return etcdstart.BuildServer(name, peer, clientAddr, types.URLsMap{name: peer}, name, 1, 1, lg)
}

// TestFirstStartFields: bootOk's Hthr (m0 = (0,0) on a fresh directory, so field 0) and Hrt (raftTerm 0), and
// NewServer's srvBuiltG `ciRaftTerm γ.ci 0`, as Go leaves the cindex when NewServer returns on a first start.
func TestFirstStartFields(t *testing.T) {
	t.Chdir(t.TempDir())
	walarea.Reset(t, name)
	s, err := buildMember(zap.NewNop())
	if err != nil {
		t.Fatal(err)
	}
	ci, term, rt := ciFields(s)
	t.Logf("first start, after NewServer: consistentIndex=%d term=%d raftTerm=%d", ci, term, rt)
	if ci != 0 || rt != 0 {
		t.Fatalf("unexpected: ci=%d rt=%d", ci, rt)
	}
}

// TestRestartFields: the ordinary restart (no WAL change): consistentIndex the stored index, raftTerm the hard
// state's term (bootOkR's Hthr and Hrt).
func TestRestartFields(t *testing.T) {
	t.Chdir(t.TempDir())
	walarea.Reset(t, name)
	lg := zap.NewNop()
	s, err := buildMember(lg)
	if err != nil {
		t.Fatal(err)
	}
	s.Start()
	stop(s)
	s2, err := buildMember(lg)
	if err != nil {
		t.Fatal(err)
	}
	ci, term, rt := ciFields(s2)
	t.Logf("restart, after NewServer: consistentIndex=%d term=%d raftTerm=%d", ci, term, rt)
}

func stop(s *etcdserver.EtcdServer) {
	for s.AppliedIndex() < 1 {
		time.Sleep(time.Millisecond)
	}
	s.HardStop()
}
