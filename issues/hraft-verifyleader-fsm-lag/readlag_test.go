// Deterministic test for reads with VerifyLeader that miss a write another read has already observed. examples/hr3's
// readAt (way 2, as Consul's consistent reads) reads a server's FSM directly once that server's FSM has applied a
// Barrier of its current term and VerifyLeader has returned nil with the term unchanged. That covers every write that
// completed before the read began, but not a write that is committed and that another read has already returned:
// VerifyLeader does not wait for the leader's FSM to reach the commit index at the time of the read (Raft's read-only
// queries, Ongaro's dissertation 6.4, step 4), so a leader whose FSM lags reads a state older than one a finished
// read saw.
//
// Only the exported API is used. The test plays the clients itself, with readAt's sequence of raft calls (copied
// below, with a pause point between the final term check and the FSM read). The schedule is pinned by channels and
// by a user FSM (a one-key register as hr3's store) whose Apply of a given command blocks at a given server until the
// test releases it (an FSM that is slow to apply).
//
// Scenario (3 voters S1..S3, pre-vote on):
//  1. K, the first server elected, leads term T'. The register is empty.
//  2. Read r1 at K (way 2): K's Barrier of T' is applied, VerifyLeader returns nil, the term is still T'. r1 pauses
//     just before it reads K's FSM.
//  3. Partition {K} | the other two: j, one of them, is elected in term T > T'. Read r0 at j (way 2) issues j's
//     Barrier of T (so j's FSM has applied a barrier of its term) and returns the empty register.
//  4. j's FSM is set to block its Apply of W (Put "w"). A client sends W to j (its outcome stays unknown to the
//     test). j commits W with the other follower.
//  5. Heal: K steps down to term T, receives W with j's commit index and applies W (K's FSM does not block).
//  6. r1 goes on: it reads K's FSM, sees "w", and returns.
//  7. Read r2 at j (way 2), begun after r1 returned: j's barrier of T is applied (step 3), VerifyLeader returns nil,
//     the term is still T; r2 reads j's FSM, which has not applied W yet.
//
// r1 returned W's value and r2 began after r1 returned, so r2 must return it too (no other write exists); the test
// fails if r2 misses it. A goroutine releases j's FSM 300 ms after r2 began: with the fix (VerifyLeader responds
// from the FSM goroutine after the batches committed before it), r2's VerifyLeader waits for it and r2 sees "w".
package verifyreadfsmlagtest

import (
	"io"
	"sync"
	"testing"
	"time"

	"github.com/hashicorp/raft"
	"hraftissue/inproc"
)

const n = 3

// --- the FSM: a one-key register (hr3's store); Apply of the command blockCmd waits on release first, before it
// takes the mutex (the FSM goroutine is slow to apply it; the state stays readable)

type result struct {
	found bool
	value string
}

type store struct {
	mu      sync.Mutex
	present bool
	value   string

	bmu      sync.Mutex
	blockCmd string        // "" : none
	blocked  chan struct{} // closed when Apply of blockCmd waits
	release  chan struct{} // closed by the test
	applied  chan struct{} // closed when Apply of watchCmd has updated the state
	watchCmd string
	watched  bool
}

func newStore() *store {
	return &store{blocked: make(chan struct{}), release: make(chan struct{}), applied: make(chan struct{})}
}

func (s *store) Apply(l *raft.Log) interface{} {
	cmd := string(l.Data)
	s.bmu.Lock()
	block := s.blockCmd != "" && cmd == s.blockCmd
	if block {
		s.blockCmd = ""
	}
	s.bmu.Unlock()
	if block {
		close(s.blocked)
		<-s.release
	}
	s.mu.Lock()
	var res interface{}
	if cmd[0] == 'P' {
		s.present = true
		s.value = cmd[1:]
		res = result{}
	} else {
		res = result{found: s.present, value: s.value}
	}
	s.mu.Unlock()
	s.bmu.Lock()
	if !s.watched && s.watchCmd != "" && cmd == s.watchCmd {
		s.watched = true
		close(s.applied)
	}
	s.bmu.Unlock()
	return res
}

// read: the store's value now (a read of the FSM's state outside the log)
func (s *store) read() result {
	s.mu.Lock()
	defer s.mu.Unlock()
	return result{found: s.present, value: s.value}
}

func (s *store) Snapshot() (raft.FSMSnapshot, error) { return noSnap{}, nil }
func (s *store) Restore(rc io.ReadCloser) error       { return rc.Close() }

type noSnap struct{}

func (noSnap) Persist(sink raft.SnapshotSink) error { return sink.Close() }
func (noSnap) Release()                             {}

// --- the reads: hr3's readAt, way 2, without the client links (the test is the client), with a pause point

// readers: the term of each server's last completed Barrier (hr3's readers)
type readers struct {
	mu        sync.Mutex
	barrierIn []uint64
}

// waitFuture: hr3's
func waitFuture(f raft.Future) (error, bool) {
	errCh := make(chan error, 1)
	go func() { errCh <- f.Error() }()
	select {
	case err := <-errCh:
		return err, true
	case <-time.After(time.Second):
		return nil, false
	}
}

// readAt2: hr3's readAt for way 2; beforeRead (if not nil) runs after the final term check, before the FSM read
func readAt2(rs []*raft.Raft, st []*store, rd *readers, j int, beforeRead func()) (result, bool) {
	r := rs[j]
	term := r.CurrentTerm()
	rd.mu.Lock()
	have := rd.barrierIn[j] == term
	rd.mu.Unlock()
	if !have {
		if err, ok := waitFuture(r.Barrier(100 * time.Millisecond)); !ok || err != nil {
			return result{}, false
		}
		if r.CurrentTerm() != term {
			return result{}, false
		}
		rd.mu.Lock()
		rd.barrierIn[j] = term
		rd.mu.Unlock()
	}
	if err, ok := waitFuture(r.VerifyLeader()); !ok || err != nil {
		return result{}, false
	}
	if r.CurrentTerm() != term {
		return result{}, false
	}
	if beforeRead != nil {
		beforeRead()
	}
	return st[j].read(), true
}

// --- the network: partitions over inproc's nesting cuts

type links struct {
	nw  *inproc.Net
	cut [n + 1][n + 1]bool
}

func (l *links) set(a, b int, on bool) {
	if l.cut[a][b] != on {
		l.cut[a][b] = on
		l.nw.Cut(a, b, on)
	}
}

// partition: cut every link (both directions) between servers in different groups, open the others
func (l *links) partition(group [n + 1]int) {
	for a := 1; a <= n; a++ {
		for b := 1; b <= n; b++ {
			if a != b {
				l.set(a, b, group[a] != group[b])
			}
		}
	}
}

func waitFor(t *testing.T, what string, d time.Duration, cond func() bool) {
	t.Helper()
	deadline := time.Now().Add(d)
	for !cond() {
		if time.Now().After(deadline) {
			t.Fatalf("timed out waiting for %s", what)
		}
		time.Sleep(2 * time.Millisecond)
	}
}

func waitCh(t *testing.T, what string, d time.Duration, ch <-chan struct{}) {
	t.Helper()
	select {
	case <-ch:
	case <-time.After(d):
		t.Fatalf("timed out waiting for %s", what)
	}
}

func id(i int) raft.ServerID { return raft.ServerID(inproc.Addr(i)) }

func TestVerifyLeaderReadFSMLag(t *testing.T) {
	nw := inproc.NewNet(n)
	ln := &links{nw: nw}
	var servers []raft.Server
	for i := 1; i <= n; i++ {
		servers = append(servers, raft.Server{Suffrage: raft.Voter, ID: id(i), Address: inproc.Addr(i)})
	}

	rs := make([]*raft.Raft, n+1)
	st := make([]*store, n+1)
	rd := &readers{barrierIn: make([]uint64, n+1)}
	for i := 1; i <= n; i++ {
		conf := raft.DefaultConfig()
		conf.LocalID = id(i)
		conf.HeartbeatTimeout = 100 * time.Millisecond
		conf.ElectionTimeout = 100 * time.Millisecond
		conf.LeaderLeaseTimeout = 100 * time.Millisecond
		conf.CommitTimeout = 5 * time.Millisecond
		conf.SnapshotThreshold = 1 << 62
		logs := raft.NewInmemStore()
		stable := raft.NewInmemStore()
		snaps := raft.NewInmemSnapshotStore()
		trans := nw.Transport(i)
		if err := raft.BootstrapCluster(conf, logs, stable, snaps, trans, raft.Configuration{Servers: servers}); err != nil {
			t.Fatal(err)
		}
		st[i] = newStore()
		r, err := raft.NewRaft(conf, st[i], logs, stable, snaps, trans)
		if err != nil {
			t.Fatal(err)
		}
		rs[i] = r
	}
	resumeR1 := make(chan struct{})
	var releaseOnce sync.Once
	releaseJ := func(s *store) { releaseOnce.Do(func() { close(s.release) }) }
	var jStore *store
	t.Cleanup(func() {
		select {
		case <-resumeR1:
		default:
			close(resumeR1)
		}
		if jStore != nil {
			releaseJ(jStore)
		}
		ln.partition([n + 1]int{})
		done := make(chan struct{})
		go func() {
			for i := 1; i <= n; i++ {
				rs[i].Shutdown().Error()
			}
			close(done)
		}()
		select {
		case <-done:
		case <-time.After(10 * time.Second):
			t.Log("shutdown timed out")
		}
	})

	// 1. K: the first leader
	var k int
	waitFor(t, "a leader", 10*time.Second, func() bool {
		for i := 1; i <= n; i++ {
			if rs[i].State() == raft.Leader {
				k = i
				return true
			}
		}
		return false
	})
	termK := rs[k].CurrentTerm()

	// 2. r1 at K passes readAt's checks and pauses before reading K's FSM
	type readOut struct {
		res result
		ok  bool
	}
	r1Paused := make(chan struct{})
	r1Done := make(chan readOut, 1)
	go func() {
		res, ok := readAt2(rs, st, rd, k, func() {
			close(r1Paused)
			<-resumeR1
		})
		r1Done <- readOut{res, ok}
	}()
	select {
	case <-r1Paused:
	case out := <-r1Done:
		t.Fatalf("r1 at K failed its checks: %+v", out)
	case <-time.After(5 * time.Second):
		t.Fatal("timed out waiting for r1 to pass its checks at K")
	}
	if got := rs[k].CurrentTerm(); got != termK {
		t.Fatalf("K's term moved from %d to %d", termK, got)
	}

	// 3. {K} | the others: j is elected in a later term; r0 at j issues j's barrier of that term
	var group [n + 1]int
	group[k] = 1
	ln.partition(group)
	var j int
	waitFor(t, "a leader among the others", 10*time.Second, func() bool {
		for i := 1; i <= n; i++ {
			if i != k && rs[i].State() == raft.Leader && rs[i].CurrentTerm() > termK {
				j = i
				return true
			}
		}
		return false
	})
	termJ := rs[j].CurrentTerm()
	if res, ok := readAt2(rs, st, rd, j, nil); !ok || res.found {
		t.Fatalf("r0 at j (S%d): %+v ok=%v, want the empty register", j, res, ok)
	}
	rd.mu.Lock()
	if rd.barrierIn[j] != termJ {
		t.Fatalf("j's barrier term is %d, want %d", rd.barrierIn[j], termJ)
	}
	rd.mu.Unlock()

	// 4. j's FSM blocks its Apply of W; K's FSM reports when it has applied W; a client sends W to j
	const w = "Pw"
	jStore = st[j]
	st[j].bmu.Lock()
	st[j].blockCmd = w
	st[j].bmu.Unlock()
	st[k].bmu.Lock()
	st[k].watchCmd = w
	st[k].bmu.Unlock()
	wf := rs[j].Apply([]byte(w), 0) // its outcome stays unknown to the test (pending while the reads run)
	_ = wf
	waitCh(t, "j's FSM to reach W (W committed at j)", 5*time.Second, st[j].blocked)

	// 5. heal: K follows j and applies W
	ln.partition([n + 1]int{})
	waitCh(t, "K to apply W", 10*time.Second, st[k].applied)

	// 6. r1 reads K's FSM and returns
	close(resumeR1)
	var r1 readOut
	select {
	case r1 = <-r1Done:
	case <-time.After(5 * time.Second):
		t.Fatal("timed out waiting for r1 to return")
	}
	if !r1.ok || !r1.res.found || r1.res.value != "w" {
		t.Fatalf("r1 at K returned %+v ok=%v, want \"w\"", r1.res, r1.ok)
	}
	t.Logf("r1 at K (S%d, checks passed in term %d) returned %q", k, termK, r1.res.value)

	// 7. r2 at j, begun after r1 returned; j's FSM is released 300 ms later
	go func() {
		time.Sleep(300 * time.Millisecond)
		releaseJ(st[j])
	}()
	r2, ok := readAt2(rs, st, rd, j, nil)
	if !ok {
		t.Fatalf("r2 at j (S%d) failed its checks (term now %d, state %v)", j, rs[j].CurrentTerm(), rs[j].State())
	}
	if rs[j].CurrentTerm() != termJ {
		t.Fatalf("j's term moved from %d to %d", termJ, rs[j].CurrentTerm())
	}
	if !r2.found || r2.value != "w" {
		t.Errorf("not linearizable: r1 at K (S%d) returned %q; r2 at the leader j (S%d, term %d), begun after r1 "+
			"returned, passed every check of readAt (barrier of term %d applied, VerifyLeader nil, term unchanged) "+
			"and returned %+v (j's FSM had not applied W)", k, r1.res.value, j, termJ, termJ, r2)
	} else {
		t.Logf("r2 at j (S%d) returned %q", j, r2.value)
	}
}
