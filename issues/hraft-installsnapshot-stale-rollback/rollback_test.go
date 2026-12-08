// Deterministic test for a server's FSM going back to an older state when it installs a snapshot it has already
// applied past. installSnapshot restores any snapshot it receives, even one whose last index is at or below the
// server's lastApplied, and sets lastApplied back to it. A leader sends its latest snapshot to a follower whose
// AppendEntries fail down to below the leader's first log index; when that follower has compacted its own log past
// the leader's snapshot (a just-deposed leader that took a snapshot and holds an uncommitted suffix of its old
// term), the leader's snapshot is older than the follower's FSM. A read in examples/hr3's readAt (way 2, as Consul's
// consistent reads) that passed its checks at that server while it led, and reads its FSM just after the restore,
// returns a state without a write that had completed before the read began: not linearizable.
//
// Only the exported API is used. The test plays the clients itself, with readAt's sequence of raft calls (copied
// below, with a pause point between the final term check and the FSM read). The schedule is pinned by channels, by
// the network's controls (examples/inproc) and by a user FSM (a one-key register as hr3's store, with the index of
// the last command applied and a real Snapshot/Persist/Restore) whose Apply blocks after a Restore until the test
// releases it (an FSM that is slow to apply), so the restored state stays visible while the read runs.
//
// Scenario (3 voters S1..S3, TrailingLogs 1; snapshots only when the test calls Snapshot):
//  1. K, the first server elected, leads term T'. A client writes A (Put "a", index a) at K; it completes, and every
//     server applies it. The other two servers take a snapshot at a (and compact their logs below it).
//  2. A client writes W (Put "w", index w > a) at K; it completes (Apply returned).
//  3. Read r1 at K (way 2), begun after W completed: K's Barrier of T' (index b) is applied, VerifyLeader returns
//     nil, the term is still T'. r1 pauses just before it reads K's FSM.
//  4. Isolate K. A client sends X1, X2 to K (appended at b+1, b+2 in T', never committed). K takes a snapshot at b,
//     its lastApplied, and compacts its log up to b (TrailingLogs 1: its log is b+1, b+2).
//  5. L, one of the other two, is elected in term T > T' (its snapshot is at a, its log ends at b+1, its no-op).
//  6. Heal. L's AppendEntries to K fail (K no longer holds the entries before b+1), L's nextIndex falls below its
//     first log index, and L sends K its latest snapshot, at a < b.
//  7. r1 goes on once K's FSM has restored the snapshot (or, if it never does, 500 ms after L sent it): it reads
//     K's FSM.
//
// W completed before r1 began and no write after W completed, so r1 must return "w" (or a pending X); the test fails
// if r1 returns "a", the state at a. With the fix (installSnapshot acknowledges, without installing, a snapshot whose
// last index is at or below lastApplied) K's FSM keeps its state and r1 returns "w".
//
// The snapshot store retains two snapshots (upstream FileSnapshotStore's semantics with retain 2, Consul's and Nomad's
// setting; see snaps below). With examples/snapstore's semantics (one retained snapshot; RETAIN=1 here) the rollback
// does not happen: K's own snapshot (at b) is newer than L's (at a), so the received one is dropped when its sink is
// closed, installSnapshot's restore fails to open it, and K's FSM is untouched. In general, with one retained
// snapshot, a follower can only be sent a snapshot older than its lastApplied when its own log is compacted past the
// leader's snapshot, i.e. when it holds a newer snapshot of its own (see issues/snapshot-rollback.md).
package snapshotrollbacktest

import (
	"errors"
	"io"
	"os"
	"strconv"
	"sync"
	"testing"
	"time"

	"github.com/hashicorp/raft"
	"hraftissue/inproc"
)

const n = 3

// --- the FSM: a one-key register (hr3's store) with the index of the last command applied (or of the restored
// snapshot's). After a Restore, Apply waits on release before it takes the mutex (the FSM goroutine is slow to apply
// what follows the snapshot; the restored state stays readable).

type result struct {
	found bool
	value string
}

type store struct {
	mu      sync.Mutex
	index   uint64
	present bool
	value   string
	indexes []uint64 // the index after each Apply and Restore, in order

	bmu      sync.Mutex
	restored chan struct{} // closed after the first Restore
	nRestore int
	release  chan struct{} // closed by the test
}

func newStore() *store {
	return &store{restored: make(chan struct{}), release: make(chan struct{})}
}

func (s *store) Apply(l *raft.Log) interface{} {
	s.bmu.Lock()
	hold := s.nRestore > 0
	s.bmu.Unlock()
	if hold {
		<-s.release
	}
	cmd := string(l.Data)
	s.mu.Lock()
	defer s.mu.Unlock()
	s.index = l.Index
	s.indexes = append(s.indexes, l.Index)
	if cmd[0] == 'P' {
		s.present = true
		s.value = cmd[1:]
		return result{}
	}
	return result{found: s.present, value: s.value}
}

// read: the store's value now (a read of the FSM's state outside the log)
func (s *store) read() result {
	s.mu.Lock()
	defer s.mu.Unlock()
	return result{found: s.present, value: s.value}
}

func (s *store) appliedIndex() uint64 {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.index
}

type snapshot struct {
	index   uint64
	present bool
	value   string
}

// Persist: the index of the last command applied, "|", "0" or "1" and the value (hr3's format)
func (sn *snapshot) Persist(sink raft.SnapshotSink) error {
	st := "0"
	if sn.present {
		st = "1" + sn.value
	}
	if _, err := sink.Write([]byte(strconv.Itoa(int(sn.index)) + "|" + st)); err != nil {
		_ = sink.Cancel()
		return err
	}
	return sink.Close()
}

func (sn *snapshot) Release() {}

func (s *store) Snapshot() (raft.FSMSnapshot, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	return &snapshot{index: s.index, present: s.present, value: s.value}, nil
}

func (s *store) Restore(rc io.ReadCloser) error {
	b, err := inproc.ReadAll(rc)
	_ = rc.Close()
	if err != nil {
		return err
	}
	k := 0
	for k < len(b) && b[k] != '|' {
		k++
	}
	if k == 0 || k+1 >= len(b) {
		panic("restore: a malformed snapshot")
	}
	index, err := strconv.Atoi(string(b[:k]))
	if err != nil || index < 0 {
		panic("restore: a malformed snapshot")
	}
	st := string(b[k+1:])
	s.mu.Lock()
	s.index = uint64(index)
	s.indexes = append(s.indexes, s.index)
	s.present = st[0] == '1'
	s.value = st[1:]
	s.mu.Unlock()
	s.bmu.Lock()
	s.nRestore++
	if s.nRestore == 1 {
		close(s.restored)
	}
	s.bmu.Unlock()
	return nil
}

// --- the snapshot store: upstream FileSnapshotStore's semantics (file_snapshot.go, not in the fork) in memory, with
// a retain count: a snapshot becomes visible (List, Open) when its sink is closed; Close then reaps all but the
// `retain` newest snapshots, ordered by term, then index, then ID (FileSnapshotStore's reapSnapshots); List returns
// the retained snapshots, newest first; Open returns any retained snapshot. With retain 1 this is examples/snapstore
// (one retained snapshot, a newer closed one replacing the older); Consul and Nomad retain 2, the setting used here.
// The store also reports when raft opens a snapshot (sendLatestSnapshot does, to send it to a follower).

type snapEntry struct {
	meta raft.SnapshotMeta
	data []byte
	seq  uint64
}

type snaps struct {
	retain int
	mu     sync.Mutex
	kept   []*snapEntry // newest first
	nextID uint64
	opened chan struct{} // closed at the first Open
	nOpen  int
}

func newSnaps(retain int) *snaps { return &snaps{retain: retain, opened: make(chan struct{})} }

type sink struct {
	st     *snaps
	e      *snapEntry
	closed bool
}

func (s *snaps) Create(version raft.SnapshotVersion, index, term uint64, configuration raft.Configuration,
	configurationIndex uint64, trans raft.Transport) (raft.SnapshotSink, error) {
	s.mu.Lock()
	s.nextID++
	seq := s.nextID
	s.mu.Unlock()
	id := strconv.Itoa(int(term)) + "-" + strconv.Itoa(int(index)) + "-" + strconv.Itoa(int(seq))
	return &sink{st: s, e: &snapEntry{meta: raft.SnapshotMeta{Version: version, ID: id, Index: index, Term: term,
		Configuration: configuration, ConfigurationIndex: configurationIndex}, seq: seq}}, nil
}

func newer(x, y *snapEntry) bool {
	if x.meta.Term != y.meta.Term {
		return x.meta.Term > y.meta.Term
	}
	if x.meta.Index != y.meta.Index {
		return x.meta.Index > y.meta.Index
	}
	return x.seq > y.seq
}

func (s *snaps) List() ([]*raft.SnapshotMeta, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	out := []*raft.SnapshotMeta{}
	for _, e := range s.kept {
		m := e.meta
		out = append(out, &m)
	}
	return out, nil
}

func (s *snaps) Open(id string) (*raft.SnapshotMeta, io.ReadCloser, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.nOpen++
	if s.nOpen == 1 {
		close(s.opened)
	}
	for _, e := range s.kept {
		if e.meta.ID == id {
			m := e.meta
			return &m, inproc.NewReader(e.data), nil
		}
	}
	return nil, nil, errors.New("no such snapshot")
}

// Latest: the index of the newest retained snapshot (0 when there is none)
func (s *snaps) Latest() uint64 {
	s.mu.Lock()
	defer s.mu.Unlock()
	if len(s.kept) == 0 {
		return 0
	}
	return s.kept[0].meta.Index
}

func (k *sink) Write(p []byte) (int, error) {
	if k.closed {
		return 0, errors.New("sink closed")
	}
	k.e.data = append(k.e.data, p...)
	return len(p), nil
}

func (k *sink) Close() error {
	if k.closed {
		return nil
	}
	k.closed = true
	k.e.meta.Size = int64(len(k.e.data))
	s := k.st
	s.mu.Lock()
	defer s.mu.Unlock()
	i := 0
	for i < len(s.kept) && newer(s.kept[i], k.e) {
		i++
	}
	s.kept = append(s.kept[:i], append([]*snapEntry{k.e}, s.kept[i:]...)...)
	if len(s.kept) > s.retain {
		s.kept = s.kept[:s.retain]
	}
	return nil
}

func (k *sink) ID() string { return k.e.meta.ID }

func (k *sink) Cancel() error {
	k.closed = true
	return nil
}

// --- the reads: hr3's readAt, way 2, without the client links (the test is the client), with a pause point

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

func id(i int) raft.ServerID { return raft.ServerID(inproc.Addr(i)) }

func TestInstallSnapshotRollsBackFSM(t *testing.T) {
	retain := 2
	if v := os.Getenv("RETAIN"); v != "" { // RETAIN=1: examples/snapstore's semantics (see the report)
		retain, _ = strconv.Atoi(v)
	}
	nw := inproc.NewNet(n)
	var servers []raft.Server
	for i := 1; i <= n; i++ {
		servers = append(servers, raft.Server{Suffrage: raft.Voter, ID: id(i), Address: inproc.Addr(i)})
	}

	rs := make([]*raft.Raft, n+1)
	st := make([]*store, n+1)
	ss := make([]*snaps, n+1)
	rd := &readers{barrierIn: make([]uint64, n+1)}
	for i := 1; i <= n; i++ {
		conf := raft.DefaultConfig()
		conf.LocalID = id(i)
		conf.HeartbeatTimeout = 100 * time.Millisecond
		conf.ElectionTimeout = 100 * time.Millisecond
		conf.LeaderLeaseTimeout = 100 * time.Millisecond
		conf.CommitTimeout = 5 * time.Millisecond
		conf.SnapshotThreshold = 1 << 62
		conf.SnapshotInterval = time.Hour
		conf.TrailingLogs = 1
		logs := raft.NewInmemStore()
		stable := raft.NewInmemStore()
		ss[i] = newSnaps(retain)
		trans := nw.Transport(i)
		if err := raft.BootstrapCluster(conf, logs, stable, ss[i], trans, raft.Configuration{Servers: servers}); err != nil {
			t.Fatal(err)
		}
		st[i] = newStore()
		r, err := raft.NewRaft(conf, st[i], logs, stable, ss[i], trans)
		if err != nil {
			t.Fatal(err)
		}
		rs[i] = r
	}
	resumeR1 := make(chan struct{})
	var resumeOnce sync.Once
	resume := func() { resumeOnce.Do(func() { close(resumeR1) }) }
	isolated := -1
	t.Cleanup(func() {
		resume()
		for i := 1; i <= n; i++ {
			func() {
				defer func() { _ = recover() }()
				close(st[i].release)
			}()
		}
		if isolated > 0 {
			nw.Isolate(isolated, false)
		}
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

	// 1. K: the first leader; A completes and every server applies it; the other two take a snapshot at a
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
	fa := rs[k].Apply([]byte("Pa"), time.Second)
	if err, ok := waitFuture(fa); !ok || err != nil {
		t.Fatalf("A at K (S%d) did not complete: %v", k, err)
	}
	a := fa.Index()
	waitFor(t, "every server to apply A", 5*time.Second, func() bool {
		for i := 1; i <= n; i++ {
			if st[i].appliedIndex() < a {
				return false
			}
		}
		return true
	})
	for i := 1; i <= n; i++ {
		if i == k {
			continue
		}
		if err, ok := waitFuture(rs[i].Snapshot()); !ok || err != nil {
			t.Fatalf("snapshot at S%d: %v", i, err)
		}
		if got := ss[i].Latest(); got != a {
			t.Fatalf("S%d's snapshot is at %d, want a = %d", i, got, a)
		}
	}

	// 2. W completes at K
	fw := rs[k].Apply([]byte("Pw"), time.Second)
	if err, ok := waitFuture(fw); !ok || err != nil {
		t.Fatalf("W at K (S%d) did not complete: %v", k, err)
	}
	w := fw.Index()

	// 3. r1 at K, begun after W completed, passes readAt's checks and pauses before reading K's FSM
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
	b := rs[k].AppliedIndex() // K's barrier of termK (raft's applied index: a barrier does not reach FSM.Apply)
	if b <= w || st[k].appliedIndex() != w {
		t.Fatalf("K's applied index is %d (FSM at %d), want past W's index %d (the barrier)", b, st[k].appliedIndex(), w)
	}

	// 4. isolate K; X1, X2 are appended at K and never committed; K snapshots at b and compacts its log up to b
	nw.Isolate(k, true)
	isolated = k
	rs[k].Apply([]byte("Px1"), 0) // outcome unknown (pending throughout)
	rs[k].Apply([]byte("Px2"), 0)
	waitFor(t, "X1, X2 in K's log", 5*time.Second, func() bool { return rs[k].LastIndex() >= b+2 })
	if err, ok := waitFuture(rs[k].Snapshot()); !ok || err != nil {
		t.Fatalf("snapshot at K: %v", err)
	}
	if got := ss[k].Latest(); got != b {
		t.Fatalf("K's snapshot is at %d, want b = %d", got, b)
	}

	// 5. L is elected among the other two in a later term
	var l int
	waitFor(t, "a leader among the others", 10*time.Second, func() bool {
		for i := 1; i <= n; i++ {
			if i != k && rs[i].State() == raft.Leader && rs[i].CurrentTerm() > termK {
				l = i
				return true
			}
		}
		return false
	})
	termL := rs[l].CurrentTerm()

	// 6. heal: L sends K its snapshot at a
	nw.Isolate(k, false)
	isolated = -1
	select {
	case <-ss[l].opened:
	case <-time.After(10 * time.Second):
		t.Fatalf("timed out waiting for L (S%d) to send K (S%d) its snapshot", l, k)
	}
	rolledBack := false
	select {
	case <-st[k].restored:
		rolledBack = true
	case <-time.After(500 * time.Millisecond):
	}

	// 7. r1 reads K's FSM
	resume()
	var r1 readOut
	select {
	case r1 = <-r1Done:
	case <-time.After(5 * time.Second):
		t.Fatal("timed out waiting for r1 to return")
	}
	st[k].mu.Lock()
	hist := append([]uint64(nil), st[k].indexes...)
	st[k].mu.Unlock()
	t.Logf("K = S%d (term %d), L = S%d (term %d); a = %d, w = %d, b = %d; L's snapshot at %d; K's FSM restored: %v; "+
		"K's FSM index history %v", k, termK, l, termL, a, w, b, ss[l].Latest(), rolledBack, hist)
	if !r1.ok {
		t.Fatalf("r1 at K failed")
	}
	if !r1.res.found || r1.res.value == "a" {
		t.Errorf("not linearizable: W (Put \"w\", index %d) completed at K (S%d) before r1 began; r1 at K passed every "+
			"check of readAt (barrier of term %d applied at index %d, VerifyLeader nil, term unchanged) and returned "+
			"%+v: K's FSM went back to the snapshot at %d that L (S%d, term %d) sent it", w, k, termK, b, r1.res, a, l,
			termL)
	} else {
		t.Logf("r1 at K returned %q", r1.res.value)
	}
	for x := 1; x < len(hist); x++ {
		if hist[x] < hist[x-1] {
			t.Errorf("K's FSM applied index went back from %d to %d (after a Barrier of term %d at index %d "+
				"returned at K)", hist[x-1], hist[x], termK, b)
			break
		}
	}
}
