// Deterministic test for the pipelined variant of the deposed-leader mixed AppendEntries bug: once a follower is
// caught up, the leader's replication goroutine for it switches to pipeline mode (pipelineReplicate), and
// pipelineSend builds each request with setupAppendEntries' separate reads of the log (the commit index, then
// setPreviousLog's GetLog(nextIndex-1), then setNewLogs' GetLog(i) for each entry) and queues it on the pipeline
// without checking that this server's term is unchanged; pipelineReplicate looks at stopCh only after pipelineSend
// returns. If the server steps down meanwhile and, as a follower of a later term, truncates and rewrites its log,
// the request carries the old term, the PrevLogTerm of the old log and entries of the new log. A follower still in
// the old term that matches the previous entry stores them; a later leader whose PrevLogEntry falls on such an entry
// then matches it, and the follower commits and applies its own stale entries below it.
//
// Only the exported API is used; the transport is examples/inproc, which offers AppendEntriesPipeline. The schedule
// is pinned by a user-supplied LogStore for S1 that blocks one GetLog call (a slow disk): the read of index 5 by
// pipelineSend in S1's replication goroutine for S2, right after that goroutine read index 4 as the previous entry.
// The goroutine is recognised by runtime.Stack: it is the one that opened S1's pipeline to S2 (S1's transport is
// inproc's, wrapped only to note which goroutine calls AppendEntriesPipeline for which target), and the stack of the
// read contains pipelineSend and setNewLogs.
//
// Scenario (5 voters S1..S5, pre-vote on, default MaxAppendEntries):
//  1. Only S1 can reach a majority (the links among S2..S5 are cut): S1 leads term 2, everybody stores 1=cfg, 2=noop.
//     Each follower is then caught up, so S1 replicates to it through a pipeline.
//  2. Partition {S1,S2} | {S3,S4,S5}. S1 appends A1 (3), A2 (4); S2 stores them (S1's pipeline to S2 has sent up to 4,
//     its next index is 5). S1 appends A3 (5): pipelineSend for S2 reads the previous entry 4 = A2@2 and blocks reading
//     entry 5. Then cut S1-S2 as well.
//  3. {S3,S4,S5} elect L3 (term 3), which appends 3=noop@3, 4=B1, 5=B2 and commits them. L3 transfers leadership to
//     another of them, L4 (term 4), whose nextIndex for every follower is 6 (it appends 6=noop@4).
//  4. Heal S1 with {S3,S4,S5}: L4 repairs S1's log (S1 deletes 3..5 and stores 3=noop@3, 4=B1, 5=B2).
//  5. Open S1->S2 (S2->S1 stays cut) and release the blocked read: it returns B2@3. The buggy pipelineSend queues
//     AppendEntries{Term 2, PrevLogEntry 4, PrevLogTerm 2, Entries [5=B2@3]} on the pipeline to S2; S2, still in term
//     2, holding A2@2 at 4, stores B2@3 at 5.
//  6. Heal everything and commit C through L4: L4 sends S2 PrevLogEntry 5, PrevLogTerm 3, which matches S2's
//     (wrong) entry 5, and S2 commits and applies A1 at 3 and A2 at 4, where every other server applied B1 at 4.
//
// The test fails if two servers applied different commands at one index (state-machine safety).
package pipelinemixedtest

import (
	"bytes"
	"fmt"
	"io"
	"runtime"
	"strconv"
	"sync"
	"testing"
	"time"

	"github.com/hashicorp/raft"
	"hraftissue/inproc"
)

const n = 5

// --- the FSM: records the command applied at every index

type recFSM struct {
	mu      sync.Mutex
	applied map[uint64]string
}

func (f *recFSM) Apply(l *raft.Log) interface{} {
	f.mu.Lock()
	defer f.mu.Unlock()
	f.applied[l.Index] = string(l.Data)
	return nil
}

func (f *recFSM) snapshot() map[uint64]string {
	f.mu.Lock()
	defer f.mu.Unlock()
	m := make(map[uint64]string, len(f.applied))
	for k, v := range f.applied {
		m[k] = v
	}
	return m
}

func (f *recFSM) Snapshot() (raft.FSMSnapshot, error) { return noSnap{}, nil }
func (f *recFSM) Restore(rc io.ReadCloser) error      { return rc.Close() }

type noSnap struct{}

func (noSnap) Persist(sink raft.SnapshotSink) error { return sink.Close() }
func (noSnap) Release()                             {}

// --- the log store: an InmemStore whose GetLog blocks once: the read of entry `index` by pipelineSend in the goroutine
// that opened the pipeline to `target`, right after that goroutine read `index-1` as the previous entry

type slowStore struct {
	*raft.InmemStore
	mu       sync.Mutex
	armed    bool
	index    uint64
	prevRead map[string]uint64 // goroutine -> the index its last setPreviousLog read
	piped    map[string]int    // goroutine -> the server it last opened a pipeline to (noted by pipeTransport)
	target   int
	blocked  chan struct{} // closed when the read blocks
	release  chan struct{} // closed by the test to let it go on
	resumed  chan struct{} // closed when the blocked read has returned
}

func newSlowStore(index uint64, target int) *slowStore {
	return &slowStore{InmemStore: raft.NewInmemStore(), armed: true, index: index, prevRead: make(map[string]uint64),
		piped: make(map[string]int), target: target,
		blocked: make(chan struct{}), release: make(chan struct{}), resumed: make(chan struct{})}
}

// goroutineID: "goroutine N " from the stack's first line, and the stack
func goroutineID() (string, []byte) {
	buf := make([]byte, 8192)
	st := buf[:runtime.Stack(buf, false)]
	return string(st[:bytes.IndexByte(st, '[')]), st
}

func (s *slowStore) GetLog(index uint64, log *raft.Log) error {
	gid, st := goroutineID()
	block := false
	s.mu.Lock()
	if bytes.Contains(st, []byte("setPreviousLog")) {
		s.prevRead[gid] = index
	} else if s.armed && index == s.index && bytes.Contains(st, []byte("setNewLogs")) &&
		bytes.Contains(st, []byte("pipelineSend")) && s.piped[gid] == s.target && s.prevRead[gid] == index-1 {
		s.armed = false
		block = true
	}
	s.mu.Unlock()
	if block {
		close(s.blocked)
		<-s.release
		err := s.InmemStore.GetLog(index, log)
		close(s.resumed)
		return err
	}
	return s.InmemStore.GetLog(index, log)
}

// --- S1's transport: inproc's, noting which goroutine opens a pipeline to which server (pipelineReplicate opens it
// on the follower's replication goroutine, the one that then runs pipelineSend)

type pipeTransport struct {
	*inproc.Transport
	store *slowStore
}

func (t *pipeTransport) AppendEntriesPipeline(id raft.ServerID, target raft.ServerAddress) (raft.AppendPipeline, error) {
	gid, _ := goroutineID()
	j := 0
	for k := 1; k <= n; k++ {
		if inproc.Addr(k) == target {
			j = k
		}
	}
	t.store.mu.Lock()
	t.store.piped[gid] = j
	t.store.mu.Unlock()
	return t.Transport.AppendEntriesPipeline(id, target)
}

// --- the network: the test's partitions over inproc's nesting cuts

type links struct {
	nw  *inproc.Net
	cut [n + 1][n + 1]bool
}

// set: cut the link from a to b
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

// --- helpers

func waitFor(t *testing.T, what string, d time.Duration, cond func() bool) {
	t.Helper()
	deadline := time.Now().Add(d)
	for !cond() {
		if time.Now().After(deadline) {
			t.Fatalf("timed out waiting for %s", what)
		}
		time.Sleep(5 * time.Millisecond)
	}
}

func lastIndex(s raft.LogStore) uint64 {
	i, _ := s.LastIndex()
	return i
}

func entry(s raft.LogStore, i uint64) (raft.Log, bool) {
	var l raft.Log
	err := s.GetLog(i, &l)
	return l, err == nil
}

func id(i int) raft.ServerID { return raft.ServerID(inproc.Addr(i)) }

// leaderAmong: a server of ids that is leader, with a term above minTerm (0 if none)
func leaderAmong(rs []*raft.Raft, ids []int, minTerm uint64) int {
	for _, i := range ids {
		if rs[i].State() == raft.Leader && rs[i].CurrentTerm() > minTerm {
			return i
		}
	}
	return 0
}

func TestPipelineMixedAppend(t *testing.T) {
	nw := inproc.NewNet(n)
	ln := &links{nw: nw}
	var servers []raft.Server
	for i := 1; i <= n; i++ {
		servers = append(servers, raft.Server{Suffrage: raft.Voter, ID: id(i), Address: inproc.Addr(i)})
	}

	// 1. only S1 can gather a majority of (pre-)votes
	for a := 2; a <= n; a++ {
		for b := 2; b <= n; b++ {
			if a != b {
				ln.set(a, b, true)
			}
		}
	}

	rs := make([]*raft.Raft, n+1)
	fsms := make([]*recFSM, n+1)
	stores := make([]raft.LogStore, n+1)
	s1 := newSlowStore(5, 2)
	for i := 1; i <= n; i++ {
		conf := raft.DefaultConfig()
		conf.LocalID = id(i)
		conf.HeartbeatTimeout = 200 * time.Millisecond
		conf.ElectionTimeout = 200 * time.Millisecond
		conf.LeaderLeaseTimeout = 200 * time.Millisecond
		conf.CommitTimeout = 10 * time.Millisecond
		conf.SnapshotThreshold = 1 << 62
		if i == 1 {
			stores[i] = s1
		} else {
			stores[i] = raft.NewInmemStore()
		}
		stable := raft.NewInmemStore()
		snaps := raft.NewInmemSnapshotStore()
		var trans raft.Transport = nw.Transport(i)
		if i == 1 {
			trans = &pipeTransport{Transport: nw.Transport(i), store: s1}
		}
		if err := raft.BootstrapCluster(conf, stores[i], stable, snaps, trans, raft.Configuration{Servers: servers}); err != nil {
			t.Fatal(err)
		}
		fsms[i] = &recFSM{applied: make(map[uint64]string)}
		r, err := raft.NewRaft(conf, fsms[i], stores[i], stable, snaps, trans)
		if err != nil {
			t.Fatal(err)
		}
		rs[i] = r
	}
	t.Cleanup(func() {
		s1.mu.Lock()
		s1.armed = false
		s1.mu.Unlock()
		select {
		case <-s1.release:
		default:
			close(s1.release)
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

	waitFor(t, "S1 to lead", 10*time.Second, func() bool { return rs[1].State() == raft.Leader })
	term1 := rs[1].CurrentTerm()
	waitFor(t, "every server to store S1's no-op", 10*time.Second, func() bool {
		for i := 1; i <= n; i++ {
			if lastIndex(stores[i]) < 2 {
				return false
			}
		}
		return true
	})
	if li := lastIndex(stores[1]); li != 2 {
		t.Fatalf("S1's last index is %d, want 2", li)
	}

	// 2. {S1,S2} | {S3,S4,S5}; S1 appends A1, A2 (S2 stores them) and A3 (pipelineSend for S2 blocks reading it)
	ln.partition([n + 1]int{0, 1, 1, 2, 2, 2})
	rs[1].Apply([]byte("A1"), time.Second)
	rs[1].Apply([]byte("A2"), time.Second)
	waitFor(t, "S2 to store A1, A2", 5*time.Second, func() bool { return lastIndex(stores[2]) >= 4 })
	if li := lastIndex(stores[2]); li != 4 {
		t.Fatalf("S2's last index is %d, want 4", li)
	}
	rs[1].Apply([]byte("A3"), time.Second)
	select {
	case <-s1.blocked:
	case <-time.After(5 * time.Second):
		t.Fatal("timed out waiting for pipelineSend in S1's replication goroutine for S2 to read entry 5")
	}
	if e, ok := entry(s1.InmemStore, 5); !ok || string(e.Data) != "A3" || e.Term != term1 {
		t.Fatalf("S1's entry 5 is %+v, want A3 of term %d", e, term1)
	}
	ln.partition([n + 1]int{0, 1, 2, 3, 3, 3})

	// 3. L3 leads {S3,S4,S5}, fills indexes 3..5 with its own entries, and hands leadership to L4
	var l3 int
	waitFor(t, "a leader among S3..S5", 10*time.Second, func() bool {
		l3 = leaderAmong(rs, []int{3, 4, 5}, term1)
		return l3 != 0
	})
	for k := 1; lastIndex(stores[l3]) < 5; k++ {
		if err := rs[l3].Apply([]byte("B"+strconv.Itoa(k)), 5*time.Second).Error(); err != nil {
			t.Fatalf("apply at L3 (S%d): %v", l3, err)
		}
	}
	if li := lastIndex(stores[l3]); li != 5 {
		t.Fatalf("L3's last index is %d, want 5", li)
	}
	b5, _ := entry(stores[l3], 5)
	term3 := rs[l3].CurrentTerm()
	l4target := 3
	for l4target == l3 {
		l4target++
	}
	if err := rs[l3].LeadershipTransferToServer(id(l4target), inproc.Addr(l4target)).Error(); err != nil {
		t.Fatalf("leadership transfer: %v", err)
	}
	var l4 int
	waitFor(t, "a new leader among S3..S5", 10*time.Second, func() bool {
		l4 = leaderAmong(rs, []int{3, 4, 5}, term3)
		return l4 != 0
	})

	// 4. heal S1 with {S3,S4,S5}: S1 now holds L3's entry at 5
	ln.partition([n + 1]int{0, 1, 2, 1, 1, 1})
	waitFor(t, "S1's log to be repaired", 10*time.Second, func() bool {
		e, ok := entry(s1.InmemStore, 5)
		return ok && e.Term == b5.Term && string(e.Data) == string(b5.Data)
	})

	// 5. open S1->S2 only, and let the blocked read go on
	ln.set(1, 2, false)
	close(s1.release)
	<-s1.resumed
	deadline := time.Now().Add(time.Second)
	for time.Now().Before(deadline) && lastIndex(stores[2]) < 5 {
		time.Sleep(5 * time.Millisecond)
	}
	if e, ok := entry(stores[2], 5); ok {
		t.Logf("S2 stored, at 5, %q of term %d from S1's term-%d pipeline (S1 is in term %d)",
			e.Data, e.Term, term1, rs[1].CurrentTerm())
	}

	// 6. heal everything, commit C through L4, wait until every server applied it
	ln.partition([n + 1]int{})
	f := rs[l4].Apply([]byte("C"), 5*time.Second)
	if err := f.Error(); err != nil {
		t.Fatalf("apply C at L4 (S%d): %v", l4, err)
	}
	ci := f.Index()
	waitFor(t, "every server to apply C", 10*time.Second, func() bool {
		for i := 1; i <= n; i++ {
			if _, ok := fsms[i].snapshot()[ci]; !ok {
				return false
			}
		}
		return true
	})

	// state-machine safety: no two servers applied different commands at one index
	applied := make([]map[uint64]string, n+1)
	for i := 1; i <= n; i++ {
		applied[i] = fsms[i].snapshot()
	}
	for i := 1; i <= n; i++ {
		for j := i + 1; j <= n; j++ {
			for idx := uint64(1); idx <= ci; idx++ {
				a, okA := applied[i][idx]
				b, okB := applied[j][idx]
				if okA && okB && a != b {
					t.Errorf("state-machine safety: S%d applied %q and S%d applied %q at index %d", i, a, j, b, idx)
				}
			}
		}
	}
	if t.Failed() {
		for i := 1; i <= n; i++ {
			t.Logf("S%d applied %v", i, fmt.Sprint(applied[i]))
		}
	}
}
