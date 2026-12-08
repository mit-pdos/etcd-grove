// Deterministic test for the stale VerifyLeader vote on the snapshot path: VerifyLeader must confirm, after it is
// called, that a quorum still follows the leader (a read of the FSM after it is then linearizable: readAt's way 2 in
// examples/hr3). d660d8b made verify futures be answered only by heartbeats sent after they were registered, but
// sendLatestSnapshot (replication.go) still calls s.notifyAll(true) when an InstallSnapshot succeeds: it votes for
// every future registered on that follower, whenever the snapshot was sent. A follower's answer to a snapshot sent
// before VerifyLeader was called therefore confirms the leader, although the follower may since have moved to a newer
// term and helped elect another leader.
//
// Only the exported API is used. The schedule is pinned by a user-supplied Transport for S1 (examples/inproc's
// transport, wrapped): it offers no pipeline (raft.ErrPipelineReplicationNotSupported, so every AppendEntries goes
// through it); it holds one AppendEntries of S1's replication goroutine for S2 at the sender and then fails it (S2
// lags, without the failures that would make the goroutine back off for long); it holds back the response to one
// successful InstallSnapshot to S2 (a slow network); and it holds S1's heartbeats to S2 and to S3 at the sender while
// the test asks, reporting when each is caught.
//
// Scenario (3 voters S1..S3; S1's timeouts are long, 10 s, so that it does not step down by itself while the test
// runs; S2's and S3's are 200 ms; TrailingLogs 1; snapshots in examples/snapstore):
//  1. S1 leads term T (by a leadership transfer to it) and commits "v1"; every FSM holds v1.
//  2. S1's next AppendEntries to S2 (from its replication goroutine) is held at the sender. S1 commits "w1".."w5"
//     with S3, then takes a snapshot (Snapshot): S1's log no longer holds the entries S2 needs.
//  3. The held AppendEntries fails (as a broken connection); S1's replication goroutine sends its snapshot to S2; S2
//     (term T) installs it and answers Success; the response is held back.
//  4. S1's next heartbeats to S2 and to S3 are held before they are sent (they carry no verify future: none exists
//     yet). S1 is cut off from S2 and S3 (both directions). S2 and S3 elect a leader of a term above T, which
//     commits "v2": the write completes. S2 and S3 are both in the newer term; S1 still leads term T.
//  5. VerifyLeader is called on S1 (V). The test waits until verifyLeader(V) has registered V with every follower,
//     as in verify-stale-vote: the trapped heartbeat to S3 is released (it fails: the link is cut), and S1's
//     heartbeat goroutine for S3 comes back within 1 s, which only its notify channel can cause (its timer is at
//     least HeartbeatTimeout/10 = 1 s); then a second VerifyLeader (V2), handled by the leader loop after
//     verifyLeader(V) returned, is confirmed the same way. S1's heartbeat goroutine for S2 stays held, so V stays in
//     S2's notify map.
//  6. S2's held InstallSnapshot response (to the snapshot sent in step 3, before V was called) is released.
//
// The fork as given (0387832): sendLatestSnapshot calls notifyAll(true), V has 2 of 3 votes and returns nil, and a
// read of S1's FSM returns w5, missing v2, which completed before the read began: a stale read. The test fails if V
// returns nil (it then reports the read). With the fix, V must return an error or not return within 2 s; the test
// then heals the network and reports what V and V2 return (an error is required if they return).
package snapshotstalevotetest

import (
	"errors"
	"io"
	"strconv"
	"sync"
	"testing"
	"time"

	"github.com/hashicorp/raft"
	"hraftissue/inproc"
	"hraftissue/snapstore"
)

const n = 3

// --- the FSM: a one-key register, with snapshots

type regFSM struct {
	mu  sync.Mutex
	val string
}

func (f *regFSM) Apply(l *raft.Log) interface{} {
	f.mu.Lock()
	defer f.mu.Unlock()
	f.val = string(l.Data)
	return nil
}

func (f *regFSM) read() string {
	f.mu.Lock()
	defer f.mu.Unlock()
	return f.val
}

func (f *regFSM) Snapshot() (raft.FSMSnapshot, error) {
	f.mu.Lock()
	defer f.mu.Unlock()
	return regSnap(f.val), nil
}

func (f *regFSM) Restore(rc io.ReadCloser) error {
	b, err := inproc.ReadAll(rc)
	rc.Close()
	if err != nil {
		return err
	}
	f.mu.Lock()
	f.val = string(b)
	f.mu.Unlock()
	return nil
}

type regSnap string

func (s regSnap) Persist(sink raft.SnapshotSink) error {
	if _, err := sink.Write([]byte(s)); err != nil {
		sink.Cancel()
		return err
	}
	return sink.Close()
}
func (regSnap) Release() {}

// --- S1's transport

var errHeld = errors.New("test: request held at the sender, then dropped")

type held struct {
	term    uint64 // the request's term
	resp    raft.InstallSnapshotResponse
	lastIdx uint64 // the snapshot's last index
}

type gateTrans struct {
	*inproc.Transport
	mu sync.Mutex

	holdRepl2    bool          // armed: hold the next non-heartbeat AppendEntries to S2 at the sender
	heldRepl2    chan struct{} // signalled when it is held
	releaseRepl2 chan struct{} // closed: it fails (never sent)

	holdSnap2    bool          // armed: hold back the response to the next successful InstallSnapshot to S2
	heldSnap2    chan held     // receives it
	releaseSnap2 chan struct{} // closed to let it through

	trapHB  [n + 1]bool // trapHB[j]: every heartbeat to Sj is held before it is sent
	trapped [n + 1]chan time.Time
	free    [n + 1]chan struct{} // one token lets one trapped heartbeat go on (to the network)

	stop chan struct{} // closed at cleanup: nothing is held any more
}

func isHeartbeat(a *raft.AppendEntriesRequest) bool {
	return len(a.Entries) == 0 && a.PrevLogEntry == 0 && a.PrevLogTerm == 0 && a.LeaderCommitIndex == 0
}

// no pipeline: every AppendEntries goes through AppendEntries below
func (g *gateTrans) AppendEntriesPipeline(id raft.ServerID, target raft.ServerAddress) (raft.AppendPipeline, error) {
	return nil, raft.ErrPipelineReplicationNotSupported
}

func (g *gateTrans) AppendEntries(id raft.ServerID, target raft.ServerAddress, args *raft.AppendEntriesRequest,
	resp *raft.AppendEntriesResponse) error {
	j, _ := strconv.Atoi(string(target))
	if isHeartbeat(args) {
		g.mu.Lock()
		trap := g.trapHB[j]
		g.mu.Unlock()
		if trap {
			select {
			case g.trapped[j] <- time.Now():
				select {
				case <-g.free[j]:
				case <-g.stop:
				}
			case <-g.stop:
			}
		}
	} else if j == 2 {
		g.mu.Lock()
		hold := g.holdRepl2
		g.holdRepl2 = false
		g.mu.Unlock()
		if hold {
			g.heldRepl2 <- struct{}{}
			select {
			case <-g.releaseRepl2:
			case <-g.stop:
			}
			return errHeld
		}
	}
	return g.Transport.AppendEntries(id, target, args, resp)
}

func (g *gateTrans) InstallSnapshot(id raft.ServerID, target raft.ServerAddress, args *raft.InstallSnapshotRequest,
	resp *raft.InstallSnapshotResponse, data io.Reader) error {
	err := g.Transport.InstallSnapshot(id, target, args, resp, data)
	if err == nil && target == inproc.Addr(2) && resp.Success {
		g.mu.Lock()
		hold := g.holdSnap2
		g.holdSnap2 = false
		g.mu.Unlock()
		if hold {
			g.heldSnap2 <- held{term: args.Term, resp: *resp, lastIdx: args.LastLogIndex}
			select {
			case <-g.releaseSnap2:
			case <-g.stop:
			}
		}
	}
	return err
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

func id(i int) raft.ServerID { return raft.ServerID(inproc.Addr(i)) }

// waiter: f's error, delivered on a channel by the one goroutine that waits for it (a Future's Error must not be
// called concurrently)
func waiter(f raft.Future) <-chan error {
	ch := make(chan error, 1)
	go func() { ch <- f.Error() }()
	return ch
}

// result: the error from ch, or ok=false if none comes within d
func result(ch <-chan error, d time.Duration) (err error, ok bool) {
	select {
	case err = <-ch:
		return err, true
	case <-time.After(d):
		return nil, false
	}
}

func TestVerifyLeaderStaleSnapshotVote(t *testing.T) {
	nw := inproc.NewNet(n)
	g := &gateTrans{Transport: nw.Transport(1), heldRepl2: make(chan struct{}, 1), releaseRepl2: make(chan struct{}),
		heldSnap2: make(chan held, 1), releaseSnap2: make(chan struct{}), stop: make(chan struct{})}
	for j := 2; j <= n; j++ {
		g.trapped[j] = make(chan time.Time)
		g.free[j] = make(chan struct{})
	}
	var servers []raft.Server
	for i := 1; i <= n; i++ {
		servers = append(servers, raft.Server{Suffrage: raft.Voter, ID: id(i), Address: inproc.Addr(i)})
	}
	rs := make([]*raft.Raft, n+1)
	fsms := make([]*regFSM, n+1)
	for i := 1; i <= n; i++ {
		conf := raft.DefaultConfig()
		conf.LocalID = id(i)
		if i == 1 {
			// long enough that S1 neither starts an election nor steps down (lease) by itself during the test
			conf.HeartbeatTimeout = 10 * time.Second
			conf.ElectionTimeout = 10 * time.Second
			conf.LeaderLeaseTimeout = 10 * time.Second
		} else {
			conf.HeartbeatTimeout = 200 * time.Millisecond
			conf.ElectionTimeout = 200 * time.Millisecond
			conf.LeaderLeaseTimeout = 200 * time.Millisecond
		}
		conf.CommitTimeout = 10 * time.Millisecond
		conf.SnapshotThreshold = 1 << 62 // snapshots only when the test asks
		conf.SnapshotInterval = time.Hour
		conf.TrailingLogs = 1
		var trans raft.Transport = nw.Transport(i)
		if i == 1 {
			trans = g
		}
		logs := raft.NewInmemStore()
		stable := raft.NewInmemStore()
		snaps := snapstore.New()
		if err := raft.BootstrapCluster(conf, logs, stable, snaps, trans, raft.Configuration{Servers: servers}); err != nil {
			t.Fatal(err)
		}
		fsms[i] = &regFSM{}
		r, err := raft.NewRaft(conf, fsms[i], logs, stable, snaps, trans)
		if err != nil {
			t.Fatal(err)
		}
		rs[i] = r
	}
	cut := false
	setCut := func(on bool) {
		if cut != on {
			cut = on
			for _, j := range []int{2, 3} {
				nw.Cut(1, j, on)
				nw.Cut(j, 1, on)
			}
		}
	}
	t.Cleanup(func() {
		close(g.stop)
		setCut(false)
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

	// 1. S1 leads term T (S2 or S3 is elected first; it hands leadership to S1) and commits v1
	var first int
	waitFor(t, "a leader among S2, S3", 10*time.Second, func() bool {
		for _, i := range []int{2, 3} {
			if rs[i].State() == raft.Leader {
				first = i
				return true
			}
		}
		return false
	})
	if err := rs[first].LeadershipTransferToServer(id(1), inproc.Addr(1)).Error(); err != nil {
		t.Fatalf("leadership transfer to S1: %v", err)
	}
	waitFor(t, "S1 to lead", 10*time.Second, func() bool { return rs[1].State() == raft.Leader })
	if err := rs[1].Apply([]byte("v1"), 5*time.Second).Error(); err != nil {
		t.Fatalf("apply v1 at S1: %v", err)
	}
	termT := rs[1].CurrentTerm()
	waitFor(t, "every FSM to hold v1", 10*time.Second, func() bool {
		for i := 1; i <= n; i++ {
			if fsms[i].read() != "v1" {
				return false
			}
		}
		return true
	})

	// 2. hold S1's next AppendEntries to S2 at the sender; commit w1..w5 with S3; snapshot S1
	g.mu.Lock()
	g.holdRepl2 = true
	g.mu.Unlock()
	select {
	case <-g.heldRepl2:
	case <-time.After(10 * time.Second):
		t.Fatal("timed out waiting for S1's replication to S2")
	}
	last := ""
	for k := 1; k <= 5; k++ {
		last = "w" + strconv.Itoa(k)
		if err := rs[1].Apply([]byte(last), 5*time.Second).Error(); err != nil {
			t.Fatalf("apply %s at S1: %v", last, err)
		}
	}
	if err := rs[1].Snapshot().Error(); err != nil {
		t.Fatalf("snapshot at S1: %v", err)
	}
	if rs[1].State() != raft.Leader || rs[1].CurrentTerm() != termT {
		t.Fatalf("S1 is %v in term %d; want leader of term %d (inconclusive)", rs[1].State(), rs[1].CurrentTerm(), termT)
	}

	// 3. the held AppendEntries fails; S1 sends its snapshot to S2; S2's success response is held back
	g.mu.Lock()
	g.holdSnap2 = true
	g.mu.Unlock()
	close(g.releaseRepl2)
	var h held
	select {
	case h = <-g.heldSnap2:
	case <-time.After(10 * time.Second):
		t.Fatal("timed out waiting for S1's InstallSnapshot to S2 (did the snapshot compact the entries S2 needs?)")
	}
	if h.term != termT || h.resp.Term != termT || !h.resp.Success {
		t.Fatalf("held InstallSnapshot: request term %d, response term %d success %v; want term %d, success",
			h.term, h.resp.Term, h.resp.Success, termT)
	}
	waitFor(t, "S2's FSM to restore the snapshot", 5*time.Second, func() bool { return fsms[2].read() == last })
	t.Logf("S2 installed S1's snapshot (last index %d, term %d) and answered success; response held", h.lastIdx, termT)

	// 4. trap S1's next heartbeats to S2 and S3 (sent before any VerifyLeader); cut S1 off; S2 and S3 elect a leader
	// of a newer term, which commits v2
	g.mu.Lock()
	g.trapHB[2] = true
	g.trapHB[3] = true
	g.mu.Unlock()
	for _, j := range []int{2, 3} {
		select {
		case <-g.trapped[j]:
		case <-time.After(10 * time.Second):
			t.Fatalf("timed out waiting for S1's heartbeat to S%d", j)
		}
	}
	setCut(true)
	var l2 int
	waitFor(t, "a leader among S2, S3 in a term above T", 10*time.Second, func() bool {
		for _, i := range []int{2, 3} {
			if rs[i].State() == raft.Leader && rs[i].CurrentTerm() > termT {
				l2 = i
				return true
			}
		}
		return false
	})
	if err := rs[l2].Apply([]byte("v2"), 5*time.Second).Error(); err != nil {
		t.Fatalf("apply v2 at S%d: %v", l2, err)
	}
	t2, t3 := rs[2].CurrentTerm(), rs[3].CurrentTerm()
	if t2 <= termT || t3 <= termT {
		t.Fatalf("S2 term %d, S3 term %d: want both above %d", t2, t3, termT)
	}
	if rs[1].State() != raft.Leader || rs[1].CurrentTerm() != termT {
		t.Fatalf("S1 is %v in term %d; want leader of term %d (inconclusive)", rs[1].State(), rs[1].CurrentTerm(), termT)
	}
	t.Logf("S1 leads term %d; S2 (term %d) and S3 (term %d) have moved on; S%d committed v2", termT, t2, t3, l2)

	// 5. VerifyLeader on S1, once v2 completed; wait until verifyLeader(V) has registered V with every follower
	readStart := time.Now()
	v := waiter(rs[1].VerifyLeader())
	// awaitNotify: release the trapped heartbeat to S3 until S3's heartbeat goroutine comes back faster than its timer
	// could bring it (the timer is at least HeartbeatTimeout/10 = 1 s and starts after the release): woken by its
	// notify channel, which only verifyLeader fills, after registering the future with that goroutine.
	awaitNotify := func(what string) {
		deadline := time.Now().Add(15 * time.Second)
		for {
			released := time.Now()
			g.free[3] <- struct{}{}
			select {
			case at := <-g.trapped[3]:
				if at.Sub(released) < time.Second {
					return
				}
				// the timer's: go round again
			case <-time.After(5 * time.Second):
				t.Fatalf("timed out waiting for S1's heartbeat goroutine for S3 to be woken by %s", what)
			}
			if time.Now().After(deadline) {
				t.Fatalf("S1's heartbeat goroutine for S3 was not woken by %s", what)
			}
		}
	}
	awaitNotify("VerifyLeader V")
	v2 := waiter(rs[1].VerifyLeader()) // handled after verifyLeader(V) returned (one leader loop, verifyCh in order)
	awaitNotify("VerifyLeader V2")

	// 6. let S2's response to the InstallSnapshot sent in step 3 through
	close(g.releaseSnap2)

	err, done := result(v, 2*time.Second)
	if done && err == nil {
		read := fsms[1].read()
		t.Errorf("VerifyLeader on S1 (leader of term %d) returned nil, though before it was called S2 (term %d) and "+
			"S3 (term %d) had moved to a newer term and elected S%d, which committed v2; the only vote besides S1's "+
			"own is S2's response (term %d) to an InstallSnapshot sent before VerifyLeader was called",
			termT, t2, t3, l2, h.resp.Term)
		if read != "v2" {
			t.Errorf("stale read: S1's FSM, read after VerifyLeader, holds %q; the write of v2 through S%d completed "+
				"before the read began (%v)", read, l2, readStart.Format(time.StampMicro))
		}
		return
	}
	if done {
		t.Logf("VerifyLeader returned %v within 2 s", err)
	} else {
		t.Logf("VerifyLeader did not return within 2 s")
	}

	// with the fix: heal the network and the trapped heartbeats, and report what V and V2 return
	setCut(false)
	g.mu.Lock()
	g.trapHB[2] = false
	g.trapHB[3] = false
	g.mu.Unlock()
	g.free[2] <- struct{}{}
	g.free[3] <- struct{}{}
	for _, f := range []struct {
		name string
		ch   <-chan error
	}{{"V", v}, {"V2", v2}} {
		err, ok := result(f.ch, 15*time.Second)
		switch {
		case !ok:
			t.Logf("%s: no answer 15 s after the network healed", f.name)
		case err == nil:
			t.Errorf("%s returned nil after the network healed (S1 term %d, now %d)", f.name, termT, rs[1].CurrentTerm())
		default:
			t.Logf("%s: %v after the network healed", f.name, err)
		}
	}
}
