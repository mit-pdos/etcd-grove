// Deterministic test for the stale VerifyLeader vote: VerifyLeader must confirm, after it is called, that a quorum
// still follows the leader (a read of the FSM after it is then linearizable, as Consul's consistent reads assume).
// verifyLeader (raft.go) registers the future in every followerReplication's notify map and wakes the heartbeat
// goroutines; but heartbeat (replication.go) votes with s.notifyAll(resp.Success) on whatever response comes next,
// and updateLastAppended votes s.notifyAll(true) after any successful AppendEntries. A response to a request sent
// before the future was registered therefore counts, although the follower may since have moved to a newer term and
// helped elect another leader.
//
// Only the exported API is used. The schedule is pinned by a user-supplied Transport for S1 (examples/inproc's
// transport, wrapped): it holds back the response to one heartbeat to S2 (a slow network), and it holds S1's
// heartbeats to S3 at the sender, so the test sees when S1's heartbeat goroutine for S3 is woken.
//
// Scenario (3 voters S1..S3; S1's timeouts are long, 10 s, so that it does not step down by itself while the test
// runs; S2's and S3's are 200 ms):
//  1. S1 leads term T (by a leadership transfer to it) and commits "v1"; every FSM holds v1.
//  2. S1's heartbeat goroutine for S2 sends a heartbeat of term T; S2 answers Success (term T); the response is held
//     back. S1's next heartbeat to S3 is held at S1 before it is sent (trap #1).
//  3. S1 is cut off from S2 and S3 (both directions). S2 and S3 elect a leader of a term above T, which commits "v2":
//     the write completes. S2 and S3 are both in the newer term; S1 still leads term T (it learned nothing).
//  4. VerifyLeader is called on S1 (V). The test waits until verifyLeader(V) has registered V with every heartbeat
//     goroutine: trap #1 is released (it fails: the link is cut; backoff 10 ms), and the goroutine for S3 comes back
//     within 1 s, which only its notify channel can cause (its timer is at least HeartbeatTimeout/10 = 1 s), so V
//     reached S3's goroutine; then a second VerifyLeader (V2), handled by the leader loop after verifyLeader(V)
//     returned, is confirmed the same way.
//  5. The held response from S2 (sent in step 2, before V was called) is released.
//
// The fork as given: heartbeat calls notifyAll(true) with S2's stale response, V has 2 of 3 votes and returns nil, and
// a read of S1's FSM returns v1, missing v2, which completed before the read began: a stale read. The test fails if V
// returns nil (it then reports the read). With the fix, V must return an error or not return within 2 s; the test
// then heals the network and reports what V returns.
package verifystalevotetest

import (
	"io"
	"sync"
	"testing"
	"time"

	"github.com/hashicorp/raft"
	"hraftissue/inproc"
)

const n = 3

// --- the FSM: a one-key register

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

func (f *regFSM) Snapshot() (raft.FSMSnapshot, error) { return noSnap{}, nil }
func (f *regFSM) Restore(rc io.ReadCloser) error       { return rc.Close() }

type noSnap struct{}

func (noSnap) Persist(sink raft.SnapshotSink) error { return sink.Close() }
func (noSnap) Release()                             {}

// --- S1's transport: inproc's, with the response of one heartbeat to S2 held back and heartbeats to S3 held at
// the sender while trapping

type heldResp struct {
	req  raft.AppendEntriesRequest
	resp raft.AppendEntriesResponse
}

type gateTrans struct {
	*inproc.Transport
	mu       sync.Mutex
	hold2    bool          // armed: hold back the response to the next successful heartbeat to S2
	held2    chan heldResp // receives the held response
	release2 chan struct{} // closed to let it through
	trap3    bool          // every heartbeat to S3 is held before it is sent
	trapped3 chan time.Time
	free3    chan struct{} // one token lets one trapped heartbeat go on (to the network)
	stop     chan struct{} // closed at cleanup: nothing is held any more
}

func isHeartbeat(a *raft.AppendEntriesRequest) bool {
	return len(a.Entries) == 0 && a.PrevLogEntry == 0 && a.PrevLogTerm == 0 && a.LeaderCommitIndex == 0
}

func (g *gateTrans) AppendEntries(id raft.ServerID, target raft.ServerAddress, args *raft.AppendEntriesRequest,
	resp *raft.AppendEntriesResponse) error {
	if isHeartbeat(args) && target == inproc.Addr(3) {
		g.mu.Lock()
		trap := g.trap3
		g.mu.Unlock()
		if trap {
			select {
			case g.trapped3 <- time.Now():
				select {
				case <-g.free3:
				case <-g.stop:
				}
			case <-g.stop:
			}
		}
	}
	err := g.Transport.AppendEntries(id, target, args, resp)
	if err == nil && isHeartbeat(args) && target == inproc.Addr(2) && resp.Success {
		g.mu.Lock()
		hold := g.hold2
		g.hold2 = false
		g.mu.Unlock()
		if hold {
			g.held2 <- heldResp{req: *args, resp: *resp}
			select {
			case <-g.release2:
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

func TestVerifyLeaderStaleVote(t *testing.T) {
	nw := inproc.NewNet(n)
	g := &gateTrans{Transport: nw.Transport(1), held2: make(chan heldResp, 1), release2: make(chan struct{}),
		trapped3: make(chan time.Time), free3: make(chan struct{}), stop: make(chan struct{})}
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
		conf.SnapshotThreshold = 1 << 62
		var trans raft.Transport = nw.Transport(i)
		if i == 1 {
			trans = g
		}
		logs := raft.NewInmemStore()
		stable := raft.NewInmemStore()
		snaps := raft.NewInmemSnapshotStore()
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

	// 2. hold back S2's success response to S1's next heartbeat; trap S1's heartbeats to S3
	g.mu.Lock()
	g.hold2 = true
	g.trap3 = true
	g.mu.Unlock()
	var h heldResp
	select {
	case h = <-g.held2:
	case <-time.After(10 * time.Second):
		t.Fatal("timed out waiting for S1's heartbeat to S2")
	}
	if h.req.Term != termT || h.resp.Term != termT || !h.resp.Success {
		t.Fatalf("held heartbeat: request term %d, response term %d success %v; want term %d, success",
			h.req.Term, h.resp.Term, h.resp.Success, termT)
	}
	select {
	case <-g.trapped3: // trap #1: S1's heartbeat goroutine for S3 is held before sending
	case <-time.After(10 * time.Second):
		t.Fatal("timed out waiting for S1's heartbeat to S3")
	}

	// 3. cut S1 off; S2 and S3 elect a leader of a newer term, which commits v2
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

	// 4. VerifyLeader on S1, once v2 completed; wait until verifyLeader(V) has registered V everywhere
	readStart := time.Now()
	v := waiter(rs[1].VerifyLeader())
	// awaitNotify: release the trapped heartbeat to S3 until S3's heartbeat goroutine comes back faster than its timer
	// could bring it (the timer is at least HeartbeatTimeout/10 = 1 s and starts after the release): woken by its
	// notify channel, which only verifyLeader fills, after registering the future with that goroutine.
	awaitNotify := func(what string) {
		deadline := time.Now().Add(15 * time.Second)
		for {
			released := time.Now()
			g.free3 <- struct{}{}
			select {
			case at := <-g.trapped3:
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

	// 5. let S2's response to the heartbeat sent in step 2 through
	close(g.release2)

	err, done := result(v, 2*time.Second)
	if done && err == nil {
		read := fsms[1].read()
		t.Errorf("VerifyLeader on S1 (leader of term %d) returned nil, though before it was called S2 (term %d) and "+
			"S3 (term %d) had moved to a newer term and elected S%d; the only vote besides S1's own is S2's response "+
			"(term %d) to a heartbeat sent before VerifyLeader was called", termT, t2, t3, l2, h.resp.Term)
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

	// with the fix: heal the network and the trapped heartbeat to S3, and report what V and V2 return
	setCut(false)
	g.mu.Lock()
	g.trap3 = false
	g.mu.Unlock()
	g.free3 <- struct{}{}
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
