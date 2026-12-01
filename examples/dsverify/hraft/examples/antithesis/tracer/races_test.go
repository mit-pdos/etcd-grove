package tracer

// Regression tests of the tracer's two report-order races S and S2 (notes/hraft-antithesis-h2-
// refinement.md, §12.0.S, §12.3.A, §12.5, §12.7). Each forces its interleaving with a recording
// sender and a stand-in for raft's main goroutine, and checks the order of the reports; the
// checker's verdicts on the streams of the two runs are pinned by check/races_test.go.

import (
	"errors"
	"io"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/hashicorp/raft"
)

// recorder is a Sender keeping the reports, as "e kind role" lines.
type recorder struct {
	mu  sync.Mutex
	evs []string
}

func (r *recorder) Send(rep *Report) {
	r.mu.Lock()
	defer r.mu.Unlock()
	ev := rep.Ev
	r.evs = append(r.evs, strings.Join(strings.Fields(ev.E+" "+ev.Kind+" "+ev.Src+" "+ev.Role), " "))
}

func (r *recorder) got() []string {
	r.mu.Lock()
	defer r.mu.Unlock()
	return append([]string(nil), r.evs...)
}

func (r *recorder) count() int {
	r.mu.Lock()
	defer r.mu.Unlock()
	return len(r.evs)
}

func wantEvs(t *testing.T, got []string, want ...string) {
	t.Helper()
	if strings.Join(got, "\n") != strings.Join(want, "\n") {
		t.Fatalf("reports:\n  %s\nwant:\n  %s", strings.Join(got, "\n  "), strings.Join(want, "\n  "))
	}
}

// A raft transport that never delivers or sends (the raft below only needs to exist: the tests
// read its state, a follower's, with timeouts that never fire).
type stubTrans struct{ ch chan raft.RPC }

var errStub = errors.New("stub")

func (s *stubTrans) Consumer() <-chan raft.RPC          { return s.ch }
func (s *stubTrans) LocalAddr() raft.ServerAddress      { return "addr3" }
func (s *stubTrans) SetHeartbeatHandler(func(raft.RPC)) {}
func (s *stubTrans) AppendEntriesPipeline(raft.ServerID, raft.ServerAddress) (raft.AppendPipeline, error) {
	return nil, errStub
}
func (s *stubTrans) AppendEntries(raft.ServerID, raft.ServerAddress, *raft.AppendEntriesRequest, *raft.AppendEntriesResponse) error {
	return errStub
}
func (s *stubTrans) RequestVote(raft.ServerID, raft.ServerAddress, *raft.RequestVoteRequest, *raft.RequestVoteResponse) error {
	return errStub
}
func (s *stubTrans) InstallSnapshot(raft.ServerID, raft.ServerAddress, *raft.InstallSnapshotRequest, *raft.InstallSnapshotResponse, io.Reader) error {
	return errStub
}
func (s *stubTrans) TimeoutNow(raft.ServerID, raft.ServerAddress, *raft.TimeoutNowRequest, *raft.TimeoutNowResponse) error {
	return errStub
}
func (s *stubTrans) EncodePeer(id raft.ServerID, addr raft.ServerAddress) []byte { return []byte(addr) }
func (s *stubTrans) DecodePeer(b []byte) raft.ServerAddress                      { return raft.ServerAddress(b) }

type nopFSM struct{}

func (nopFSM) Apply(*raft.Log) interface{}         { return nil }
func (nopFSM) Snapshot() (raft.FSMSnapshot, error) { return nil, errStub }
func (nopFSM) Restore(r io.ReadCloser) error       { return r.Close() }

// follower is a raft that stays a follower for the test's length.
func follower(t *testing.T) *raft.Raft {
	conf := raft.DefaultConfig()
	conf.LocalID = "3"
	conf.HeartbeatTimeout, conf.ElectionTimeout, conf.LeaderLeaseTimeout = time.Hour, time.Hour, time.Hour
	store, snaps := raft.NewInmemStore(), raft.NewInmemSnapshotStore()
	trans := &stubTrans{ch: make(chan raft.RPC)}
	servers := raft.Configuration{Servers: []raft.Server{{Suffrage: raft.Voter, ID: "1", Address: "1"},
		{Suffrage: raft.Voter, ID: "2", Address: "2"}, {Suffrage: raft.Voter, ID: "3", Address: "addr3"}}}
	if err := raft.BootstrapCluster(conf, store, store, snaps, trans, servers); err != nil {
		t.Fatal(err)
	}
	r, err := raft.NewRaft(conf, nopFSM{}, store, store, snaps, trans)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = r.Shutdown().Error() })
	return r
}

func tnRPC(from string, out chan raft.RPCResponse) raft.RPC {
	return raft.RPC{Command: &raft.TimeoutNowRequest{RPCHeader: raft.RPCHeader{ID: []byte(from)}}, RespChan: out}
}

// Race S (§12.0.S, B7 of §12.5). raft3, a candidate, has answered a TimeoutNow (the answer is in
// the tracer's channel, not yet reported: the deliverer is between polls), then its main goroutine
// stored Follower (a higher-term vote response) and has not reached its observer. Another
// goroutine (a vote request's beforeSend, or the state machine's Apply) now runs syncRole: it reads
// Follower, which differs from the last role reported (candidate). The TimeoutNow's receive and
// reply must be reported before the role: reported after it, the binding makes the follower a
// transfer candidate, and raft's next term adoption is rejected as an election (REJECTED 83 on
// check/testdata/races/syncrole-before-timeoutnow-reply.ndjson). Before the fix the role came first.
func TestRaceSyncRoleFlushesAnsweredReply(t *testing.T) {
	rec := &recorder{}
	tr := New(NewSink(3, "raft3", 1, rec))
	tr.Attach(follower(t))
	tr.roleMu.Lock()
	tr.lastRole = "candidate"
	tr.roleMu.Unlock()
	out := make(chan raft.RPCResponse, 1)
	f := &inFlight{rpc: tnRPC("1", out), in: make(chan raft.RPCResponse, 1), out: out}
	f.in <- raft.RPCResponse{Response: &raft.TimeoutNowResponse{}}
	tr.replyMu.Lock()
	tr.flight = f
	tr.replyMu.Unlock()

	done := make(chan struct{})
	go func() { tr.beforeSend(); close(done) }() // a vote request's goroutine
	<-done

	wantEvs(t, rec.got(), "rpc.recv timeoutnow raft1", "rpc.reply timeoutnow raft1", "role follower")
	select {
	case <-out:
	default:
		t.Fatal("the answer was not passed on")
	}
	if tr.flight != nil {
		t.Fatal("the request is still in flight")
	}
}

// S, the other half: a request raft has not answered yet stays in flight, and the role is
// reported (its answer will be reported in the new role: it was given after the change).
func TestRaceSyncRoleUnansweredStaysInFlight(t *testing.T) {
	rec := &recorder{}
	tr := New(NewSink(3, "raft3", 1, rec))
	tr.Attach(follower(t))
	tr.roleMu.Lock()
	tr.lastRole = "candidate"
	tr.roleMu.Unlock()
	out := make(chan raft.RPCResponse, 1)
	f := &inFlight{rpc: tnRPC("1", out), in: make(chan raft.RPCResponse, 1), out: out}
	tr.replyMu.Lock()
	tr.flight = f
	tr.replyMu.Unlock()
	tr.syncRole()
	wantEvs(t, rec.got(), "role follower")
	if tr.flight != f {
		t.Fatal("an unanswered request left the flight")
	}
}

// S, the lock order: syncRole (roleMu, then replyMu) concurrently with the observer's and the
// store wrappers' flush-then-role (replyMu, released, then roleMu) and with the deliverer's
// handoffs: no deadlock, and every reply is reported exactly once (run with -race).
func TestRaceSyncRoleConcurrent(t *testing.T) {
	rec := &recorder{}
	tr := New(NewSink(3, "raft3", 1, rec))
	tr.Attach(follower(t))
	tt := &tracedTransport{inner: nil, t: tr, consumer: make(chan raft.RPC)}
	const n = 200
	stop := make(chan struct{})
	var wg sync.WaitGroup
	for g := 0; g < 4; g++ {
		wg.Add(1)
		go func(g int) {
			defer wg.Done()
			for {
				select {
				case <-stop:
					return
				default:
				}
				if g%2 == 0 {
					tr.syncRole()
				} else {
					tr.observe(&raft.Observation{Data: raft.Follower})
				}
			}
		}(g)
	}
	go func() { // raft's main goroutine: answers each request
		for i := 0; i < n; i++ {
			rpc := <-tt.consumer
			rpc.RespChan <- raft.RPCResponse{Response: &raft.TimeoutNowResponse{}}
		}
	}()
	for i := 0; i < n; i++ {
		out := make(chan raft.RPCResponse, 1)
		tt.deliverOne(tnRPC("1", out))
		<-out
	}
	close(stop)
	wg.Wait()
	recv, reply := 0, 0
	evs := rec.got()
	for i, e := range evs {
		switch e {
		case "rpc.recv timeoutnow raft1":
			recv++
			if i+1 >= len(evs) || evs[i+1] != "rpc.reply timeoutnow raft1" {
				t.Fatalf("receive %d not followed by its reply", recv)
			}
		case "rpc.reply timeoutnow raft1":
			reply++
		}
	}
	if recv != n || reply != n {
		t.Fatalf("%d receives, %d replies, want %d each", recv, reply, n)
	}
}

// Race S2 (§12.3.A, B3 of §12.5). The deliverer hands raft3 a TimeoutNow; before raft's main loop
// takes it, its own heartbeat timer fires: it becomes a candidate (its observer reports the role),
// wins and leads. Only then does it take the TimeoutNow: timeoutNow's setState(Candidate) (observer:
// role candidate), the answer, and the election's term write, which flushes the reply first
// (beforeWrite). Nothing of the TimeoutNow may be reported before the take: a receive reported at
// the transport makes the binding read raft3's own candidacy as the TimeoutNow's, and the late
// TimeoutNow's election is rejected (REJECTED 55 on s2-timeoutnow-after-own-candidacy.ndjson).
// After the fix the receive and the reply are reported together, at the flush (fix (b2)). Before
// it, the receive was reported before the handoff: this test failed at the take.
func TestRaceTimeoutNowRecvWithReply(t *testing.T) {
	rec := &recorder{}
	tr := New(NewSink(3, "raft3", 1, rec)) // not attached: syncRole reports nothing, commit 0
	tt := &tracedTransport{inner: nil, t: tr, consumer: make(chan raft.RPC)}
	out := make(chan raft.RPCResponse, 1)
	delivered := make(chan struct{})
	go func() { tt.deliverOne(tnRPC("1", out)); close(delivered) }()

	// raft3's main goroutine, its own election first (the deliverer is blocked at the handoff).
	tr.observe(&raft.Observation{Data: raft.Candidate})
	tr.observe(&raft.Observation{Data: raft.Leader})
	rpc := <-tt.consumer // the take
	if got := rec.got(); len(got) != 2 {
		t.Fatalf("reported before raft took the TimeoutNow: %v", got)
	}
	tr.observe(&raft.Observation{Data: raft.Candidate}) // timeoutNow's setState(Candidate)
	rpc.RespChan <- raft.RPCResponse{Response: &raft.TimeoutNowResponse{}}
	tr.flushReply() // electSelf's setCurrentTerm: beforeWrite
	tr.sink.Emit(evStableSetU("CurrentTerm", 4))
	<-delivered
	<-out

	wantEvs(t, rec.got(), "role candidate", "role leader", "role candidate",
		"rpc.recv timeoutnow raft1", "rpc.reply timeoutnow raft1", "stable.set")
}

// S2, the error answer (B9): nothing of the TimeoutNow is reported (before the fix its receive
// was, and stayed pending in the binding's tn with no reply).
func TestRaceTimeoutNowErrorAnswerUnreported(t *testing.T) {
	rec := &recorder{}
	tr := New(NewSink(3, "raft3", 1, rec))
	tt := &tracedTransport{inner: nil, t: tr, consumer: make(chan raft.RPC)}
	out := make(chan raft.RPCResponse, 1)
	go func() {
		rpc := <-tt.consumer
		rpc.RespChan <- raft.RPCResponse{Error: errStub}
	}()
	tt.deliverOne(tnRPC("1", out))
	if r := <-out; r.Error == nil {
		t.Fatal("the error answer was not passed on")
	}
	wantEvs(t, rec.got())
}
