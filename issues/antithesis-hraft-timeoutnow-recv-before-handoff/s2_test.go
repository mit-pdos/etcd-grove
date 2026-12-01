package main

// S2: a TimeoutNow request reported as received before raft takes it.
//
// tracedTransport.deliver (wrap.go 436-439) reports `rpc.recv timeoutnow`
// before it hands the request to raft (447). RaftBinding.tla's Role step
// credits the node's next `role candidate` to a pending TimeoutNow (215, and
// `tn` 773-775). If the node's own election timer makes it a candidate before
// raft's main loop takes the request, the binding takes that candidacy for the
// transfer's; when raft later takes the request (here: as the leader the
// node has since become), `timeoutNow` makes it a candidate again, which the
// binding sees as an ordinary candidacy, and raft's election without pre-vote
// (the transfer's, raft.go 297) is rejected.
//
// TestTimeoutNowRecvBeforeHandoff runs that interleaving; TestTimeoutNowRecvControl
// is the same run with the request kept in the network instead (so it is
// received, and reported, only once the node leads). Both write the stream to
// $RACE_OUT (default: the test's temporary directory) for TLC.
//
// The cluster: raft1..raft3 by main()'s construction and defaults (pre-vote
// on). L is the first leader, T a follower, O the other one.
//  1. L leads, every log equal and applied; L.LeadershipTransferToServer(T).
//  2. S2: T's traced transport reports `rpc.recv timeoutnow` and hands the
//     request on; the test keeps it from raft's main loop.
//     Control: the request is kept in the network, on L's connection to T.
//  3. L is cut off from T and O (a partition), and O's requests to T fail
//     (so that T, not O, wins the next election; in the S2 run T's transport
//     is busy with the TimeoutNow and could not answer them anyway).
//  4. T's heartbeat timeout: T is a candidate, pre-votes with O (which has
//     lost L too), wins the election of the next term, leads, and O has its
//     noop.
//  5. The request is released: raft's main loop at T takes it (S2), or T
//     receives it from the network and its transport reports and hands it
//     (control). Raft, a leader, answers it as hashicorp/raft does: it becomes
//     a candidate and starts the transfer's election, without pre-vote.

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/hashicorp/raft"
)

// streamCheck runs the repository's stream check (tracekit/check/streamcheck.py:
// TLC with spec/RaftBinding.tla and RaftBinding.cfg, as the driver runs it) on
// a finished stream and returns its verdict line. It needs scripts/setup.sh
// to have run and java on PATH.
func streamCheck(t *testing.T, stream string) string {
	t.Helper()
	if err := os.WriteFile(stream+".eof", nil, 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("python3", "../tracekit/check/streamcheck.py", "../spec/manifest.json", stream)
	cmd.Env = append(os.Environ(), "TRACEKIT_STREAM_CONFIG=RaftBinding.cfg")
	out, err := cmd.Output()
	verdict := strings.TrimSpace(string(out))
	if verdict == "" || strings.HasPrefix(verdict, "ERROR") {
		t.Fatalf("stream check did not run (java on PATH? scripts/setup.sh?): %v %s", err, verdict)
	}
	return verdict
}

func raceOut(t *testing.T) string {
	if d := os.Getenv("RACE_OUT"); d != "" {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
		return d
	}
	return t.TempDir()
}

func runTransferRace(t *testing.T, inNetwork bool, name string) {
	out := raceOut(t)
	c := newCluster(t, t.TempDir())
	defer c.shutdown()
	defer func() {
		if t.Failed() {
			_ = c.rec.write(filepath.Join(out, name+".failed.ndjson"), c.rec.len())
		}
	}()

	L := c.settled(30 * time.Second)
	var T, O *node
	for _, id := range c.ids {
		if n := c.nodes[id]; n != L {
			if T == nil {
				T = n
			} else {
				O = n
			}
		}
	}
	t.Logf("leader %s, transferee %s, other %s", L.id, T.id, O.id)
	startTerm := L.r.CurrentTerm()

	// 1-2.
	var held <-chan struct{}
	if inNetwork {
		c.nw.mu.Lock()
		c.nw.holdTN[[2]string{L.id, T.id}] = true
		c.nw.mu.Unlock()
		held = c.nw.held
	} else {
		T.trans.hold.Store(true)
		held = T.trans.held
	}
	go func() {
		_ = L.r.LeadershipTransferToServer(raft.ServerID(T.id), raft.ServerAddress(c.nw.addrs[T.id])).Error()
	}()
	select {
	case <-held:
	case <-time.After(10 * time.Second):
		t.Fatal("no TimeoutNow")
	}
	// 3.
	c.nw.isolate(L.id)
	c.nw.cutDials(O.id, T.id)

	// 4.
	waitFor(t, T.id+" leading a later term, its log on "+O.id, 30*time.Second, func() bool {
		return T.r.State() == raft.Leader && T.r.CurrentTerm() > startTerm &&
			O.r.LastIndex() == T.r.LastIndex() && T.r.CommitIndex() == T.r.LastIndex()
	})
	leadTerm := T.r.CurrentTerm()
	t.Logf("%s leads term %d", T.id, leadTerm)

	// 5.
	if inNetwork {
		close(c.nw.release)
	} else {
		close(T.trans.release)
	}
	waitFor(t, T.id+"'s transfer election", 10*time.Second, func() bool { return T.r.CurrentTerm() > leadTerm })
	// Let the election finish, then cut the stream before shutdown.
	time.Sleep(3 * time.Second)
	n := c.rec.len()
	path := filepath.Join(out, name+".ndjson")
	if err := c.rec.write(path, n); err != nil {
		t.Fatal(err)
	}
	recv := c.rec.find(func(ev map[string]any) bool {
		return ev["e"] == "rpc.recv" && ev["kind"] == "timeoutnow" && ev["node"] == T.id
	})
	ownCand := c.rec.find(func(ev map[string]any) bool {
		return ev["e"] == "role" && ev["role"] == "candidate" && ev["node"] == T.id
	})
	t.Logf("wrote %s: %d events; %s's rpc.recv timeoutnow at %d, its first role candidate at %d; %s ended in term %d as %v",
		path, n, T.id, recv, ownCand, T.id, T.r.CurrentTerm(), T.r.State())
	if ownCand == 0 || recv == 0 {
		t.Fatalf("the run is not the one described: recv %d, candidate %d", recv, ownCand)
	}
	// Raft did nothing wrong in either run: the stream must be accepted.
	verdict := streamCheck(t, path)
	t.Logf("stream check: %.300s", verdict)
	if !strings.HasPrefix(verdict, "ACCEPTED") {
		t.Errorf("a correct run of raft is not accepted by the stream check: %.300s", verdict)
	}
}

func TestTimeoutNowRecvBeforeHandoff(t *testing.T) {
	runTransferRace(t, false, "s2-timeoutnow-recv-before-handoff")
}

func TestTimeoutNowRecvControl(t *testing.T) {
	runTransferRace(t, true, "s2-control-timeoutnow-in-network")
}
