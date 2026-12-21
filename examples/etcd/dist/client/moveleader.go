package client

import (
	"context"
	"strconv"
	"sync"
	"time"

	clientv3 "go.etcd.io/etcd/client/v3"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// The moveLeader workload (Lean: Workload.moveLeader): leadership moves during the run, as an operator's
// `etcdctl move-leader` moves it (etcdctl/ctlv3/command/move_leader_command.go: Status of each endpoint to
// find the leader, then MoveLeader through the leader's endpoint). It writes no key and checks nothing of
// its own: what must hold across a transfer, the other workloads' checks read (kv's linearizability, the
// watch's and the durable workload's checks, ...). Every outcome of a round is allowed: a member that does
// not answer Status, no member that reports itself the leader, no voting member to move to, and every
// error of MoveLeader (the member is no longer the leader, the transfer timed out because the target is
// behind or down, the target was removed, the request was lost) skip the round.
//
// Each of its loops makes rounds of one transfer each: Status of every member (one client per member,
// as maint's); the leader is the first member that answers with its own id as the leader; the target is
// uniformly one of the other members that answered, are not learners and have a nonzero id; MoveLeader
// to the target through the leader's client. A round is followed by a pause of an election timeout, so
// that the other workloads make progress between transfers (a leader drops proposals while it transfers).

// moveLeaderPause is the pause after a round (etcdstart's election timeout: 10 ticks of 100ms).
const moveLeaderPause = time.Second

// moveCount is what the workload saw, for its Result's note: rounds that found a leader and a target,
// and transfers MoveLeader reported done.
type moveCount struct {
	mu    sync.Mutex
	tried int
	moved int
}

// statusAnswer is one member's Status answer: its index in eps, its id, the leader it knows, and whether
// it is a learner.
type statusAnswer struct {
	i         int
	id, lead  uint64
	isLearner bool
}

// RunMoveLeader is the moveLeader workload: loops concurrent loops of rounds rounds each against the
// members' client endpoints eps.
func RunMoveLeader(eps []string, loops int, rounds int) Result {
	clis := make([]*clientv3.Client, len(eps))
	for i, ep := range eps {
		cli, err := newClient([]string{ep})
		if err != nil {
			return ended("moveLeader: a member's client failed to connect")
		}
		clis[i] = cli
		defer cli.Close()
	}
	cnt := &moveCount{}
	var wg sync.WaitGroup
	for l := 0; l < loops; l++ {
		wg.Add(1)
		go func() {
			for r := 0; r < rounds; r++ {
				moveRound(clis, eps, cnt)
				time.Sleep(moveLeaderPause)
			}
			wg.Done()
		}()
	}
	wg.Wait()
	cnt.mu.Lock()
	note := "transfers tried " + strconv.Itoa(cnt.tried) + ", done " + strconv.Itoa(cnt.moved)
	cnt.mu.Unlock()
	return Result{Checked: true, Note: note}
}

// moveRound is one round: find the leader and a target by Status, then MoveLeader.
func moveRound(clis []*clientv3.Client, eps []string, cnt *moveCount) {
	var answers []statusAnswer
	for i := range eps {
		ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
		resp, err := clis[i].Status(ctx, eps[i])
		cancel()
		if err != nil {
			continue
		}
		answers = append(answers, statusAnswer{i, resp.Header.GetMemberId(), resp.Leader, resp.IsLearner})
	}
	leader := -1
	for k, a := range answers {
		if a.lead != 0 && a.id == a.lead {
			leader = k
			break
		}
	}
	if leader < 0 {
		return
	}
	var targets []uint64
	for k, a := range answers {
		if k != leader && !a.isLearner && a.id != 0 && a.id != answers[leader].id {
			targets = append(targets, a.id)
		}
	}
	if len(targets) == 0 {
		return
	}
	target := targets[pickInt(len(targets))]
	cnt.mu.Lock()
	cnt.tried++
	cnt.mu.Unlock()
	i := answers[leader].i
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	_, err := clis[i].MoveLeader(ctx, target)
	cancel()
	if err == nil {
		cnt.mu.Lock()
		cnt.moved++
		cnt.mu.Unlock()
	}
}
