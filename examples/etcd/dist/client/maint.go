package client

import (
	"context"
	"strconv"
	"sync"

	"github.com/goose-lang/primitive"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	clientv3 "go.etcd.io/etcd/client/v3"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// The maint workload (Lean: Workload.maint): etcd's maintenance API, which writes no key, so it runs
// beside every workload but auth and authLease (which run alone). It relies on two properties:
//
//   - defragmentation never changes the data: the members are defragmented while the other
//     workloads run, and every other workload's check still passes (theirs are the checks of this
//     property: the data they read back across a defragmentation, and across a crash in one);
//   - the members agree on their key-value hashes, so etcd's corruption detection raises no false
//     alarm: two members' HashKV answers at the same revision, with the same compaction revision,
//     have the same hash; and no member ever lists a CORRUPT alarm (raised by the members' own
//     periodic and compaction hash checks, deployment.ServerCfg's corruption checks).
//
// Each loop chooses uniformly among Defragment of a member, HashKV of every member at one
// revision, and AlarmList and Status of the same member. Members and revisions are also chosen
// uniformly. Each client targets a single member. An RPC error leaves its outcome unknown.
// A failed AlarmList does not suppress Status. The final AlarmList at every member ends the workload.

// maintKinds is how many kinds of round there are (maintRound's cases).
const maintKinds = 3

// maintCount is what the workload's checks saw, for its Result's note (the test's evidence that
// they were not vacuous): defragmentations that returned, HashKV rounds in which two members
// answered at the same revision and compaction revision (and agreed), alarm lists read,
// and successful Status calls.
type maintCount struct {
	mu        sync.Mutex
	defrags   int
	compared  int
	alarmList int
	statuses  int
}

// pickInt is a uniformly random integer in [0, n) (0 if n <= 0), from goose's primitive.RandomUint64.
func pickInt(n int) int {
	if n <= 0 {
		return 0
	}
	return int(primitive.RandomUint64() % uint64(n))
}

// RunMaint is the maint workload: loops concurrent loops of rounds rounds each against the members'
// client endpoints eps, then the final alarm check at every member.
func RunMaint(eps []string, loops int, rounds int) Result {
	clis := make([]*clientv3.Client, len(eps))
	for i, ep := range eps {
		cli, err := newClient([]string{ep})
		if err != nil {
			return ended("maint: a member's client failed to connect")
		}
		clis[i] = cli
		defer cli.Close()
	}
	cnt := &maintCount{}
	var wg sync.WaitGroup
	for l := 0; l < loops; l++ {
		wg.Add(1)
		go func() {
			for r := 0; r < rounds; r++ {
				maintRound(clis, eps, cnt)
			}
			wg.Done()
		}()
	}
	wg.Wait()
	// No member lists a CORRUPT alarm, at the end.
	for i := range eps {
		alarmCheck(clis[i], cnt)
	}
	cnt.mu.Lock()
	note := "defrags " + strconv.Itoa(cnt.defrags) + ", hashes compared " + strconv.Itoa(cnt.compared) +
		", alarm lists " + strconv.Itoa(cnt.alarmList) + ", statuses " + strconv.Itoa(cnt.statuses)
	cnt.mu.Unlock()
	return Result{Checked: true, Note: note}
}

// maintRound is one round: one of the three cases, chosen uniformly.
func maintRound(clis []*clientv3.Client, eps []string, cnt *maintCount) {
	switch pickInt(maintKinds) {
	case 0:
		defragOne(clis, eps, cnt)
	case 1:
		hashCheck(clis, eps, cnt)
	default:
		i := pickInt(len(clis))
		alarmCheck(clis[i], cnt)
		// A member can legitimately report no leader during an election.
		// Count replies without treating the reported errors as failures.
		ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
		_, err := clis[i].Status(ctx, eps[i])
		cancel()
		if err == nil {
			cnt.mu.Lock()
			cnt.statuses++
			cnt.mu.Unlock()
		}
	}
}

// defragOne defragments a random member. Its outcome is not checked: defragmentation has no
// result to check; what it must not change, the data, the other workloads read.
func defragOne(clis []*clientv3.Client, eps []string, cnt *maintCount) {
	i := pickInt(len(eps))
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	_, err := clis[i].Defragment(ctx, eps[i])
	cancel()
	if err == nil {
		cnt.mu.Lock()
		cnt.defrags++
		cnt.mu.Unlock()
	}
}

// hashAnswer is one member's HashKV answer.
type hashAnswer struct {
	hashRev, compactRev int64
	hash                uint32
}

// hashCheck: members agree on their key-value hashes. A random member's current revision cur
// (HashKV at revision 0); a revision rev uniformly in [0, cur] (0: each member's current revision);
// HashKV at rev of every member. Any two answers at the same hash revision and the same compaction
// revision have the same hash. (A member that has not reached rev, or has compacted past it, or is
// down, answers with an error: no comparison.)
func hashCheck(clis []*clientv3.Client, eps []string, cnt *maintCount) {
	a := pickInt(len(eps))
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	first, err := clis[a].HashKV(ctx, eps[a], 0)
	cancel()
	if err != nil {
		return
	}
	cur := first.HashRevision
	rev := int64(0)
	if cur > 0 {
		rev = int64(primitive.RandomUint64() % uint64(cur+1))
	}
	var answers []hashAnswer
	for i := range eps {
		ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
		resp, err := clis[i].HashKV(ctx, eps[i], rev)
		cancel()
		if err != nil {
			continue
		}
		answers = append(answers, hashAnswer{resp.HashRevision, resp.CompactRevision, resp.Hash})
	}
	compared := 0
	for i := range answers {
		for j := 0; j < i; j++ {
			x, y := answers[i], answers[j]
			if x.hashRev == y.hashRev && x.compactRev == y.compactRev {
				if x.hash != y.hash {
					panic("dist maint: two members' HashKV at the same revision and compaction revision differ")
				}
				compared++
			}
		}
	}
	if compared > 0 {
		cnt.mu.Lock()
		cnt.compared++
		cnt.mu.Unlock()
	}
}

// alarmCheck: no CORRUPT alarm. cli's member's alarm list (AlarmList) holds no CORRUPT alarm.
func alarmCheck(cli *clientv3.Client, cnt *maintCount) {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	resp, err := cli.AlarmList(ctx)
	cancel()
	if err != nil {
		return
	}
	for _, am := range resp.Alarms {
		if am.Alarm == pb.AlarmType_CORRUPT {
			panic("dist maint: a member lists a CORRUPT alarm")
		}
	}
	cnt.mu.Lock()
	cnt.alarmList++
	cnt.mu.Unlock()
}
