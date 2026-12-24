package client

import (
	"context"
	"strconv"
	"sync"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/client/v3/concurrency"
	"go.etcd.io/etcd/client/v3/leasing"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// The leasing workload's steps in a round, its other client's Puts in a round, and the TTL of its leasing
// KVs' sessions in seconds: short, so that a cut can outlast it.
const (
	leasingSteps = 12
	leasingPuts  = 3
	leasingTTL   = 2
)

// leasingCount is what the workload saw, for its Result's note: replies checked, and those among them that
// can only have come from the owner's cache (their revision is below one the round had already seen).
type leasingCount struct {
	mu            sync.Mutex
	checked, hits int
}

// RunLeasing is the leasing workload (Lean: Workload.leasing): two clients, each with an etcd leasing KV
// (client/v3/leasing) over the same leasing prefix. loops concurrent loops make rounds rounds each, every
// round on a key of its own.
func RunLeasing(eps []string, loops int, rounds int) Result {
	cli, err := newClient(eps)
	if err != nil {
		return ended("leasing: the owner's client failed to connect")
	}
	defer cli.Close()
	cli2, err := newClient(eps)
	if err != nil {
		return ended("leasing: the other client failed to connect")
	}
	defer cli2.Close()
	owner, _, err := leasing.NewKV(cli, leasePrefix, concurrency.WithTTL(leasingTTL))
	if err != nil {
		return ended("leasing: the owner's leasing KV failed")
	}
	other, _, err := leasing.NewKV(cli2, leasePrefix, concurrency.WithTTL(leasingTTL))
	if err != nil {
		return ended("leasing: the other leasing KV failed")
	}
	cnt := &leasingCount{}
	var wg sync.WaitGroup
	for l := 0; l < loops; l++ {
		wg.Add(1)
		go func() {
			for r := 0; r < rounds; r++ {
				leasingRound(cli, owner, other, leasedPrefix+strconv.Itoa(l)+"/"+strconv.Itoa(r), cnt)
			}
			wg.Done()
		}()
	}
	wg.Wait()
	cnt.mu.Lock()
	n, hits := cnt.checked, cnt.hits
	cnt.mu.Unlock()
	if n == 0 {
		return ended("leasing: no reply was checked")
	}
	return Result{Checked: true, Note: "replies " + strconv.Itoa(n) + ", from the cache " + strconv.Itoa(hits)}
}

// leasingRound is one round on key: the owner Gets it in every step (the first Get acquires it, later ones
// hit the cache), after a Put or a Delete of its own in some; from the middle step on, the other client Puts
// it too, which makes the owner give the key up. The owner writes by transactions: its Put may be applied
// again after it returned (issues/leasing-put-retried-after-error.md). An owner's write that fails ends the
// round: it may be applied later, behind the owner's cache (issues/leasing-late-write-stale-cache.md).
func leasingRound(cli *clientv3.Client, owner, other clientv3.KV, key string, cnt *leasingCount) {
	ctx, cancel := context.WithTimeout(context.Background(), 2*etcdstart.RequestTimeout)
	defer cancel()
	var wg sync.WaitGroup
	var seen int64 // the latest revision a check of this round read at
	for i := 0; i < leasingSteps; i++ {
		if i == leasingSteps/2 {
			wg.Add(1)
			go func() {
				for j := 0; j < leasingPuts; j++ {
					_, _ = other.Put(ctx, key, "other"+strconv.Itoa(j))
				}
				wg.Done()
			}()
		}
		if i%3 == 1 {
			op := clientv3.OpPut(key, "owner"+strconv.Itoa(i))
			if i%6 == 4 {
				op = clientv3.OpDelete(key)
			}
			if _, err := owner.Txn(ctx).Then(op).Commit(); err != nil {
				break
			}
		}
		if resp, err := owner.Get(ctx, key); err == nil {
			seen = leasingCheck(ctx, cli, key, resp, seen, cnt)
		}
	}
	wg.Wait()
}

// leasingCheck panics if the owner's reply resp for key is stale although the owner held the key. It reads,
// at one revision, the key and its lease record (leasePrefix+key), without the leasing KV. If the record
// exists and was created no later than the reply's revision, it has existed ever since: a record that is
// deleted and made again has a later create revision. While it exists only the owner may write the key, and
// the owner has no write in flight here, so the reply must be exactly the key's state now. Otherwise nothing
// is checked: the owner's session may have expired, and its cache be stale until it notices
// (issues/leasing-expired-session-stale-get.md). It returns the revision it read at (seen if it failed).
func leasingCheck(ctx context.Context, cli *clientv3.Client, key string, resp *clientv3.GetResponse, seen int64, cnt *leasingCount) int64 {
	now, err := cli.Txn(ctx).Then(clientv3.OpGet(leasePrefix+key), clientv3.OpGet(key)).Commit()
	if err != nil {
		return seen
	}
	rec := now.Responses[0].GetResponseRange().Kvs
	if len(rec) == 0 || rec[0].CreateRevision > resp.Header.Revision {
		return now.Header.Revision
	}
	kvs := now.Responses[1].GetResponseRange().Kvs
	if len(resp.Kvs) != len(kvs) || len(kvs) == 1 && mirrorOf(resp.Kvs[0]) != mirrorOf(kvs[0]) {
		panic("dist leasing: a leased key's Get differs from the store")
	}
	cnt.mu.Lock()
	cnt.checked++
	if resp.Header.Revision < seen {
		cnt.hits++
	}
	cnt.mu.Unlock()
	return now.Header.Revision
}
