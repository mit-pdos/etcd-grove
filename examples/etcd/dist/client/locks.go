package client

import (
	"context"
	"sync"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/client/v3/concurrency"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/releasecheck"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// One pair per contest. Each session reports its fence (key creation revision)
// only after Lock or Campaign succeeds. Even after release, keep the first
// fence to check the handoff. A deleted or expired key cannot satisfy it.
type fencePair struct {
	mu    sync.Mutex
	first *clientv3.Cmp
}

func (p *fencePair) check(ctx context.Context, cli *clientv3.Client, key string, own clientv3.Cmp) bool {
	p.mu.Lock()
	first := p.first
	if first == nil {
		p.first = &own
	}
	p.mu.Unlock()
	if first == nil {
		return true
	}
	// Include a default (linearizable) range: a compare-only Txn can
	// read a stale member where the second session was still queued.
	r, err := cli.Txn(ctx).If(*first, own).Then(clientv3.OpGet(key)).Commit()
	if err != nil {
		return false
	}
	if r.Succeeded {
		panic("dist locks: two successful acquisitions still own the same mutex or election")
	}
	return true
}

func contend(ctx context.Context, s *concurrency.Session, locks, leaders *fencePair, value string) bool {
	m := concurrency.NewMutex(s, "locks/mutex")
	if m.Lock(ctx) != nil {
		return false
	}
	ok := locks.check(ctx, s.Client(), m.Key(), m.IsOwner())
	if m.Unlock(ctx) != nil || !ok {
		return false
	}
	e := concurrency.NewElection(s, "locks/election")
	if e.Campaign(ctx, value) != nil {
		return false
	}
	owner := clientv3.Compare(clientv3.CreateRevision(e.Key()), "=", e.Rev())
	ok = leaders.check(ctx, s.Client(), e.Key(), owner)
	return e.Resign(ctx) == nil && ok
}

// RunLocks races two distinct sessions of one client on each prefix once.
// Neither local overlap nor the timing of keep-alives establishes ownership.
func RunLocks(eps []string) Result {
	cli, err := newClient(eps)
	if err != nil {
		return ended("locks: connect")
	}
	defer cli.Close()
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	defer cancel()
	a, err := concurrency.NewSession(cli, concurrency.WithContext(ctx), concurrency.WithTTL(2))
	if err != nil {
		return ended("locks: first session")
	}
	defer a.Close()
	b, err := concurrency.NewSession(cli, concurrency.WithContext(ctx), concurrency.WithTTL(2))
	if err != nil {
		return ended("locks: second session")
	}
	defer b.Close()
	if a.Lease() == b.Lease() {
		return ended("locks: same lease")
	}
	locks, leaders := &fencePair{}, &fencePair{}
	done := make(chan bool)
	go func() { done <- contend(ctx, a, locks, leaders, "a") }()
	ok := contend(ctx, b, locks, leaders, "b")
	if !<-done || !ok {
		return ended("locks: contest incomplete")
	}
	if !releasecheck.Check(ctx, cli, int64(a.Lease())) {
		return ended("locks: API incomplete")
	}
	return checked()
}
