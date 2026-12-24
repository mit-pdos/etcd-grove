package client

import (
	"context"
	"fmt"
	"math/rand/v2"
	"os"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"go.uber.org/zap"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/client/v3/concurrency"
	"go.etcd.io/etcd/client/v3/leasing"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/walarea"
)

// countKV counts the requests a leasing KV sends to etcd.
type countKV struct {
	clientv3.KV
	n atomic.Int64
}

func (c *countKV) Get(ctx context.Context, k string, o ...clientv3.OpOption) (*clientv3.GetResponse, error) {
	c.n.Add(1)
	return c.KV.Get(ctx, k, o...)
}
func (c *countKV) Do(ctx context.Context, op clientv3.Op) (clientv3.OpResponse, error) {
	c.n.Add(1)
	return c.KV.Do(ctx, op)
}
func (c *countKV) Txn(ctx context.Context) clientv3.Txn {
	c.n.Add(1)
	return c.KV.Txn(ctx)
}

// TestLeasingThreeMembers: the leasing workload against three in-process members checks replies the
// owner's cache gave; a Get of a held key sends etcd nothing, also after the owner's own write, and the
// other client's Put makes the owner drop it; and the check is live: it panics when a client that ignores
// the leasing protocol writes a held key, and on a reply altered in any field. A stale reply after the
// owner's session lease ended is not checked.
func TestLeasingThreeMembers(t *testing.T) {
	pfx := fmt.Sprintf("leasing%d", os.Getpid()%100000)
	base := uint64(24000 + 10*rand.IntN(700))
	ms := etcdstart.Members(pfx, 3, base, base+3)
	walarea.ResetMembers(t, ms)
	t.Cleanup(func() {
		for _, m := range ms {
			os.RemoveAll(walarea.Area(m.Name))
			os.RemoveAll(walarea.DataDir(m.Name))
		}
	})
	srvs, err := etcdstart.StartMembers(ms, pfx, etcdstart.NoSnapCount, etcdstart.NoSnapCatchUp, zap.NewNop())
	if err != nil {
		t.Fatal(err)
	}
	var eps []string
	for i, m := range ms {
		defer srvs[i].Stop()
		if err := etcdstart.Serve(srvs[i], m.Client); err != nil {
			t.Fatal(err)
		}
		eps = append(eps, m.Client)
	}
	if !AwaitCluster(eps) {
		t.Fatal("the cluster never served a read")
	}
	// The clients use the leader only: these in-process members serve raft alone on their peer addresses
	// (etcdstart), so a follower's forwarded lease keep-alive gets a 404, which it answers as "lease not
	// found", ending the session. The deployment's members (dist/server) serve etcd's whole peer handler.
	for i, s := range srvs {
		if s.Leader() == s.MemberID() {
			eps = []string{ms[i].Client}
		}
	}
	if len(eps) != 1 {
		t.Fatal("no leader")
	}
	r := RunLeasing(eps, 4, 20)
	t.Log(r)
	var n, hits int
	if _, err := fmt.Sscanf(r.Note, "replies %d, from the cache %d", &n, &hits); err != nil || !r.Checked || hits == 0 {
		t.Fatalf("no reply from the cache was checked: %v", r)
	}

	cli, err := newClient(eps)
	if err != nil {
		t.Fatal(err)
	}
	defer cli.Close()
	cli2, err := newClient(eps)
	if err != nil {
		t.Fatal(err)
	}
	defer cli2.Close()
	raw, err := newClient(eps)
	if err != nil {
		t.Fatal(err)
	}
	defer raw.Close()
	ck := &countKV{KV: cli.KV}
	cli.KV = ck
	owner, _, err := leasing.NewKV(cli, leasePrefix, concurrency.WithTTL(30))
	if err != nil {
		t.Fatal(err)
	}
	other, _, err := leasing.NewKV(cli2, leasePrefix, concurrency.WithTTL(30))
	if err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), time.Minute)
	defer cancel()
	cnt := &leasingCount{}
	key := leasedPrefix + "test"
	get := func() (*clientv3.GetResponse, int64) {
		t.Helper()
		n0 := ck.n.Load()
		resp, err := owner.Get(ctx, key)
		if err != nil {
			t.Fatal(err)
		}
		return resp, ck.n.Load() - n0
	}
	check := func(resp *clientv3.GetResponse) bool {
		c := cnt.checked
		leasingCheck(ctx, raw, key, resp, 0, cnt)
		return cnt.checked > c
	}
	if resp, n := get(); n != 1 || !check(resp) {
		t.Fatalf("the acquiring Get: %d requests", n)
	}
	for _, op := range []clientv3.Op{clientv3.OpPut(key, "a"), clientv3.OpPut(key, "b"), clientv3.OpDelete(key), clientv3.OpPut(key, "c")} {
		if _, err := owner.Txn(ctx).Then(op).Commit(); err != nil {
			t.Fatal(err)
		}
		if resp, n := get(); n != 0 || !check(resp) {
			t.Fatalf("a held key's Get after the owner's write: %d requests", n)
		}
	}
	held, _ := get()
	if _, err := other.Put(ctx, key, "d"); err != nil {
		t.Fatal(err)
	}
	if check(held) {
		t.Fatal("a reply was checked after the owner gave the key up")
	}
	if resp, n := get(); n == 0 || string(resp.Kvs[0].Value) != "d" {
		t.Fatalf("the other client's Put is not seen: %v, %d requests", resp, n)
	}
	time.Sleep(2500 * time.Millisecond) // the leasing KV's back-off before it acquires the key again
	get()
	held, n64 := get()
	if n64 != 0 || !check(held) {
		t.Fatalf("the key acquired again: %d requests", n64)
	}

	// the check is live
	for name, f := range map[string]func(*clientv3.GetResponse){
		"no key":            func(r *clientv3.GetResponse) { r.Kvs = nil },
		"another value":     func(r *clientv3.GetResponse) { r.Kvs[0].Value = []byte("x") },
		"an older revision": func(r *clientv3.GetResponse) { r.Kvs[0].ModRevision-- },
		"another version":   func(r *clientv3.GetResponse) { r.Kvs[0].Version++ },
	} {
		resp, _ := get()
		f(resp)
		if !panicsLeasing(func() { check(resp) }) {
			t.Errorf("no panic on %s", name)
		}
	}
	if _, err := raw.Put(ctx, key, "e"); err != nil { // not through a leasing KV
		t.Fatal(err)
	}
	if resp, _ := get(); !panicsLeasing(func() { check(resp) }) {
		t.Error("no panic when a client ignoring the protocol writes a held key")
	}

	// the owner's session lease ends on etcd (as when it expires) before the owner knows
	rec, err := raw.Get(ctx, leasePrefix+key)
	if err != nil || len(rec.Kvs) != 1 {
		t.Fatalf("the lease record: %v, %v", rec, err)
	}
	if _, err := raw.Revoke(ctx, clientv3.LeaseID(rec.Kvs[0].Lease)); err != nil {
		t.Fatal(err)
	}
	if _, err := other.Put(ctx, key, "f"); err != nil {
		t.Fatal(err)
	}
	resp, n64 := get()
	if n64 != 0 || string(resp.Kvs[0].Value) == "f" {
		t.Errorf("no stale reply after the owner's session ended: %v", resp)
	}
	if check(resp) {
		t.Error("a reply was checked after the owner's session ended")
	}
}

// panicsLeasing says whether f panics with the leasing checker's message.
func panicsLeasing(f func()) (b bool) {
	defer func() {
		if e := recover(); e != nil {
			m, ok := e.(string)
			b = ok && strings.HasPrefix(m, "dist leasing: ")
		}
	}()
	f()
	return false
}
