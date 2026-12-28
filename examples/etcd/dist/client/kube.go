package client

import (
	"context"
	"strconv"
	"sync"

	"go.etcd.io/etcd/api/v3/mvccpb"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/client/v3/kubernetes"
	"go.uber.org/zap"
	"google.golang.org/grpc"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// The kube workload (Lean: Workload.kube): the five operations of etcd's client for Kubernetes
// (client/v3/kubernetes). In each round, kubeClients clients at once make one kubeStep each on a few
// shared counters, then kubeCheck lists the counters. A request that fails may still be applied later, or
// never. No other workload writes under kubePrefix.
const (
	kubeClients  = 4
	kubeRounds   = 40
	kubeCounters = 5
)

// A kubeTally says how far the counters' sum has moved: up by the increments, down by the counts that
// deletes removed; maybeUp and maybeDown are those of the requests that failed. refused is how many
// requests a concurrent change defeated.
type kubeTally struct {
	mu                   sync.Mutex
	up, maybeUp          int
	down, maybeDown      int
	refused              int
	lists, pages, counts int // what kubeCheck compared: lists, pages, counts
}

// RunKube is the kube workload. Client c prefers the member eps[c mod k].
func RunKube(eps []string) Result {
	clis := make([]*kubernetes.Client, kubeClients)
	for c := range clis {
		kc, err := kubernetes.New(clientv3.Config{
			Endpoints:            Rotate(eps, c),
			DialTimeout:          etcdstart.DialTimeout,
			DialKeepAliveTime:    etcdstart.KeepAliveTime,
			DialKeepAliveTimeout: etcdstart.KeepAliveTimeout,
			Logger:               zap.NewNop(),
			DialOptions:          []grpc.DialOption{grpc.WithNoProxy()},
		})
		if err != nil {
			return ended("kube: a client failed to connect")
		}
		clis[c] = kc
		defer kc.Close()
	}
	t := &kubeTally{}
	for i := 0; i < kubeRounds; i++ {
		var wg sync.WaitGroup
		for _, kc := range clis {
			wg.Add(1)
			go func() {
				kubeStep(kc, t)
				wg.Done()
			}()
		}
		wg.Wait()
		kubeCheck(clis[i%kubeClients], t)
	}
	if t.lists == 0 {
		return ended("kube: no List returned")
	}
	return Result{Checked: true, Note: "increments " + strconv.Itoa(t.up) + ", refused " + strconv.Itoa(t.refused) +
		", lists " + strconv.Itoa(t.lists) + ", pages " + strconv.Itoa(t.pages) + ", counts " + strconv.Itoa(t.counts)}
}

// kubeValue is the count a counter's key-value holds, 0 if the counter is absent (kv is nil).
func kubeValue(kv *mvccpb.KeyValue) int {
	if kv == nil {
		return 0
	}
	n, err := strconv.Atoi(string(kv.Value))
	if err != nil || n <= 0 {
		panic("dist kube: a counter holds a value never written")
	}
	return n
}

// kubeStep reads a random counter, then increments it or, one time in four, deletes it, provided it is
// still at the revision read (0: absent). It panics if
//   - the request is refused, but the counter then found is not newer than the one read; or
//   - it succeeds, but a Get at its revision does not find the counter as it left it, or a Get at the
//     revision before does not find it as it was read.
func kubeStep(kc *kubernetes.Client, t *kubeTally) {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	defer cancel()
	key := kubePrefix + strconv.Itoa(pickInt(kubeCounters))
	g, err := kc.Kubernetes.Get(ctx, key, kubernetes.GetOptions{})
	if err != nil {
		return
	}
	old, rev := kubeValue(g.KV), g.KV.GetModRevision() // 0, 0 if absent
	var succeeded bool
	var found *mvccpb.KeyValue
	var at int64
	want := old + 1
	if old > 0 && pickInt(4) == 0 {
		want = 0
		r, e := kc.Kubernetes.OptimisticDelete(ctx, key, rev, kubernetes.DeleteOptions{GetOnFailure: true})
		succeeded, found, at, err = r.Succeeded, r.KV, r.Revision, e
	} else {
		r, e := kc.Kubernetes.OptimisticPut(ctx, key, []byte(strconv.Itoa(want)), rev, kubernetes.PutOptions{GetOnFailure: true})
		succeeded, found, at, err = r.Succeeded, r.KV, r.Revision, e
	}
	t.record(old, want, succeeded, err)
	if err != nil {
		return
	}
	if !succeeded {
		kubeRefused(found, rev)
		return
	}
	kubeAt(ctx, kc, key, at-1, old, rev)
	kubeAt(ctx, kc, key, at, want, at)
}

// record adds to t a request to change a counter from old to want (0: a delete).
func (t *kubeTally) record(old int, want int, succeeded bool, err error) {
	t.mu.Lock()
	defer t.mu.Unlock()
	switch {
	case err != nil && want > 0:
		t.maybeUp++
	case err != nil:
		t.maybeDown += old
	case !succeeded:
		t.refused++
	case want > 0:
		t.up++
	default:
		t.down += old
	}
}

// kubeRefused: a request made at revision rev was refused, and kv is the counter it then found: absent if
// it was there at rev, or changed after rev.
func kubeRefused(kv *mvccpb.KeyValue, rev int64) {
	if kv == nil && rev == 0 || kv != nil && kv.ModRevision <= rev {
		panic("dist kube: a request was refused though the counter had not changed")
	}
}

// kubeAt: at revision rev the counter key holds want, last changed at revision mod, or is absent if want is
// 0. A Get that fails (rev may be compacted) checks nothing.
func kubeAt(ctx context.Context, kc *kubernetes.Client, key string, rev int64, want int, mod int64) {
	g, err := kc.Kubernetes.Get(ctx, key, kubernetes.GetOptions{Revision: rev})
	if err == nil && (kubeValue(g.KV) != want || want != 0 && g.KV.ModRevision != mod) {
		panic("dist kube: a counter at a revision is not what it was then")
	}
}

// kubeCheck lists the counters, with no kubeStep running, and panics unless
//   - their sum is what the requests made it, those that failed counted or not: no increment is lost, or
//     made twice;
//   - the list read again in pages at the same revision is the same, each page as long as it can be and
//     its Count the number of counters from it on; and
//   - Count returns the list's length, if the store did not change in between.
//
// A read that fails ends it.
func kubeCheck(kc *kubernetes.Client, t *kubeTally) {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	defer cancel()
	all, err := kc.Kubernetes.List(ctx, kubePrefix, kubernetes.ListOptions{})
	if err != nil {
		return
	}
	sum := 0
	for _, kv := range all.Kvs {
		sum += kubeValue(kv)
	}
	if sum < t.up-t.down-t.maybeDown || sum > t.up+t.maybeUp-t.down {
		panic("dist kube: an increment was lost or made twice")
	}
	t.lists++

	n, err := kc.Kubernetes.Count(ctx, kubePrefix, kubernetes.CountOptions{})
	if err != nil {
		return
	}
	g, err := kc.Kubernetes.Get(ctx, kubePrefix, kubernetes.GetOptions{})
	if err != nil {
		return
	}
	if g.Revision == all.Revision {
		if n != int64(len(all.Kvs)) {
			panic("dist kube: Count and List differ at one revision")
		}
		t.counts++
	}

	limit := 1 + pickInt(kubeCounters)
	next := ""
	for seen := 0; seen < len(all.Kvs); {
		p, err := kc.Kubernetes.List(ctx, kubePrefix, kubernetes.ListOptions{Revision: all.Revision, Limit: int64(limit), Continue: next})
		if err != nil {
			return
		}
		left := len(all.Kvs) - seen
		if p.Count != int64(left) || len(p.Kvs) != min(limit, left) {
			panic("dist kube: a page of a List has the wrong size")
		}
		for _, kv := range p.Kvs {
			if string(kv.Key) != string(all.Kvs[seen].Key) || mirrorOf(kv) != mirrorOf(all.Kvs[seen]) {
				panic("dist kube: a page of a List differs from the List at its revision")
			}
			seen++
			next = string(kv.Key) + "\x00"
		}
		t.pages++
	}
}
