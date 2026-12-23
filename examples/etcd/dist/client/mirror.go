package client

import (
	"context"
	"strconv"
	"sync"

	"go.etcd.io/etcd/api/v3/mvccpb"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/client/v3/mirror"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// The mirror workload's rounds, the writes of a round's writer and its keys.
const (
	mirrorRounds = 10
	mirrorWrites = 12
	mirrorKeys   = 4
)

// mirrorKV is a mirrored key's state: every field of its key-value but the key.
type mirrorKV struct {
	val              string
	create, mod, ver int64
	lease            int64
}

func mirrorOf(kv *mvccpb.KeyValue) mirrorKV {
	return mirrorKV{val: string(kv.Value), create: kv.CreateRevision, mod: kv.ModRevision,
		ver: kv.Version, lease: kv.Lease}
}

// RunMirror is the mirror workload (Lean: Workload.mirror): rounds that copy mirrorPrefix with etcd's
// client/v3/mirror as `etcdctl make-mirror` does (SyncBase, then SyncUpdates applied to the base)
// while a writer puts and deletes keys of the prefix, and compare the copy with a Get of the prefix
// at the copy's exact revision (mirrorCheck). An even round's syncer starts at the current revision
// (rev 0: SyncBase picks it), an odd one's at the revision the round before it ended at (0 if that
// round failed), which is below the current one.
//
// A round whose copy fails (an error of a request, a watch cancelled or closed, a compaction past the
// syncer's revision, by the compact workload or the auto-compactor) is skipped: it says nothing.
// Other workloads' writes are allowed beside it: they are under other prefixes.
func RunMirror(eps []string) Result {
	cli, err := newClient(eps)
	if err != nil {
		return ended("mirror: the client failed to connect")
	}
	defer cli.Close()
	n := 0
	var rev int64
	for i := 0; i < mirrorRounds; i++ {
		var wg sync.WaitGroup
		wg.Add(1)
		go func() {
			mirrorWrite(cli, i)
			wg.Done()
		}()
		end := mirrorRound(cli, i, rev)
		wg.Wait()
		if end != 0 {
			n++
		}
		rev = 0
		if i%2 == 0 {
			rev = end
		}
	}
	if n == 0 {
		return ended("mirror: no round's copy was compared")
	}
	return Result{Checked: true, Note: "rounds compared: " + strconv.Itoa(n)}
}

// mirrorWrite is round i's writer: puts and deletes of the prefix's keys, their errors ignored.
func mirrorWrite(cli *clientv3.Client, i int) {
	for j := 0; j < mirrorWrites; j++ {
		k := mirrorPrefix + "k" + strconv.Itoa(j%mirrorKeys)
		ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
		if j%3 == 2 {
			_, _ = cli.Delete(ctx, k)
		} else {
			_, _ = cli.Put(ctx, k, "v"+strconv.Itoa(i)+"-"+strconv.Itoa(j))
		}
		cancel()
	}
}

// mirrorRound copies the prefix from revision rev (0: the current one) and compares the copy: the
// revision it was compared at, or 0 if it was not. Its own Put, made after SyncBase ended, is above the
// syncer's revision, so the updates reach it: they are applied until they have.
func mirrorRound(cli *clientv3.Client, i int, rev int64) int64 {
	ctx, cancel := context.WithTimeout(context.Background(), readTimeout)
	defer cancel()
	s := mirror.NewSyncer(cli, mirrorPrefix, rev)
	m := map[string]mirrorKV{}
	rch, ech := s.SyncBase(ctx)
	for resp := range rch {
		for _, kv := range resp.Kvs {
			m[string(kv.Key)] = mirrorOf(kv)
		}
	}
	// SyncBase closes both channels when it ends, an error sent before
	if err := <-ech; err != nil {
		return 0
	}
	wch := s.SyncUpdates(ctx)
	pctx, pcancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	presp, err := cli.Put(pctx, mirrorPrefix+"end", strconv.Itoa(i))
	pcancel()
	if err != nil {
		return 0
	}
	return mirrorUpdates(cli, m, wch, presp.Header.Revision)
}

// mirrorUpdates applies the updates of wch to the copy m until they have reached revision upTo, and
// compares it twice: before the first update, at the revision before it (the prefix has not changed
// between the syncer's revision and that one, so this checks SyncBase's copy alone), and at the last
// update's revision, which it returns (a response holds every update of its revisions); 0 if the watch
// ended before (an error response, e.g. a compaction's, or a closed channel) or the last comparison's
// Get failed.
func mirrorUpdates(cli *clientv3.Client, m map[string]mirrorKV, wch clientv3.WatchChan, upTo int64) int64 {
	var last int64 // the last update's revision
	for wresp := range wch {
		if wresp.Err() != nil {
			return 0
		}
		for _, e := range wresp.Events {
			if last == 0 {
				mirrorCheck(cli, m, e.Kv.ModRevision-1)
			}
			if e.Type == mvccpb.Event_DELETE {
				delete(m, string(e.Kv.Key))
			} else {
				m[string(e.Kv.Key)] = mirrorOf(e.Kv)
			}
			last = e.Kv.ModRevision
		}
		if last >= upTo {
			if mirrorCheck(cli, m, last) {
				return last
			}
			return 0
		}
	}
	return 0
}

// mirrorCheck panics unless the copy m is exactly the prefix's key-values at revision rev, as a Get at
// rev reads them: the same keys, each with the same value, create and mod revisions, version and lease.
// The store at a revision it has reached never changes, so this holds whatever runs concurrently. A Get
// that fails (rev compacted, a cut connection) checks nothing; it reports whether it compared.
func mirrorCheck(cli *clientv3.Client, m map[string]mirrorKV, rev int64) bool {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	resp, err := cli.Get(ctx, mirrorPrefix, clientv3.WithPrefix(), clientv3.WithRev(rev))
	cancel()
	if err != nil {
		return false
	}
	if len(resp.Kvs) != len(m) {
		panic("dist mirror: the copy and the store have different numbers of keys")
	}
	for _, kv := range resp.Kvs {
		c, ok := m[string(kv.Key)]
		if !ok || c != mirrorOf(kv) {
			panic("dist mirror: the copy differs from the store at its revision")
		}
	}
	return true
}
