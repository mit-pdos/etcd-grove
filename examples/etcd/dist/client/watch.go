package client

import (
	"context"
	"fmt"
	"time"

	"github.com/anishathalye/porcupine"
	"github.com/goose-lang/primitive"
	"go.etcd.io/etcd/api/v3/mvccpb"
	"go.etcd.io/etcd/cache/v3"
	clientv3 "go.etcd.io/etcd/client/v3"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/kvremote"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/lintest"
	"github.com/mit-pdos/etcd-grove/examples/lib/lintest/perclient"
	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
	"github.com/mit-pdos/etcd-grove/examples/lib/txnwork"
)

// readTimeout bounds how long a workload reads its watch after its writers are done, so that a
// client machine's program ends (a liveness bound, not a check: the watch's context is cancelled,
// its channel closes, and the read reports an end without a check).
const readTimeout = 2 * time.Minute

// RunWatch is the watch workload (partition.MainWatch minus its start and partitioner, copied:
// MainWatch is one function with its start; Lean: Workload.watch): the writers' Puts picked (nops
// each) under watchPrefix; a watch of the prefix from revision 1, opened before any write through
// a client of its own (the watcher), kept across faults (the client re-opens its stream at a
// reachable member and resumes it); the writers, each at its own machine (nodes[c]: remoteWriters,
// NodeMain) through its own client; then the watch read
// until it has reported every successful Put (collectPrev, etcdstart.Collect's copy: a closed channel or an error
// response is an end, never "complete") and checked against the writes (etcdstart.Check: exactly
// the writes, gap-free from revision 2, so the deployment's only workload writing keys), and each
// event's previous key-value against the events before it (checkPrev). The watch asks for previous
// key-values, filters deletes out and accepts fragments (WithPrevKV, WithFilterDelete, WithFragment:
// the writers delete nothing, so the filter drops no event). A second watch of the prefix through the
// same client filters puts out (WithFilterPut): with no delete, every event it reports is a panic
// (checkNoEvent, after the first is read).
func RunWatch(eps []string, nodes []string, nops int, ready func()) Result {
	tried := etcdstart.GenAll(len(nodes)*nops, []string{watchPrefix + "k0", watchPrefix + "k1", watchPrefix + "k2"})
	watcher, err := newClient(eps)
	if err != nil {
		return ended("watch: the watcher failed to connect")
	}
	wctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	wch := watcher.Watcher.Watch(wctx, watchPrefix, clientv3.WithPrefix(), clientv3.WithRev(1),
		clientv3.WithProgressNotify(), clientv3.WithCreatedNotify(),
		clientv3.WithPrevKV(), clientv3.WithFilterDelete(), clientv3.WithFragment())
	fch := watcher.Watcher.Watch(wctx, watchPrefix, clientv3.WithPrefix(), clientv3.WithRev(1),
		clientv3.WithFilterPut())
	ready()
	oks := remoteWriters(nodes, tried, nops)
	t := time.AfterFunc(readTimeout, cancel)
	evs, prevs, ok := collectPrev(wch, etcdstart.MaxRev(oks))
	t.Stop()
	cancel()
	checkNoEvent(fch)
	if !ok {
		return ended("watch: the watch ended before it reported every successful Put")
	}
	etcdstart.Check("dist watch", "put", evs, tried, oks)
	checkPrev(evs, prevs)
	return checked()
}

// collectPrev is etcdstart.Collect (copied) that also returns each event's previous key-value
// (nil if the response has none).
func collectPrev(wch clientv3.WatchChan, upTo int64) ([]etcdstart.Event, []*mvccpb.KeyValue, bool) {
	var evs []etcdstart.Event
	var prevs []*mvccpb.KeyValue
	var last int64 // the last event's revision
	if upTo == 0 {
		return evs, prevs, true
	}
	for wresp := range wch {
		if wresp.Err() != nil {
			return evs, prevs, false
		}
		for _, e := range wresp.Events {
			evs = append(evs, etcdstart.Event{Rev: e.Kv.ModRevision, Key: string(e.Kv.Key),
				Val: string(e.Kv.Value), Put: e.Type == mvccpb.Event_PUT})
			prevs = append(prevs, e.PrevKv)
			last = e.Kv.ModRevision
		}
		if len(evs) > 0 && last >= upTo {
			return evs, prevs, true
		}
	}
	return evs, prevs, false
}

// checkPrev panics unless every previous key-value the watch reported (prevs[i], of the event evs[i])
// is its key's whole key-value at the revision before the event: from the key's puts among the events
// before it (evs is every write from revision 2 on, etcdstart.Check), the last one's value and
// revision, the first one's revision as the create revision, their number as the version, and no
// lease (the workload attaches none); a key's first put has none. A missing one is allowed (etcd
// omits it when it cannot read it, e.g. at a compacted revision).
func checkPrev(evs []etcdstart.Event, prevs []*mvccpb.KeyValue) {
	for i, p := range prevs {
		if p == nil {
			continue
		}
		var last, create, ver int64
		val := ""
		for j := 0; j < i; j++ {
			if evs[j].Key == evs[i].Key {
				if ver == 0 {
					create = evs[j].Rev
				}
				ver++
				last, val = evs[j].Rev, evs[j].Val
			}
		}
		if ver == 0 || string(p.Key) != evs[i].Key || string(p.Value) != val || p.ModRevision != last ||
			p.CreateRevision != create || p.Version != ver || p.Lease != 0 {
			panic("dist watch: a watched put's previous key-value is not its key's at the revision before")
		}
	}
}

// checkNoEvent reads the watch channel wch until it closes (its context is cancelled) and panics if
// a response has an event: a watch with WithFilterPut of a prefix that gets no delete.
func checkNoEvent(wch clientv3.WatchChan) {
	for wresp := range wch {
		if len(wresp.Events) != 0 {
			panic("dist watch: a watch filtering puts out reported an event")
		}
	}
}

// RunCache is the cache workload (cache.Main minus its start, copied with its unexported helpers
// cacheCollect, awaitProgress, checkProgress, lastVal, hasKey, checkGet, and a linearizability
// check of the cache's reads; Lean: Workload.cache): etcd's watch cache of cachePrefix over a client
// of its own, a cache watch of the prefix from revision 2 opened before any write; then, all at
// once, len(nodes) writers of nops Puts each, at their own machines through their own clients
// (kvremote.Node), each Put a call of its own stamped here, and len(nodes) readers here of nops
// default (linearizable) cache Gets each (cacheHistory); the history of the Puts and the Gets
// checked by porcupine against txnlin's model (txnwork.Model: from an empty store at revision 1, a
// failed or unanswered Put may take effect at any later time or never, a failed Get constrains
// nothing; porcupine without a timeout, as the kv workload's); then the watch read until it has
// reported every successful Put and checked as the watch workload's; a progress notification
// requested and awaited, whose revision must be at most the last event's; and the cache's Get of
// the prefix at the highest successful Put's revision, which must answer each key's last watched
// value at or below it. The deployment's only workload writing keys.
func RunCache(eps []string, nodes []string, nops int, ready func()) Result {
	ccli, err := newClient(eps)
	if err != nil {
		return ended("cache: the cache's client failed to connect")
	}
	c, err := cache.New(ccli, cachePrefix)
	if err != nil {
		return ended("cache: cache.New failed")
	}
	defer c.Close()
	wctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	wch := c.Watch(wctx, cachePrefix, clientv3.WithPrefix(), clientv3.WithRev(2))
	ready()
	ops := cacheHistory(c, nodes, nops)
	if !checkCacheLin(ops) {
		return ended("cache: porcupine timed out (Unknown)")
	}
	tried, oks := cachePuts(ops, len(nodes))
	t := time.AfterFunc(readTimeout, cancel)
	defer t.Stop()
	r := etcdstart.MaxRev(oks)
	evs, ok := cacheCollect(wch, r)
	if !ok {
		return ended("cache: the watch ended before it reported every successful Put")
	}
	c.RequestProgress(wctx)
	p, evs, ok := awaitProgress(wch, evs)
	cancel()
	if !ok {
		return ended("cache: the watch ended before a progress notification")
	}
	checkProgress(evs, p)
	etcdstart.Check("dist cache", "Put", evs, tried, oks)
	if r != 0 {
		gctx, gcancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
		gresp, err := c.Get(gctx, cachePrefix, clientv3.WithPrefix(), clientv3.WithRev(r))
		gcancel()
		if err != nil {
			return ended("cache: the cache's Get failed")
		}
		checkGet(evs, r, gresp.Kvs)
	}
	res := checked()
	res.Note = cacheNote(ops, len(nodes))
	return res
}

// cachePrefix is the cache workload's prefix: txnwork's key space (txnwork.KeyPrefix), so that its
// Puts and gets are inputs of txnwork's model over its keys (txnwork.Keys).
const cachePrefix = txnwork.KeyPrefix

// cacheKey is the key of txnwork's key space (txnwork.Keys) the random number n picks, uniformly.
func cacheKey(n uint64) string {
	keys := txnwork.Keys()
	return keys[n%uint64(len(keys))]
}

// cacheGen is the cache workload's operation of client id, of w writers (cacheHistory): a writer's
// (id < w) a Put of a key of txnwork's key space (txnwork.Keys) with a value of its value space
// (txnwork.Vals), each picked uniformly, a reader's a get of a key of the key space picked uniformly
// (cacheKey).
func cacheGen(w int) func(int) any {
	return func(id int) any {
		if id < w {
			// The value is txnwork's (Vals), not etcdstart.Gen's (the watch workload's "a" to "d"): the
			// history is checked against txnwork's model, whose inputs (GenIn) put only its values.
			keys := txnwork.Keys()
			vals := txnwork.Vals()
			n := primitive.RandomUint64()
			k := keys[n%uint64(len(keys))]
			n = n / uint64(len(keys))
			return txnwork.Input{Kind: txnwork.KPut, Key: k, Val: vals[n%uint64(len(vals))]}
		}
		return txnwork.Input{Kind: txnwork.KRange, Key: cacheKey(primitive.RandomUint64())}
	}
}

// cacheGet runs a default get of key through the cache c (no WithSerializable, no WithRev: it reads
// the server's revision linearizably, waits till the cache has reached it and answers from the cache
// at its latest revision), in a context with the request timeout: its output as txnwork's get's
// (txnwork's callGet over the cache: the reply's revision, and the key's value, mod revision and
// version if it is found), Err on an error.
func cacheGet(c *cache.Cache, key string) txnwork.Output {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	resp, err := c.Get(ctx, key)
	cancel()
	if err != nil {
		return txnwork.Output{Err: true}
	}
	out := txnwork.Output{Rev: resp.Header.Revision, Count: resp.Count, More: resp.More}
	for _, kv := range resp.Kvs {
		out.KVs = append(out.KVs, txnwork.KV{Key: string(kv.Key),
			R: txnwork.VR{Val: string(kv.Value), Mod: kv.ModRevision, Ver: kv.Version, Create: kv.CreateRevision}})
	}
	return out
}

// cacheHistory runs the cache workload's clients all at once and returns their history
// (perclient.History, with a counter clock: every call and return stamped on this machine):
// len(nodes) writers, writer c's nops Puts each a call to its client machine nodes[c] (remote.Do
// with kvremote's codec: one attempt, an unknown outcome, Output{Err: true}, if it gets no answer),
// and len(nodes) readers, each nops gets through the cache c (cacheGet).
func cacheHistory(c *cache.Cache, nodes []string, nops int) []porcupine.Operation {
	w := len(nodes)
	apply := func(id int, in any) any {
		if id < w {
			return remote.Do(nodes[id], in, kvremote.Codec(), kvremote.Attempt)
		}
		return cacheGet(c, in.(txnwork.Input).Key)
	}
	return perclient.History(apply, cacheGen(w), lintest.CounterClock(), 2*w, nops)
}

// checkCacheLin panics unless porcupine finds the history ops linearizable against txnlin's model
// (txnwork.Model), searched without a timeout (0) as the kv workload's (RunKV): it reports whether the
// verdict is Ok (the false branch is kept as RunKV's Unknown branch: a timeout of 0 never sets it).
func checkCacheLin(ops []porcupine.Operation) bool {
	r, _ := porcupine.CheckOperationsVerbose(txnwork.Model(), ops, 0)
	if r == porcupine.Illegal {
		panic("dist cache: porcupine found the history not linearizable")
	}
	return r == porcupine.Ok
}

// cachePuts is the Puts of the history ops of the cache workload with w writers (the operations of
// clients below w): every Put tried, and those that returned no error, with their replies'
// revisions (the watch workload's writers' logs).
func cachePuts(ops []porcupine.Operation, w int) ([]etcdstart.KV, []etcdstart.PutRec) {
	var tried []etcdstart.KV
	var oks []etcdstart.PutRec
	for _, op := range ops {
		if op.ClientId < w {
			in := op.Input.(txnwork.Input)
			out := op.Output.(txnwork.Output)
			tried = append(tried, etcdstart.KV{Key: in.Key, Val: in.Val})
			if !out.Err {
				oks = append(oks, etcdstart.PutRec{Rev: out.Rev, Key: in.Key, Val: in.Val})
			}
		}
	}
	return tried, oks
}

// cacheNote reports, of the history ops of the cache workload with w writers, how many Puts and
// gets returned no error, how many (get, Put) pairs of those overlapped in time (each called before
// the other returned), and how many of the gets found their key (read a Put's value): for the test
// (Result.Note), never a check.
func cacheNote(ops []porcupine.Operation, w int) string {
	puts, gets, overlaps, found := 0, 0, 0, 0
	for _, g := range ops {
		if g.ClientId < w || g.Output.(txnwork.Output).Err {
			continue
		}
		gets++
		if len(g.Output.(txnwork.Output).KVs) > 0 {
			found++
		}
		for _, p := range ops {
			if p.ClientId < w && !p.Output.(txnwork.Output).Err && p.Call < g.Return && g.Call < p.Return {
				overlaps++
			}
		}
	}
	for _, p := range ops {
		if p.ClientId < w && !p.Output.(txnwork.Output).Err {
			puts++
		}
	}
	return fmt.Sprintf("puts %d, gets %d, overlapping %d, found %d", puts, gets, overlaps, found)
}

// cacheCollect is cache's collect (copied): it reads the cache's watch channel wch until an event
// at revision upTo or above (at once if upTo is 0), returning the events read and true; false if
// the channel closed, or a response was a cancel or a compaction's, before.
func cacheCollect(wch clientv3.WatchChan, upTo int64) ([]etcdstart.Event, bool) {
	var evs []etcdstart.Event
	var last int64
	if upTo == 0 {
		return evs, true
	}
	for wresp := range wch {
		if wresp.Canceled || wresp.CompactRevision != 0 {
			return evs, false
		}
		for _, e := range wresp.Events {
			evs = append(evs, etcdstart.Event{Rev: e.Kv.ModRevision, Key: string(e.Kv.Key),
				Val: string(e.Kv.Value), Put: e.Type == mvccpb.Event_PUT})
			last = e.Kv.ModRevision
		}
		if len(evs) > 0 && last >= upTo {
			return evs, true
		}
	}
	return evs, false
}

// awaitProgress (cache's, copied) reads wch until a progress notification, appending the events of
// the responses before it to evs: the notification's revision, the events, and whether it came
// before the channel closed or a response was a cancel or a compaction's.
func awaitProgress(wch clientv3.WatchChan, evs []etcdstart.Event) (int64, []etcdstart.Event, bool) {
	for wresp := range wch {
		if wresp.Canceled || wresp.CompactRevision != 0 {
			return 0, evs, false
		}
		if wresp.IsProgressNotify() {
			return wresp.Header.Revision, evs, true
		}
		for _, e := range wresp.Events {
			evs = append(evs, etcdstart.Event{Rev: e.Kv.ModRevision, Key: string(e.Kv.Key),
				Val: string(e.Kv.Value), Put: e.Type == mvccpb.Event_PUT})
		}
	}
	return 0, evs, false
}

// checkProgress (cache's, copied) panics unless the progress notification's revision p is at most
// the last watched event's revision (1 if none): with a put under the prefix at every revision from
// 2 on, a notification above it would claim the watch complete past an event it did not send.
func checkProgress(evs []etcdstart.Event, p int64) {
	last := int64(1)
	if len(evs) > 0 {
		last = evs[len(evs)-1].Rev
	}
	if p > last {
		panic("dist cache: a progress notification above an event the watch did not send")
	}
}

// lastVal (cache's, copied) is the value of the last of the events evs of key at or below r.
func lastVal(evs []etcdstart.Event, key string, r int64) (string, bool) {
	v, ok := "", false
	for _, e := range evs {
		if e.Rev <= r && e.Key == key {
			v, ok = e.Val, true
		}
	}
	return v, ok
}

// hasKey (cache's, copied) reports whether one of kvs has the key key.
func hasKey(kvs []*mvccpb.KeyValue, key string) bool {
	for _, kv := range kvs {
		if string(kv.Key) == key {
			return true
		}
	}
	return false
}

// checkGet (cache's, copied) panics unless kvs, a Get of the prefix at revision r, are exactly the
// last values of the watch's events evs at or below r.
func checkGet(evs []etcdstart.Event, r int64, kvs []*mvccpb.KeyValue) {
	for _, kv := range kvs {
		v, ok := lastVal(evs, string(kv.Key), r)
		if !ok || v != string(kv.Value) {
			panic("dist cache: the cache's Get disagrees with the watch")
		}
	}
	for _, e := range evs {
		if e.Rev <= r && !hasKey(kvs, e.Key) {
			panic("dist cache: the cache's Get misses a watched key")
		}
	}
}
