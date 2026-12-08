// Package leasetiming is etcd_safe's lease-timing workload (etcd-grove#90; Lean: not yet a
// Workload constructor): a lease-based cache, the pattern of clientv3's leasing package, checked
// for linearizability. The one property:
//
//	A client that holds a lease of TTL t, and read its monotonic clock at t0 before it sent the
//	Grant (or the KeepAlive that answered t), may serve reads of the keys the lease guards from its
//	own memory, without asking the server, until t0 + t·(1 − margin) on its own clock: every value
//	it serves is the value of the key at that moment, linearizable with everyone's writes.
//
// The deployment is an orchestrator, cache machines and writer machines (kvremote's topology,
// examples/lib/remote). Each cache and writer machine has a clientv3 client of its own. The
// orchestrator makes every operation as a call to a machine (remote.Do) and records it with
// lintest.CounterClock, its own event counter: the history's only time base. An operation's
// interval contains its real execution, so porcupine never compares two machines' clocks, and no
// clock synchronization is assumed. The only clock the cache's correctness rests on is the cache
// machine's own, through margin below.
//
// The registers are the keys Prefix + "k0" .. "k2". Key k's ownership key is k + "/own".
//
// A cache machine keeps, per key k: owned, val, deadline and the lease L of its latest
// acquisition. Its operations, each drawn uniformly by the orchestrator, on a key drawn uniformly:
//
//   - Get(k): if owned and now < deadline, it answers val: the cached read, no server call.
//     Otherwise it drops ownership and acquires: t0 := now; Grant(TTL), TTL drawn uniformly from
//     [1, maxTTL]; Txn(If CreateRevision(k/own) = 0 Then Put(k/own, with L), Get(k) Else Get(k)).
//     If the Then branch ran, it owns k: val is the Get's, deadline is t0 + TTL·(1 − margin), TTL
//     the Grant's answer. Either way it answers the Get's value. A lease granted for an acquisition
//     that does not take ownership is left to expire.
//   - Put(k, v), by the owner: Txn(If LeaseValue(k/own) = L Then Put(k, v) Else Get(k/own)). If
//     the guard held, val := v. Otherwise, or on an error, it drops ownership.
//   - Renew(k), by the owner: t0 := now; KeepAliveOnce(L). On success, the deadline becomes the
//     later of the old one and t0 + TTL·(1 − margin); on any failure, it drops ownership.
//   - Release(k), by the owner: it drops ownership first, then Revokes L. It never serves under a
//     lease it has started to give up.
//   - Idle: it waits, for a time drawn uniformly from [0, maxTTL] seconds. A lease not renewed in
//     time expires on its own.
//
// Put, Renew and Release on a key the cache does not own do nothing. A writer machine's operations
// are Get(k), a linearizable read; Put(k, v), clientv3's leasing guarded write,
// Txn(If CreateRevision(k/own) = 0 Then Put(k, v)), which applies only when no cache owns k; and
// Idle.
//
// The two assertions:
//
//  1. Linearizability: the history is checked by porcupine against Model, a register per key (the
//     ownership keys are not in it); the orchestrator panics if porcupine finds it not linearizable.
//     Every Get is a read of k; a write that applied is a write of k; a guarded write whose guard
//     failed does nothing; an operation that failed or got no answer is an unknown outcome (kv's
//     rule: a write may take effect later, at most once, or never; a read constrains nothing).
//  2. The cache's own observation: if the server tells a cache that its lease is gone (a
//     KeepAliveOnce answering TTL ≤ 0) or that k/own no longer carries its lease (an owner's Put
//     whose Else branch finds k/own absent or with another lease), while now < deadline (the clock
//     read after the answer), the cache machine panics.
//
// An error is an unknown outcome and never an observation. No request is retried.
//
// margin covers the drift of two monotonic clocks, the cache's and the leader's, each within ρ of
// real time (rhoPpm: 10%, chronyd's range on the target configuration; examples/clockdrift). The
// cache's deadline is t·(1 − margin) on its clock, at most t·(1 − margin)/(1 − ρ) of real time after
// t0; the leader's expiry is t on its clock after it applies the request (after t0), at least
// t/(1 + ρ) of real time. So margin ≥ 2ρ/(1 + ρ) suffices; marginPpm is ⌈2ρ/(1 − ρ)⌉, slightly more
// (etcd-grove#90). That drift condition is the only timing assumption (etcd-grove#90, decision
// (B)): no bound on pauses or message delays. etcd's stale-leader windows (etcd-io/etcd#15247,
// #22714) are fixed in the fork instead.
//
// Known coverage gap: streaming KeepAlive. Its requests are sent by clientv3's own loop, so the
// client has no send time to anchor a deadline to; the workload uses KeepAliveOnce only.
package leasetiming

import (
	"context"
	"strconv"
	"time"

	"github.com/anishathalye/porcupine"
	"github.com/goose-lang/primitive"
	"go.uber.org/zap"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/lease"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/enc"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/lintest"
	"github.com/mit-pdos/etcd-grove/examples/lib/lintest/perclient"
	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
)

// Prefix is the workload's key prefix. No other workload writes under it (examples/etcd/dist/
// client's package doc: no other prefix starts with "lt/").
const Prefix = "lt/"

// NKeys is how many registers there are: Prefix + "k0" .. "k" + (NKeys − 1).
const NKeys = 3

// MaxLeaseTTL is etcd's largest TTL (lease.MaxLeaseTTL, 30 years since lease-fix12; the client
// package's maxLeaseTTL): a Grant of more is refused.
const MaxLeaseTTL = lease.MaxLeaseTTL

// rhoPpm is ρ, a monotonic clock's largest drift from real time, in parts per million: 10%, the
// range in which chronyd sets CLOCK_MONOTONIC's rate (ADJ_TICK) on the target configuration, as it
// is configured (Upamanyu, etcd-grove#90 7461295694; the evidence and what is assumed:
// examples/clockdrift/doc.go). Not a kernel guarantee: the kernel bounds no rate below ~22%. A
// tighter ρ (a slew cap on the machines, or a measured bound) changes only this constant: the proof's
// chain is margin-free (GooseLang/Ext/Clock/DriftLemmas.lean).
const rhoPpm = 100000

// marginPpm is margin in parts per million: ⌈2ρ/(1−ρ)⌉ (222223 at ρ = 10%: a client relies on a 10 s
// lease for about 7.78 s of its own clock), rounded up so that
// marginPpm·(10⁶ − rhoPpm) ≥ 2·rhoPpm·10⁶ holds exactly.
const marginPpm = (2*rhoPpm*1000000 + (1000000 - rhoPpm) - 1) / (1000000 - rhoPpm)

// The operations' kinds.
const (
	KGet     = 0
	KPut     = 1
	KRenew   = 2
	KRelease = 3
	KIdle    = 4
)

// The events: what an operation did. The model reads only EvApplied; the rest are for the counts.
const (
	EvNone     = 0 // nothing the register sees: Renew, Release, Idle, or an operation on a key not owned
	EvCached   = 1 // a cached read
	EvAcquired = 2 // a read whose Txn took ownership
	EvRead     = 3 // a read through the server: a writer's Get, or an acquisition's Else branch
	EvApplied  = 4 // a write that applied
	EvRefused  = 5 // a guarded write whose guard failed
	EvRenewed  = 6 // a renewal that answered a TTL
	EvReleased = 7 // a release whose Revoke succeeded
)

// Input is an operation: its kind, its key and the value a Put writes; TTL is the TTL an
// acquisition asks (a cache's Get), Wait an Idle's time in nanoseconds.
type Input struct {
	Kind int
	Key  string
	Val  string
	TTL  int64
	Wait int64
}

// Output is an operation's outcome: Unknown (an error, or no answer), else what it did and, for a
// Get, the value read ("" for an absent key).
type Output struct {
	Unknown bool
	Ev      int
	Val     string
}

// guaranteed is the client-side deadline of a TTL of ttl seconds answered to a request sent after
// t0: t0 + ttl·(1 − margin). ok is false for a TTL that bounds nothing (≤ 0, or above
// MaxLeaseTTL, which no server answers).
func guaranteed(t0 time.Time, ttl int64) (time.Time, bool) {
	if ttl <= 0 || ttl > MaxLeaseTTL {
		return t0, false
	}
	d := time.Duration(ttl) * time.Second
	return t0.Add(d - d/1000000*marginPpm), true
}

// uniform is a number drawn uniformly from [0, n), n > 0.
func uniform(n uint64) uint64 {
	return primitive.RandomUint64() % n
}

// ctx is a context with the request timeout, and its cancel.
func ctx() (context.Context, context.CancelFunc) {
	return context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
}

// own is key's ownership key.
func own(key string) string {
	return key + "/own"
}

// clampTTL is maxTTL clamped to [1, MaxLeaseTTL].
func clampTTL(maxTTL int64) int64 {
	if maxTTL < 1 {
		return 1
	}
	if maxTTL > MaxLeaseTTL {
		return MaxLeaseTTL
	}
	return maxTTL
}

// ---------------------------------------------------------------------------------------------
// The cache machine

// entry is the cache's state of one key.
type entry struct {
	owned    bool
	lease    clientv3.LeaseID
	val      string
	deadline time.Time
}

// cache is a cache machine's system: its client and its entries. The machine serves one call at a
// time (remote.Serve), so nothing else touches it meanwhile.
type cache struct {
	cli  *clientv3.Client
	ents map[string]*entry
}

// entryOf is key's entry, made (not owned) if new.
func (c *cache) entryOf(key string) *entry {
	e, ok := c.ents[key]
	if !ok {
		e = &entry{}
		c.ents[key] = e
	}
	return e
}

// rangeVal is the value of the first key of a Txn's Get response, "" if none.
func rangeVal(r *clientv3.TxnResponse, i int) string {
	if i >= len(r.Responses) {
		return ""
	}
	rr := r.Responses[i].GetResponseRange()
	if rr == nil || len(rr.Kvs) == 0 {
		return ""
	}
	return string(rr.Kvs[0].Value)
}

// get is the cache's Get.
func (c *cache) get(in Input) Output {
	e := c.entryOf(in.Key)
	if e.owned && time.Now().Before(e.deadline) {
		// The cached read: no server call.
		return Output{Ev: EvCached, Val: e.val}
	}
	e.owned = false
	t0 := time.Now()
	gctx, gcancel := ctx()
	g, err := c.cli.Grant(gctx, in.TTL)
	gcancel()
	if err != nil {
		return Output{Unknown: true}
	}
	tctx, tcancel := ctx()
	r, err := c.cli.Txn(tctx).
		If(clientv3.Compare(clientv3.CreateRevision(own(in.Key)), "=", 0)).
		Then(clientv3.OpPut(own(in.Key), "", clientv3.WithLease(g.ID)), clientv3.OpGet(in.Key)).
		Else(clientv3.OpGet(in.Key)).
		Commit()
	tcancel()
	if err != nil {
		return Output{Unknown: true}
	}
	if !r.Succeeded {
		return Output{Ev: EvRead, Val: rangeVal(r, 0)}
	}
	v := rangeVal(r, 1)
	d, ok := guaranteed(t0, g.TTL)
	e.owned = ok
	e.lease = g.ID
	e.val = v
	e.deadline = d
	return Output{Ev: EvAcquired, Val: v}
}

// put is the cache's Put: the owner's guarded write.
func (c *cache) put(in Input) Output {
	e := c.entryOf(in.Key)
	if !e.owned {
		return Output{}
	}
	pctx, pcancel := ctx()
	r, err := c.cli.Txn(pctx).
		If(clientv3.Compare(clientv3.LeaseValue(own(in.Key)), "=", e.lease)).
		Then(clientv3.OpPut(in.Key, in.Val)).
		Else(clientv3.OpGet(own(in.Key))).
		Commit()
	pcancel()
	if err != nil {
		e.owned = false
		return Output{Unknown: true}
	}
	if r.Succeeded {
		e.val = in.Val
		return Output{Ev: EvApplied}
	}
	e.owned = false
	// Assertion 2: k/own carries the lease until the deadline.
	if ownLost(r, e.lease) && time.Now().Before(e.deadline) {
		panic("dist leaseTiming: the ownership key lost its lease before the cache's deadline")
	}
	return Output{Ev: EvRefused}
}

// ownLost says whether an owner's Put's Else branch found the ownership key absent or attached to
// a lease other than l.
func ownLost(r *clientv3.TxnResponse, l clientv3.LeaseID) bool {
	if len(r.Responses) == 0 {
		return false
	}
	rr := r.Responses[0].GetResponseRange()
	if rr == nil {
		return false
	}
	return len(rr.Kvs) == 0 || clientv3.LeaseID(rr.Kvs[0].Lease) != l
}

// renew is the cache's Renew.
func (c *cache) renew(in Input) Output {
	e := c.entryOf(in.Key)
	if !e.owned {
		return Output{}
	}
	t0 := time.Now()
	kctx, kcancel := ctx()
	r, err := c.cli.KeepAliveOnce(kctx, e.lease)
	kcancel()
	if r != nil && r.TTL <= 0 {
		// The server says the lease is gone (KeepAliveOnce's ErrLeaseNotFound).
		e.owned = false
		// Assertion 2: the lease is there until the deadline.
		if time.Now().Before(e.deadline) {
			panic("dist leaseTiming: the lease is gone before the cache's deadline")
		}
		return Output{}
	}
	if err != nil {
		e.owned = false
		return Output{Unknown: true}
	}
	d, ok := guaranteed(t0, r.TTL)
	if !ok {
		e.owned = false
		return Output{}
	}
	if d.After(e.deadline) {
		e.deadline = d
	}
	return Output{Ev: EvRenewed}
}

// release is the cache's Release: ownership dropped first, then the lease revoked.
func (c *cache) release(in Input) Output {
	e := c.entryOf(in.Key)
	if !e.owned {
		return Output{}
	}
	e.owned = false
	rctx, rcancel := ctx()
	_, err := c.cli.Revoke(rctx, e.lease)
	rcancel()
	if err != nil {
		return Output{Unknown: true}
	}
	return Output{Ev: EvReleased}
}

// idle waits in.Wait nanoseconds.
func idle(in Input) Output {
	time.Sleep(time.Duration(in.Wait))
	return Output{}
}

// CacheOp is a cache machine's operation.
func CacheOp(sys any, input any) any {
	c := sys.(*cache)
	in := input.(Input)
	if in.Kind == KGet {
		return c.get(in)
	}
	if in.Kind == KPut {
		return c.put(in)
	}
	if in.Kind == KRenew {
		return c.renew(in)
	}
	if in.Kind == KRelease {
		return c.release(in)
	}
	if in.Kind == KIdle {
		return idle(in)
	}
	return Output{}
}

// ---------------------------------------------------------------------------------------------
// The writer machine

// WriterOp is a writer machine's operation: Get, the guarded Put, or Idle.
func WriterOp(sys any, input any) any {
	cli := sys.(*clientv3.Client)
	in := input.(Input)
	if in.Kind == KGet {
		gctx, gcancel := ctx()
		g, err := cli.Get(gctx, in.Key)
		gcancel()
		if err != nil {
			return Output{Unknown: true}
		}
		v := ""
		if len(g.Kvs) != 0 {
			v = string(g.Kvs[0].Value)
		}
		return Output{Ev: EvRead, Val: v}
	}
	if in.Kind == KPut {
		pctx, pcancel := ctx()
		r, err := cli.Txn(pctx).
			If(clientv3.Compare(clientv3.CreateRevision(own(in.Key)), "=", 0)).
			Then(clientv3.OpPut(in.Key, in.Val)).
			Commit()
		pcancel()
		if err != nil {
			return Output{Unknown: true}
		}
		if r.Succeeded {
			return Output{Ev: EvApplied}
		}
		return Output{Ev: EvRefused}
	}
	if in.Kind == KIdle {
		return idle(in)
	}
	return Output{}
}

// ---------------------------------------------------------------------------------------------
// The model: a register per key

// reg is a key's register: its value, and the values of the writes of unknown outcome that have
// not taken effect (each may, once, at any later time).
type reg struct {
	key  string
	cur  string
	pend []string
}

// lookup is key's register in st (value "", nothing pending, if absent).
func lookup(st []reg, key string) reg {
	for _, r := range st {
		if r.key == key {
			return r
		}
	}
	return reg{key: key}
}

// setReg is st with r's key's register replaced by r (a new slice).
func setReg(st []reg, r reg) []reg {
	out := make([]reg, 0, len(st)+1)
	found := false
	for _, x := range st {
		if x.key == r.key {
			out = append(out, r)
			found = true
		} else {
			out = append(out, x)
		}
	}
	if !found {
		out = append(out, r)
	}
	return out
}

// without is xs without its first v (a new slice), and whether v was in it.
func without(xs []string, v string) ([]string, bool) {
	out := make([]string, 0, len(xs))
	found := false
	for _, x := range xs {
		if !found && x == v {
			found = true
		} else {
			out = append(out, x)
		}
	}
	return out, found
}

// step is the model's step. A pending write takes effect when a read sees it (the most permissive
// choice: one not seen yet stays pending).
func step(st []reg, in Input, out Output) (bool, []reg) {
	r := lookup(st, in.Key)
	if in.Kind == KGet {
		if out.Unknown || out.Val == r.cur {
			return true, st
		}
		rest, found := without(r.pend, out.Val)
		if !found {
			return false, st
		}
		return true, setReg(st, reg{key: r.key, cur: out.Val, pend: rest})
	}
	if in.Kind == KPut {
		if out.Unknown {
			pend := make([]string, 0, len(r.pend)+1)
			pend = append(pend, r.pend...)
			pend = append(pend, in.Val)
			return true, setReg(st, reg{key: r.key, cur: r.cur, pend: pend})
		}
		if out.Ev == EvApplied {
			return true, setReg(st, reg{key: r.key, cur: in.Val, pend: r.pend})
		}
	}
	return true, st
}

// regEqual says whether two registers are equal.
func regEqual(a reg, b reg) bool {
	if a.key != b.key || a.cur != b.cur || len(a.pend) != len(b.pend) {
		return false
	}
	for i := range a.pend {
		if a.pend[i] != b.pend[i] {
			return false
		}
	}
	return true
}

// partition splits a history by key. Sound and complete for Model: each operation reads or
// writes one key's register only, and linearizability is compositional (Herlihy and Wing 1990,
// Theorem 1: a history is linearizable iff its restriction to each object is), so the history is
// linearizable iff every key's part is. It keeps porcupine's search per key: unpartitioned, a long
// history's search exhausted memory (32 GB, OOM-killed).
func partition(h []porcupine.Operation) [][]porcupine.Operation {
	idx := make(map[string]int)
	var parts [][]porcupine.Operation
	for _, op := range h {
		k := op.Input.(Input).Key
		i, ok := idx[k]
		if !ok {
			i = len(parts)
			idx[k] = i
			parts = append(parts, nil)
		}
		p := parts[i]
		parts[i] = append(p, op)
	}
	return parts
}

// Model is the registers as a porcupine model: every key starts as ""; a Get reads its key; a
// write that applied writes it; a write of unknown outcome may take effect later, at most once, or
// never; a read of unknown outcome constrains nothing; every other operation does nothing.
// (lintest's register models have no unknown outcomes, and txnwork's models etcd's revisions,
// which the ownership keys' writes move: neither fits.)
func Model() porcupine.Model {
	return porcupine.Model{
		Partition: partition,
		Init:      func() any { return []reg{} },
		Step: func(st, input, output any) (bool, any) {
			ok, next := step(st.([]reg), input.(Input), output.(Output))
			return ok, next
		},
		Equal: func(a, b any) bool {
			sa := a.([]reg)
			sb := b.([]reg)
			if len(sa) != len(sb) {
				return false
			}
			for i := range sa {
				if !regEqual(sa[i], sb[i]) {
					return false
				}
			}
			return true
		},
	}
}

// ---------------------------------------------------------------------------------------------
// The orchestrator

// Codec is the machines' calls: inputs and outputs field by field; a Get is a read; the unknown
// output is Output{Unknown: true}.
func Codec() remote.Codec {
	return remote.Codec{
		EncIn: func(in any) []byte {
			x := in.(Input)
			e := &enc.Enc{}
			e.Int(x.Kind)
			e.Str(x.Key)
			e.Str(x.Val)
			e.I64(x.TTL)
			e.I64(x.Wait)
			return e.B
		},
		DecIn: func(b []byte) (any, bool) {
			d := enc.NewDec(b)
			var x Input
			x.Kind = d.Int()
			x.Key = d.Str()
			x.Val = d.Str()
			x.TTL = d.I64()
			x.Wait = d.I64()
			return x, d.Done()
		},
		EncOut: func(out any) []byte {
			o := out.(Output)
			e := &enc.Enc{}
			e.Bool(o.Unknown)
			e.Int(o.Ev)
			e.Str(o.Val)
			return e.B
		},
		DecOut: func(b []byte) (any, bool) {
			d := enc.NewDec(b)
			var o Output
			o.Unknown = d.Bool()
			o.Ev = d.Int()
			o.Val = d.Str()
			return o, d.Done()
		},
		IsRead:    func(in any) bool { return in.(Input).Kind == KGet },
		Unknown:   func(in any) any { return Output{Unknown: true} },
		IsUnknown: func(out any) bool { return out.(Output).Unknown },
	}
}

// Attempt bounds one call to a machine: longer than its longest operation (an Idle of maxTTL
// seconds, or an acquisition's two requests), so that an attempt fails only on the network's
// faults. maxTTL is clamped to [1, MaxLeaseTTL] (no overflow: at most 9·10¹⁸ ns and the rest fit an int64).
func Attempt(maxTTL int64) time.Duration {
	return time.Duration(clampTTL(maxTTL))*time.Second + 2*etcdstart.RequestTimeout + 5*time.Second
}

// Gen is machine c's next operation, of nkeys keys pfx + "k0" .. and TTLs from [1, maxTTL]
// (clamped): for a cache machine (c < caches) Get, Put, Renew, Release or Idle, for a writer Get,
// Put or Idle, drawn uniformly, on a key drawn uniformly; a Put's value is fresh (the machine and a
// random number); an Idle's wait is drawn uniformly from [0, maxWait] nanoseconds.
func Gen(pfx string, nkeys int, caches int, maxTTL int64, maxWait int64) func(int) any {
	m := clampTTL(maxTTL)
	nk := uint64(1)
	if nkeys > 1 {
		nk = uint64(nkeys)
	}
	w := uint64(0)
	if maxWait > 0 {
		w = uint64(maxWait)
	}
	return func(c int) any {
		kinds := uint64(3)
		if c < caches {
			kinds = 5
		}
		kind := int(uniform(kinds))
		if c >= caches && kind == 2 {
			kind = KIdle
		}
		key := pfx + "k" + strconv.Itoa(int(uniform(nk)))
		val := "v" + strconv.Itoa(c) + "-" + strconv.Itoa(int(primitive.RandomUint64()>>1))
		ttl := 1 + int64(uniform(uint64(m)))
		wait := int64(uniform(w + 1))
		return Input{Kind: kind, Key: key, Val: val, TTL: ttl, Wait: wait}
	}
}

// RunSized is the orchestrator on nkeys keys under pfx, idle waits of at most maxWait nanoseconds:
// every machine nodes[c] (the caches first, then the writers) makes ops operations, all machines
// at once, each a call (remote.Do), recorded with the orchestrator's counter clock
// (perclient.History). It panics if porcupine finds the history not linearizable (assertion 1),
// and otherwise returns it. maxWait is at most maxTTL seconds (Attempt's bound).
func RunSized(pfx string, nkeys int, maxWait int64, nodes []string, caches int, ops int,
	maxTTL int64) []porcupine.Operation {
	codec := Codec()
	d := Attempt(maxTTL)
	apply := func(c int, in any) any {
		return remote.Do(nodes[c], in, codec, d)
	}
	h := perclient.History(apply, Gen(pfx, nkeys, caches, maxTTL, maxWait), lintest.CounterClock(),
		len(nodes), ops)
	r, _ := porcupine.CheckOperationsVerbose(Model(), h, 0)
	if r == porcupine.Illegal {
		panic("dist leaseTiming: porcupine found the history not linearizable")
	}
	return h
}

// RunPrefix is RunSized on NKeys keys under pfx, idle waits of at most maxTTL seconds.
func RunPrefix(pfx string, nodes []string, caches int, ops int, maxTTL int64) []porcupine.Operation {
	return RunSized(pfx, NKeys, clampTTL(maxTTL)*1000000000, nodes, caches, ops, maxTTL)
}

// Run is the orchestrator (RunPrefix on Prefix's keys).
func Run(nodes []string, caches int, ops int, maxTTL int64) []porcupine.Operation {
	return RunPrefix(Prefix, nodes, caches, ops, maxTTL)
}

// Rotate is xs rotated left by i (client.Rotate's, copied: machine c prefers member c).
func Rotate[T any](xs []T, i int) []T {
	k := len(xs)
	out := make([]T, k)
	for j := 0; j < k; j++ {
		x := xs[(i+j)%k]
		out[j] = x
	}
	return out
}

// Node is machine c, listening at addr, of the members' client endpoints eps: a cache machine if
// c < caches, else a writer, with a client of its own (eps rotated by c). It never returns, except
// at once when its client fails to be made (no retry: the orchestrator's calls then go unanswered).
func Node(c int, caches int, addr string, eps []string, maxTTL int64) {
	if len(eps) == 0 {
		return
	}
	cli, err := etcdstart.NewClients(Rotate(eps, c), zap.NewNop())
	if err != nil {
		return
	}
	if c < caches {
		newCache := func(int) any { return &cache{cli: cli, ents: make(map[string]*entry)} }
		remote.ServeClient(c, addr, newCache, CacheOp, Codec(), Attempt(maxTTL))
		return
	}
	newWriter := func(int) any { return cli }
	remote.ServeClient(c, addr, newWriter, WriterOp, Codec(), Attempt(maxTTL))
}

// ---------------------------------------------------------------------------------------------
// The counts

// Counts is what a history exercised, for the non-vacuity test and the logs. It checks nothing.
// AfterExpiry and AfterRelease classify a writer's applied write by the last cache event on its
// key before it (in the orchestrator's call order): an acquisition or a renewal (the owner never
// released: its lease expired) or a release.
type Counts struct {
	Ops          int
	Unknown      int // operations of unknown outcome
	Cached       int // cached reads served
	Acquired     int // acquisitions
	Refused      int // writers' guarded writes refused because a cache owned the key
	OwnerWrites  int // caches' writes that applied
	Renewals     int // renewals that answered a TTL
	Releases     int // releases whose Revoke succeeded
	AfterExpiry  int // writers' writes applied after an owner's lease expired
	AfterRelease int // writers' writes applied after an owner's release
}

// String is n for the logs.
func (n Counts) String() string {
	return "ops " + strconv.Itoa(n.Ops) + ", unknown " + strconv.Itoa(n.Unknown) +
		", cached reads " + strconv.Itoa(n.Cached) + ", acquired " + strconv.Itoa(n.Acquired) +
		", refused " + strconv.Itoa(n.Refused) + ", owner writes " + strconv.Itoa(n.OwnerWrites) +
		", renewals " + strconv.Itoa(n.Renewals) + ", releases " + strconv.Itoa(n.Releases) +
		", writes after expiry " + strconv.Itoa(n.AfterExpiry) +
		", writes after release " + strconv.Itoa(n.AfterRelease)
}

// The last cache event on a key, for Tally.
const (
	lastNone     = 0
	lastHeld     = 1
	lastReleased = 2
)

// Tally is what the history h of RunPrefix exercised (the first caches machines the caches).
func Tally(h []porcupine.Operation, caches int) Counts {
	var n Counts
	// at[t] is 1 + the index of the operation called at counter t (0: none)
	at := make([]int, 2*len(h)+2)
	for i, op := range h {
		if op.Call >= 0 && op.Call < int64(len(at)) {
			at[op.Call] = i + 1
		}
	}
	last := make(map[string]int)
	for _, j := range at {
		if j == 0 {
			continue
		}
		op := h[j-1]
		in := op.Input.(Input)
		out := op.Output.(Output)
		n.Ops++
		if out.Unknown {
			n.Unknown++
			continue
		}
		cacheOp := op.ClientId < caches
		switch out.Ev {
		case EvCached:
			n.Cached++
		case EvAcquired:
			n.Acquired++
			last[in.Key] = lastHeld
		case EvRenewed:
			n.Renewals++
			last[in.Key] = lastHeld
		case EvReleased:
			n.Releases++
			last[in.Key] = lastReleased
		case EvRefused:
			if !cacheOp {
				n.Refused++
			}
		case EvApplied:
			if cacheOp {
				n.OwnerWrites++
			} else {
				if last[in.Key] == lastHeld {
					n.AfterExpiry++
				}
				if last[in.Key] == lastReleased {
					n.AfterRelease++
				}
				last[in.Key] = lastNone
			}
		}
	}
	return n
}
