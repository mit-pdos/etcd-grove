// Package leasetiming is etcd_safe's lease-timing workload (etcd-grove#90; Lean: not yet a
// Workload constructor). It checks the guarantee a lease-holding client relies on without asking
// the server:
//
//	A client that was granted a lease of TTL t, and read its monotonic clock at t0 before it sent
//	the Grant (or a KeepAlive that answered t), knows from its own clock alone that until
//	t0 + t·(1 − margin) the lease has been neither revoked nor expired, and so its attached keys
//	are still in the store, unless the client itself tried to revoke it.
//
// This is what a corrected clientv3/leasing would rely on: the deadline counts from before the
// request, not from when the reply arrives (client/v3/lease.go's deadlineLoop;
// issues/leasing-stale-entry-after-reset.md). The k8s apiserver relies on it too: its lease manager
// attaches later writes to a lease granted at t0 while t0 + t has not passed
// (k8s.io/apiserver/pkg/storage/etcd3/lease_manager.go).
//
// The workload has several client machines. Each runs Work through a clientv3 client of its own,
// with its members rotated (Rotate), and does nops steps, each chosen uniformly from the seven
// below:
//
//   - grant: t0 := now; Grant a TTL drawn uniformly from [1, maxTTL]; then Put the lease's first key
//     with the lease. On success, the deadline is t0 + resp.TTL·(1 − margin). The server's TTL may
//     be raised to its minimum.
//   - attach: Put a new key with the lease (several keys on one lease, attached after the Grant:
//     k8s's lease reuse).
//   - txnPut: the same inside a Txn, as concurrency's Mutex and Election write their keys:
//     If(CreateRevision(key) = 0) Then(Put key with the lease) Else(Get key). The key is new, so a
//     Txn that succeeds took its Then branch.
//   - keepalive: t0 := now; KeepAliveOnce. If it answers the lease with TTL > 0, the deadline
//     becomes the later of the old deadline and t0 + TTL·(1 − margin).
//   - check: a linearizable Get of the lease's keys (its key prefix), then TimeToLive, then
//     t2 := now. While t2 < deadline the checks are the timing checks; once the lease has been seen
//     gone, they are the expiry checks. Both lists are below.
//   - revoke: Revoke. Any outcome takes the lease out of the timing checks. Success means the lease
//     is gone.
//   - idle: nothing. The lease may expire meanwhile.
//
// The steps other than grant and idle act on a lease drawn uniformly from those the client was
// granted, revoked and expired ones included.
//
// Always: a Get of a lease's keys returns only keys a Put or Txn attempted, each with its value,
// attached to the lease; a Txn on a new key that succeeds took its Then branch.
//
// The timing checks (the lease is live: t2 < deadline, and the client has not tried to revoke it):
//   - every key whose Put or Txn succeeded is in the Get;
//   - TimeToLive finds the lease, with TTL ≥ ⌊(deadline − t2)·(1 − ρ)/(1 + ρ)⌋ seconds (ttlFloor).
//     The two sides are on two clocks: deadline − t2 on the client's, TTL on the primary's
//     (int64(remaining.Seconds()), which truncates). Each clock runs within ρ of real time, so
//     the primary's remaining time is at least (1 − ρ)/(1 + ρ) of the client's time to its
//     deadline (since margin ≥ 2ρ/(1 + ρ), the deadline is no later in real time than the
//     primary's expiry), and no more can be asserted. Corrected 2026-12-06: the check was
//     TTL ≥ ⌊deadline − t2⌋, which compares the two clocks as if they agreed and is false of
//     correct code under the drift assumption (it needs margin ≥ 4ρ/(1 + ρ)²; etcd-grove#90
//     7462775359, notes/lease-timing.md). In the lease's last second the guarantee allows TTL 0. Found is GrantedTTL > 0; not found is TTL -1 with GrantedTTL 0 (api/v3rpc/lease.go).
//     TTL alone does not say it: a lease past its expiry but not yet revoked answers TTL ≤ -1
//     too, with its GrantedTTL.
//
// The expiry checks (the lease was seen gone at an earlier step: TimeToLive did not find it, or a
// Revoke succeeded):
//   - the Get finds none of its keys, and TimeToLive still does not find the lease;
//   - a Put, attach or txnPut with the lease fails;
//   - a KeepAliveOnce of the lease never answers TTL > 0.
//
// The checks are one-sided. Only a lease lost early is a failure; a late deletion is not. An
// operation that returns an error is an unknown outcome and constrains nothing: a Grant that
// failed is never looked at, and a key whose Put failed is not required. No step is retried and
// nothing sleeps: a lease expires only when wall-clock time passes during the steps.
//
// margin covers the drift of two monotonic clocks, the client's and the leader's, each within ρ of
// real time (rhoPpm: 10%, chronyd's range on the target configuration; examples/clockdrift). The client's deadline is
// t·(1 − margin) on its clock, at most t·(1 − margin)/(1 − ρ) of real time after t0; the leader's
// expiry is t on its clock after it applies the request (after t0), at least t/(1 + ρ) of real
// time. So margin ≥ 2ρ/(1 + ρ) suffices; marginPpm is ⌈2ρ/(1 − ρ)⌉, slightly more (etcd-grove#90).
// That drift condition is the only timing assumption (etcd-grove#90, decision (B)): no bound on
// pauses or message delays. etcd's stale-leader windows (etcd-io/etcd#15247) are fixed in the fork
// instead.
//
// Known coverage gap: streaming KeepAlive. Its requests are sent by clientv3's own loop, so the
// client has no send time to anchor a deadline to; the workload uses KeepAliveOnce only.
package leasetiming

import (
	"context"
	"strconv"
	"sync"
	"time"

	"github.com/goose-lang/primitive"
	"go.uber.org/zap"

	clientv3 "go.etcd.io/etcd/client/v3"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/enc"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
)

// Prefix is the workload's key prefix: client c's i-th lease's j-th key is Prefix + c + "/" + i +
// "/" + j. No other workload writes under it (examples/etcd/dist/client's package doc: no other
// prefix starts with "lt/").
const Prefix = "lt/"

// MaxLeaseTTL is etcd's largest TTL (lease.MaxLeaseTTL; the client package's maxLeaseTTL): a
// Grant of more is refused.
const MaxLeaseTTL = 9000000000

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

// The steps, drawn uniformly.
const (
	stepGrant = iota
	stepAttach
	stepTxnPut
	stepKeepAlive
	stepCheck
	stepRevoke
	stepIdle
	nSteps
)

// Counts is what one client's run exercised: the test reads it to see that the checks were not
// vacuous. It checks nothing.
type Counts struct {
	Grants       int // leases granted, deadline set
	Attached     int // keys attached to a lease after its Grant (attach and txnPut successes)
	Renewals     int // KeepAliveOnce answers that moved a deadline
	LiveChecks   int // timing checks: a check step at t2 < deadline
	Expired      int // leases seen gone that the client never tried to revoke
	Revoked      int // leases seen gone through a successful Revoke
	ExpiryChecks int // expiry checks: a step on a lease seen gone
}

// fields are n's counts, in Codec's order.
func (n *Counts) fields() []*int {
	return []*int{&n.Grants, &n.Attached, &n.Renewals, &n.LiveChecks, &n.Expired, &n.Revoked,
		&n.ExpiryChecks}
}

// Add adds o to n.
func (n *Counts) Add(o Counts) {
	fs, os := n.fields(), o.fields()
	for i := range fs {
		*fs[i] += *os[i]
	}
}

// String is n for the logs.
func (n Counts) String() string {
	return "grants " + strconv.Itoa(n.Grants) + ", attached " + strconv.Itoa(n.Attached) +
		", renewals " + strconv.Itoa(n.Renewals) + ", live checks " + strconv.Itoa(n.LiveChecks) +
		", expired " + strconv.Itoa(n.Expired) + ", revoked " + strconv.Itoa(n.Revoked) +
		", expiry checks " + strconv.Itoa(n.ExpiryChecks)
}

// key is a key the client tried to attach to a lease.
type key struct {
	name string
	val  string
	ok   bool // its Put or Txn succeeded
}

// lease is a lease the client was granted.
type lease struct {
	id     clientv3.LeaseID
	prefix string // its keys' prefix
	keys   []key  // every key a Put or Txn with the lease attempted
	// timed: in the timing checks (granted, and no Revoke tried), until deadline
	timed    bool
	deadline time.Time
	// gone: seen gone at an earlier step (TimeToLive did not find it, or a Revoke succeeded)
	gone bool
}

// newKey is l's next key and its value.
func (l *lease) newKey() key {
	j := strconv.Itoa(len(l.keys))
	return key{name: l.prefix + j, val: "v" + j}
}

// attempted says whether a Put or Txn with l attempted name with value val.
func (l *lease) attempted(name string, val string) bool {
	for _, k := range l.keys {
		if k.name == name && k.val == val {
			return true
		}
	}
	return false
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

// ttlFloor is the least TTL, in seconds, that TimeToLive may answer for a live lease when the client's
// clock shows left until its deadline: ⌊left·(1 − ρ)/(1 + ρ)⌋ seconds, computed rounding down (the
// division first, so no overflow at MaxLeaseTTL). The primary measures the lease's remaining time on
// its own clock, the client its time to the deadline on its own, each within ρ of real time; the
// primary's remaining time is at least (1 − ρ)/(1 + ρ) of the client's (package doc).
func ttlFloor(left time.Duration) int64 {
	if left <= 0 {
		return 0
	}
	scaled := left / (1000000 + rhoPpm) * (1000000 - rhoPpm)
	return int64(scaled / time.Second)
}

// uniform is a number drawn uniformly from [0, n), n > 0.
func uniform(n uint64) uint64 {
	return primitive.RandomUint64() % n
}

// ctx is a context with the request timeout, and its cancel.
func ctx() (context.Context, context.CancelFunc) {
	return context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
}

// Work is client c's run (see the package doc): nops steps through cli, with TTLs drawn from
// [1, maxTTL] (maxTTL clamped to [1, MaxLeaseTTL]). It panics when a check fails, and otherwise
// returns what it exercised.
func Work(cli *clientv3.Client, c int, nops int, maxTTL int64) Counts {
	if maxTTL < 1 {
		maxTTL = 1
	}
	if maxTTL > MaxLeaseTTL {
		maxTTL = MaxLeaseTTL
	}
	var n Counts
	var ls []*lease
	for i := 0; i < nops; i++ {
		step := uniform(nSteps)
		if step == stepGrant {
			if l, ok := grant(cli, c, len(ls), maxTTL); ok {
				ls = append(ls, l)
				n.Grants++
			}
			continue
		}
		if step == stepIdle || len(ls) == 0 {
			continue
		}
		l := ls[uniform(uint64(len(ls)))]
		switch step {
		case stepAttach:
			attach(cli, l, false, &n)
		case stepTxnPut:
			attach(cli, l, true, &n)
		case stepKeepAlive:
			keepAlive(cli, l, &n)
		case stepCheck:
			check(cli, l, &n)
		case stepRevoke:
			revoke(cli, l, &n)
		}
	}
	return n
}

// grant is the grant step: client c's i-th lease, of a TTL drawn from [1, maxTTL], and its first
// key put with it. ok is false if the Grant failed (an unknown outcome: the lease is never looked
// at).
func grant(cli *clientv3.Client, c int, i int, maxTTL int64) (*lease, bool) {
	ttl := 1 + int64(uniform(uint64(maxTTL)))
	t0 := time.Now()
	gctx, gcancel := ctx()
	g, err := cli.Grant(gctx, ttl)
	gcancel()
	if err != nil {
		return nil, false
	}
	l := &lease{id: g.ID, prefix: Prefix + strconv.Itoa(c) + "/" + strconv.Itoa(i) + "/"}
	l.deadline, l.timed = guaranteed(t0, g.TTL)
	k := l.newKey()
	pctx, pcancel := ctx()
	_, err = cli.Put(pctx, k.name, k.val, clientv3.WithLease(l.id))
	pcancel()
	k.ok = err == nil
	l.keys = append(l.keys, k)
	return l, true
}

// attach is the attach step (txn false) or the txnPut step (txn true) on l: a new key put with l,
// by a Put or inside a Txn. On a lease seen gone it must fail.
func attach(cli *clientv3.Client, l *lease, txn bool, n *Counts) {
	k := l.newKey()
	l.keys = append(l.keys, k)
	actx, acancel := ctx()
	var err error
	if txn {
		var r *clientv3.TxnResponse
		r, err = cli.Txn(actx).
			If(clientv3.Compare(clientv3.CreateRevision(k.name), "=", 0)).
			Then(clientv3.OpPut(k.name, k.val, clientv3.WithLease(l.id))).
			Else(clientv3.OpGet(k.name)).
			Commit()
		if err == nil && !r.Succeeded {
			panic("dist leaseTiming: a Txn on a new key took its Else branch")
		}
	} else {
		_, err = cli.Put(actx, k.name, k.val, clientv3.WithLease(l.id))
	}
	acancel()
	if l.gone {
		// A lease seen gone takes no new key.
		if err == nil {
			panic("dist leaseTiming: a Put with a lease seen gone succeeded")
		}
		n.ExpiryChecks++
		return
	}
	if err == nil {
		l.keys[len(l.keys)-1].ok = true
		n.Attached++
	}
}

// keepAlive is the keepalive step on l.
func keepAlive(cli *clientv3.Client, l *lease, n *Counts) {
	t0 := time.Now()
	kctx, kcancel := ctx()
	r, err := cli.KeepAliveOnce(kctx, l.id)
	kcancel()
	if l.gone {
		// A lease seen gone is never renewed.
		if err == nil && r.TTL > 0 {
			panic("dist leaseTiming: KeepAliveOnce renewed a lease seen gone")
		}
		n.ExpiryChecks++
		return
	}
	if err != nil || r.ID != l.id || !l.timed {
		return
	}
	if d, ok := guaranteed(t0, r.TTL); ok {
		if d.After(l.deadline) {
			l.deadline = d
		}
		n.Renewals++
	}
}

// check is the check step on l: the timing checks while l is live, the expiry checks once it was
// seen gone.
func check(cli *clientv3.Client, l *lease, n *Counts) {
	wasGone := l.gone
	gctx, gcancel := ctx()
	g, gerr := cli.Get(gctx, l.prefix, clientv3.WithPrefix())
	gcancel()
	tctx, tcancel := ctx()
	t, terr := cli.TimeToLive(tctx, l.id)
	tcancel()
	t2 := time.Now()
	if terr == nil && t.ID != l.id {
		panic("dist leaseTiming: TimeToLive answered about another lease")
	}
	if gerr == nil {
		// Always: only attempted keys, with their values, attached to the lease.
		for _, kv := range g.Kvs {
			if !l.attempted(string(kv.Key), string(kv.Value)) || clientv3.LeaseID(kv.Lease) != l.id {
				panic("dist leaseTiming: a Get returned a key no Put with the lease attempted")
			}
		}
	}

	if wasGone {
		// Expiry checks: a lease seen gone stays gone, and so do its keys.
		if gerr == nil && len(g.Kvs) != 0 {
			panic("dist leaseTiming: a key of a lease seen gone is in the store")
		}
		if terr == nil && found(t) {
			panic("dist leaseTiming: TimeToLive found a lease seen gone")
		}
		k := l.keys[0]
		pctx, pcancel := ctx()
		_, perr := cli.Put(pctx, k.name, k.val, clientv3.WithLease(l.id))
		pcancel()
		if perr == nil {
			panic("dist leaseTiming: a Put with a lease seen gone succeeded")
		}
		n.ExpiryChecks++
		return
	}

	if l.timed && t2.Before(l.deadline) {
		// Timing checks: before its client-side deadline, the lease and its keys are there.
		if gerr == nil {
			for _, k := range l.keys {
				if k.ok && !present(g, k) {
					panic("dist leaseTiming: lease's key gone before its client-side deadline")
				}
			}
		}
		if terr == nil {
			if !found(t) || t.TTL < ttlFloor(l.deadline.Sub(t2)) {
				panic("dist leaseTiming: lease gone before its client-side deadline")
			}
		}
		n.LiveChecks++
	}
	if terr == nil && !found(t) {
		l.gone = true
		if l.timed {
			n.Expired++
		}
	}
}

// present says whether the Get g returned k.
func present(g *clientv3.GetResponse, k key) bool {
	for _, kv := range g.Kvs {
		if string(kv.Key) == k.name {
			return true
		}
	}
	return false
}

// found says whether a TimeToLive answer found the lease: a found lease has its granted TTL, at
// least 1 (the server's minimum TTL); not found is TTL -1, GrantedTTL 0.
func found(t *clientv3.LeaseTimeToLiveResponse) bool {
	return t.GrantedTTL > 0
}

// revoke is the revoke step on l: whatever its outcome, l leaves the timing checks; on success it
// is gone.
func revoke(cli *clientv3.Client, l *lease, n *Counts) {
	rctx, rcancel := ctx()
	_, err := cli.Revoke(rctx, l.id)
	rcancel()
	l.timed = false
	if err == nil && !l.gone {
		l.gone = true
		n.Revoked++
	}
}

// Rotate is xs rotated left by i (client.Rotate's, copied: client machine c prefers member c).
func Rotate[T any](xs []T, i int) []T {
	k := len(xs)
	out := make([]T, k)
	for j := 0; j < k; j++ {
		x := xs[(i+j)%k]
		out[j] = x
	}
	return out
}

// Params is the orchestrator's call to a client machine: how many steps, and the largest TTL.
type Params struct {
	Ops    int
	MaxTTL int64
}

// Codec is a client machine's call: Params in, Counts out.
func Codec() remote.Codec {
	return remote.Codec{
		EncIn: func(in any) []byte {
			p := in.(Params)
			e := &enc.Enc{}
			e.Int(p.Ops)
			e.I64(p.MaxTTL)
			return e.B
		},
		DecIn: func(b []byte) (any, bool) {
			d := enc.NewDec(b)
			p := Params{Ops: d.Int(), MaxTTL: d.I64()}
			return p, d.Done()
		},
		EncOut: func(out any) []byte {
			n := out.(Counts)
			e := &enc.Enc{}
			for _, x := range n.fields() {
				e.Int(*x)
			}
			return e.B
		},
		DecOut: func(b []byte) (any, bool) {
			d := enc.NewDec(b)
			var n Counts
			for _, x := range n.fields() {
				*x = d.Int()
			}
			return n, d.Done()
		},
	}
}

// node is a client machine's system: its index and its client.
type node struct {
	c   int
	cli *clientv3.Client
}

// Op is a client machine's call: Work with the call's parameters (a failed check panics there).
func Op(sys any, in any) any {
	s := sys.(node)
	p := in.(Params)
	return Work(s.cli, s.c, p.Ops, p.MaxTTL)
}

// Attempt is how long the orchestrator waits for a client machine's whole run: each step makes at
// most three requests, each within the request timeout.
func Attempt(nops int) time.Duration {
	return time.Duration(3*nops)*etcdstart.RequestTimeout + 30*time.Second
}

// Node is client machine c, listening at addr, of the members' client endpoints eps: it serves the
// orchestrator's calls with a client of its own (eps rotated by c). It never returns, except at
// once when its client fails to be made (no retry: the orchestrator's call then goes unanswered).
func Node(c int, addr string, eps []string, nops int) {
	if len(eps) == 0 {
		return
	}
	cli, err := etcdstart.NewClients(Rotate(eps, c), zap.NewNop())
	if err != nil {
		return
	}
	newClient := func(int) any { return node{c: c, cli: cli} }
	remote.ServeClient(c, addr, newClient, Op, Codec(), Attempt(nops))
}

// Run is the orchestrator: every client machine nodes[c] runs Work with p, all at once. It returns
// the sum of the answers' counts and how many machines answered. A machine that does not answer
// changes nothing: its checks are its own.
func Run(nodes []string, p Params) (Counts, int) {
	outs := make([]any, len(nodes))
	oks := make([]bool, len(nodes))
	var wg sync.WaitGroup
	for c := range nodes {
		wg.Add(1)
		go func() {
			outs[c], oks[c] = remote.Report(nodes[c], p, Codec(), Attempt(p.Ops))
			wg.Done()
		}()
	}
	wg.Wait()
	var sum Counts
	answered := 0
	for c := range nodes {
		if oks[c] {
			sum.Add(outs[c].(Counts))
			answered++
		}
	}
	return sum, answered
}
