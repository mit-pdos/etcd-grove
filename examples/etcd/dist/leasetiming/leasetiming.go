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
// issues/leasing-stale-entry-after-reset.md).
//
// The workload has several client machines. Each runs Work through a clientv3 client of its own,
// with its members rotated (Rotate), and does nops steps, each chosen uniformly from the five
// below:
//
//   - grant: t0 := now; Grant a TTL drawn uniformly from [1, maxTTL]; then Put the lease's own key
//     with the lease. On success, the deadline is t0 + resp.TTL·(1 − margin). The server's TTL may
//     be raised to its minimum.
//   - keepalive: t0 := now; KeepAliveOnce. If it answers the lease with TTL > 0, the deadline
//     becomes the later of the old deadline and t0 + TTL·(1 − margin).
//   - check: a linearizable Get of the lease's key, then TimeToLive, then t2 := now. While
//     t2 < deadline the checks are the timing checks; once the lease has been seen gone, they are
//     the expiry checks. Both lists are below.
//   - revoke: Revoke. Any outcome takes the lease out of the timing checks. Success means the lease
//     is gone.
//   - idle: nothing. The lease may expire meanwhile.
//
// The keepalive, check and revoke steps act on a lease drawn uniformly from those the client was
// granted, revoked and expired ones included.
//
// The timing checks (the lease is live: t2 < deadline, and the client has not tried to revoke it):
//   - if the lease's Put succeeded, the Get returns the key with its value, attached to the lease;
//   - TimeToLive finds the lease, with TTL ≥ ⌊deadline − t2⌋ seconds. The leader answers
//     int64(remaining.Seconds()), which truncates: in the lease's last second the guarantee allows
//     TTL 0. Found is GrantedTTL > 0; not found is TTL -1 with GrantedTTL 0 (api/v3rpc/lease.go).
//     TTL alone does not say it: a lease past its expiry but not yet revoked answers TTL ≤ -1
//     too, with its GrantedTTL.
//
// The expiry checks (the lease was seen gone at an earlier step: TimeToLive did not find it, or a
// Revoke succeeded):
//   - the Get finds no key, and TimeToLive still does not find the lease;
//   - a Put of the key with the lease fails;
//   - a KeepAliveOnce of the lease never answers TTL > 0.
//
// The checks are one-sided. Only a lease lost early is a failure; a late deletion is not. An
// operation that returns an error is an unknown outcome and constrains nothing: a Grant that
// failed is never looked at, and a key whose Put failed is not required. No step is retried and
// nothing sleeps: a lease expires only when wall-clock time passes during the steps.
//
// margin covers the drift of two monotonic clocks, the client's and the leader's: ρ = 500 ppm each
// (Linux slews CLOCK_MONOTONIC by at most 500 ppm), so margin = 2ρ. The guarantee needs no other
// timing assumption about the client. etcd-grove#90 asks Upamanyu whether the servers need one
// (option (A): pauses and delays bounded) or a fork fix (option (B)) for the stale-leader windows
// of etcd-io/etcd#15247.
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

// Prefix is the workload's key prefix: client c's i-th lease's key is Prefix + c + "/" + i. No
// other workload writes under it (examples/etcd/dist/client's package doc: no other prefix starts
// with "lt/").
const Prefix = "lt/"

// MaxLeaseTTL is etcd's largest TTL (lease.MaxLeaseTTL; the client package's maxLeaseTTL): a
// Grant of more is refused.
const MaxLeaseTTL = 9000000000

// marginPpm is margin in parts per million: 2ρ, with ρ = 500 ppm per monotonic clock.
const marginPpm = 1000

// The steps, drawn uniformly.
const (
	stepGrant = iota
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
	Renewals     int // KeepAliveOnce answers that moved a deadline
	LiveChecks   int // timing checks: a check step at t2 < deadline
	Expired      int // leases seen gone that the client never tried to revoke
	Revoked      int // leases seen gone through a successful Revoke
	ExpiryChecks int // expiry checks: a check or keepalive step on a lease seen gone
}

// Add adds o to n.
func (n *Counts) Add(o Counts) {
	n.Grants += o.Grants
	n.Renewals += o.Renewals
	n.LiveChecks += o.LiveChecks
	n.Expired += o.Expired
	n.Revoked += o.Revoked
	n.ExpiryChecks += o.ExpiryChecks
}

// String is n for the logs.
func (n Counts) String() string {
	return "grants " + strconv.Itoa(n.Grants) + ", renewals " + strconv.Itoa(n.Renewals) +
		", live checks " + strconv.Itoa(n.LiveChecks) + ", expired " + strconv.Itoa(n.Expired) +
		", revoked " + strconv.Itoa(n.Revoked) + ", expiry checks " + strconv.Itoa(n.ExpiryChecks)
}

// lease is a lease the client was granted.
type lease struct {
	id    clientv3.LeaseID
	key   string
	val   string
	putOk bool // the Put of key with the lease succeeded
	// timed: in the timing checks (granted, and no Revoke tried), until deadline
	timed    bool
	deadline time.Time
	// gone: seen gone at an earlier step (TimeToLive did not find it, or a Revoke succeeded)
	gone bool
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

// grant is the grant step: client c's i-th lease, of a TTL drawn from [1, maxTTL], and its key put
// with it. ok is false if the Grant failed (an unknown outcome: the lease is never looked at).
func grant(cli *clientv3.Client, c int, i int, maxTTL int64) (*lease, bool) {
	ttl := 1 + int64(uniform(uint64(maxTTL)))
	t0 := time.Now()
	gctx, gcancel := ctx()
	g, err := cli.Grant(gctx, ttl)
	gcancel()
	if err != nil {
		return nil, false
	}
	l := &lease{id: g.ID, key: Prefix + strconv.Itoa(c) + "/" + strconv.Itoa(i), val: "v" + strconv.Itoa(i)}
	l.deadline, l.timed = guaranteed(t0, g.TTL)
	pctx, pcancel := ctx()
	_, err = cli.Put(pctx, l.key, l.val, clientv3.WithLease(l.id))
	pcancel()
	l.putOk = err == nil
	return l, true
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
	g, gerr := cli.Get(gctx, l.key)
	gcancel()
	tctx, tcancel := ctx()
	t, terr := cli.TimeToLive(tctx, l.id)
	tcancel()
	t2 := time.Now()
	if terr == nil && t.ID != l.id {
		panic("dist leaseTiming: TimeToLive answered about another lease")
	}

	if wasGone {
		// Expiry checks: a lease seen gone stays gone, and so do its keys.
		if gerr == nil && len(g.Kvs) != 0 {
			panic("dist leaseTiming: a key of a lease seen gone is in the store")
		}
		if terr == nil && found(t) {
			panic("dist leaseTiming: TimeToLive found a lease seen gone")
		}
		pctx, pcancel := ctx()
		_, perr := cli.Put(pctx, l.key, l.val, clientv3.WithLease(l.id))
		pcancel()
		if perr == nil {
			panic("dist leaseTiming: a Put with a lease seen gone succeeded")
		}
		n.ExpiryChecks++
		return
	}

	if l.timed && t2.Before(l.deadline) {
		// Timing checks: before its client-side deadline, the lease and its key are there.
		if gerr == nil && l.putOk {
			if len(g.Kvs) != 1 || string(g.Kvs[0].Key) != l.key || string(g.Kvs[0].Value) != l.val ||
				clientv3.LeaseID(g.Kvs[0].Lease) != l.id {
				panic("dist leaseTiming: lease's key gone before its client-side deadline")
			}
		}
		if terr == nil {
			left := int64(l.deadline.Sub(t2) / time.Second)
			if !found(t) || t.TTL < left {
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
		out[j] = xs[(i+j)%k]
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
			for _, x := range []int{n.Grants, n.Renewals, n.LiveChecks, n.Expired, n.Revoked, n.ExpiryChecks} {
				e.Int(x)
			}
			return e.B
		},
		DecOut: func(b []byte) (any, bool) {
			d := enc.NewDec(b)
			n := Counts{Grants: d.Int(), Renewals: d.Int(), LiveChecks: d.Int(), Expired: d.Int(),
				Revoked: d.Int(), ExpiryChecks: d.Int()}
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
