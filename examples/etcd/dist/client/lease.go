package client

import (
	"context"
	"time"

	clientv3 "go.etcd.io/etcd/client/v3"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// The lease workloads: none writes a key (Lean: writesKeys false), so they run beside the
// workloads that read revisions as their own. Their checks read one member's lessor, so each of
// their clients is of one member (eps[i]), not of the cluster.

// The id leaseRead's TimeToLive asks about (leaseN's: any id; the workloads beside it grant leases
// with ids of the members' prefixes, never 7).
const leaseReadID = clientv3.LeaseID(7)

// leaseExpiry's TTL (below the members' minimum: the lessor grants the minimum, 2 s at the
// members' 10 ticks of 100 ms), and how often and how many times a listing is polled (leaseexpiryN's).
const (
	expiryTTL   = 1
	expiryPolls = 80
	expiryEvery = 250 * time.Millisecond
)

// How many responses keepAliveCheck reads from a KeepAlive stream before it cancels the stream (the
// client sends a renewal every TTL/3: about 0.7 s at the minimum TTL), within the request timeout.
const keepAliveResps = 2

// leaseCatchup's fillers, and how many times, how far apart, its member's listing is polled
// (leasecatchup's; more polls, since a member may be down for a while).
const (
	catchupTTL     = 60
	catchupFillers = 20
	catchupPolls   = 120
	catchupEvery   = 250 * time.Millisecond
)

// leaseGrant grants a lease of TTL ttl through cli, in a context with the request timeout
// (leasecatchup's and leaseexpiryN's grant, copied, with the TTL a parameter).
func leaseGrant(cli *clientv3.Client, ttl int64) (*clientv3.LeaseGrantResponse, error) {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	g, err := cli.Lease.Grant(ctx, ttl)
	cancel()
	return g, err
}

// leaseList lists the leases of cli's member, in a context with the request timeout (the lease
// drivers' leases, copied).
func leaseList(cli *clientv3.Client) (*clientv3.LeaseLeasesResponse, error) {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	ls, err := cli.Lease.Leases(ctx)
	cancel()
	return ls, err
}

// listed says whether the listing ls has the lease id (the lease drivers', copied).
func listed(ls *clientv3.LeaseLeasesResponse, id clientv3.LeaseID) bool {
	found := false
	for i := range ls.Leases {
		if ls.Leases[i].ID == id {
			found = true
		}
	}
	return found
}

// leaseReadCheck (leaseN's check, copied) makes the two reads through a new client of the member
// at addr and panics if either answers wrongly: Leases lists no id twice, TimeToLive answers about
// the lease asked. It reports whether both answered.
func leaseReadCheck(addr string) bool {
	cli, err := newClient([]string{addr})
	if err != nil {
		return false
	}
	defer cli.Close()
	ls, err := leaseList(cli)
	if err != nil {
		return false
	}
	for i := range ls.Leases {
		for j := 0; j < i; j++ {
			if ls.Leases[i].ID == ls.Leases[j].ID {
				panic("dist leaseRead: Leases listed a lease twice")
			}
		}
	}
	tctx, tcancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	ttl, err := cli.Lease.TimeToLive(tctx, leaseReadID)
	tcancel()
	if err != nil {
		return false
	}
	if ttl.ID != leaseReadID {
		panic("dist leaseRead: TimeToLive answered about another lease")
	}
	return true
}

// RunLeaseRead is the leaseRead workload (leaseN's run minus its members' gRPC serving; Lean:
// Workload.leaseRead): leaseReadCheck at every member in turn. Unlike leaseN's, a member whose
// reads fail does not end the workload: the others are still checked.
func RunLeaseRead(eps []string) Result {
	n := 0
	for _, a := range eps {
		if leaseReadCheck(a) {
			n++
		}
	}
	if n == 0 {
		return ended("leaseRead: no member's reads answered")
	}
	return checked()
}

// catchupMissing checks a missing lease through the first member. A successful fresh Grant
// means the first member has applied the preceding Raft entries, including any revocation
// already seen by the lagging member. Its local listing can now distinguish expiry from loss.
func catchupMissing(cli *clientv3.Client, id clientv3.LeaseID) bool {
	_, err := leaseGrant(cli, expiryTTL)
	if err != nil {
		return false
	}
	ls, err := leaseList(cli)
	if err != nil {
		return false
	}
	if listed(ls, id) {
		panic("dist leaseCatchup: the member caught up and lost a live lease")
	}
	return true
}

// catchupResult records expiry of the short lease for TestDist, independently of the check.
func catchupResult(cli *clientv3.Client, probe *clientv3.LeaseGrantResponse, grantErr error) Result {
	res := checked()
	if grantErr == nil && gone(cli, probe.ID) {
		res.Note = "minimum TTL expired"
	}
	return res
}

// RunLeaseCatchup grants a lease through the last member, then a minimum-TTL lease and fillers
// through the first. Once the last member lists the last filler it must list its own lease or
// confirm that it is gone. The network and crashes determine whether catch-up uses a snapshot.
func RunLeaseCatchup(eps []string, ready func()) Result {
	k := len(eps)
	c3, err := newClient([]string{eps[k-1]})
	if err != nil {
		return ended("leaseCatchup: a client failed to connect")
	}
	defer c3.Close()
	c1, err := newClient([]string{eps[0]})
	if err != nil {
		return ended("leaseCatchup: a client failed to connect")
	}
	defer c1.Close()
	g1, err := leaseGrant(c3, catchupTTL)
	if err != nil {
		return ended("leaseCatchup: the first grant failed")
	}
	ready()
	probe, probeErr := leaseGrant(c1, expiryTTL)
	var last clientv3.LeaseID
	granted := false
	for i := 0; i < catchupFillers; i++ {
		f, err := leaseGrant(c1, catchupTTL)
		if err == nil {
			last = f.ID
			granted = true
		}
	}
	if !granted {
		return ended("leaseCatchup: no filler was granted")
	}
	for p := 0; p < catchupPolls; p++ {
		ls, err := leaseList(c3)
		if err == nil && listed(ls, last) {
			if !listed(ls, g1.ID) && !catchupMissing(c1, g1.ID) {
				return ended("leaseCatchup: the expiry check failed")
			}
			return catchupResult(c1, probe, probeErr)
		}
		time.Sleep(catchupEvery)
	}
	return ended("leaseCatchup: the member never listed the last filler")
}

// keepAliveCheck renews the lease g (granted through cli, which answered g.TTL) through cli, once
// (KeepAliveOnce) and by a stream (KeepAlive, until keepAliveResps responses or the request timeout),
// and panics if a successful answer is about another lease or carries another TTL than the grant's.
// A renewal returns the lease's TTL (lessor.Renew's l.ttl), which the grant fixed: the requested TTL
// raised to the members' minimum (lessor.Grant, at every member's lessor, from the same raft entry;
// the members share their configuration, deployment.ServerCfg), and no request changes it; lease ids
// are never reused (each a generated id of a member's prefix). A failed renewal is an unknown outcome
// and checks nothing: an error, a stream that closes (a TTL <= 0 answer closes it, as does the
// timeout). It reports whether the KeepAliveOnce and the stream answered (for the test's note).
//
// Not checked: that a renewal fails once the lease is revoked or expired. etcd's leader renews from
// its own lessor without a quorum round when it ticked recently (ensureLeadership's isActive) and
// the lease is in its lessor (FastLeaseKeepAlive), so a renewal racing the application of the
// revocation can succeed; whether it may is a timing question (etcd-grove#90's leaseTiming).
func keepAliveCheck(cli *clientv3.Client, g *clientv3.LeaseGrantResponse) (bool, bool) {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	r, err := cli.Lease.KeepAliveOnce(ctx, g.ID)
	cancel()
	once := err == nil
	if once && r.ID != g.ID {
		panic("dist leaseExpiry: KeepAliveOnce answered about another lease")
	}
	if once && r.TTL != g.TTL {
		panic("dist leaseExpiry: KeepAliveOnce answered another TTL than the grant's")
	}
	ctx, cancel = context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	ch, err := cli.Lease.KeepAlive(ctx, g.ID)
	if err != nil {
		cancel()
		return once, false
	}
	n := 0
	for r := range ch {
		if r.ID != g.ID {
			panic("dist leaseExpiry: a KeepAlive stream answered about another lease")
		}
		if r.TTL != g.TTL {
			panic("dist leaseExpiry: a KeepAlive stream answered another TTL than the grant's")
		}
		n++
		if n == keepAliveResps {
			break
		}
	}
	cancel()
	return once, n > 0
}

// gone (leaseexpiryN's, copied) polls cli's member's listing until it does not list id, and
// reports whether it saw that within the polls. Unlike leaseexpiryN's, a listing's error does not
// end the polling (the member may be down a while).
func gone(cli *clientv3.Client, id clientv3.LeaseID) bool {
	for i := 0; i < expiryPolls; i++ {
		time.Sleep(expiryEvery)
		ls, err := leaseList(cli)
		if err == nil && !listed(ls, id) {
			return true
		}
	}
	return false
}

// RunLeaseExpiry is the leaseExpiry workload (leaseexpiryN's run minus its members' gRPC serving,
// copied; Lean: Workload.leaseExpiry): a lease of the shortest TTL granted through each member and
// renewed through it (keepAliveCheck: its answers name the lease and the grant's TTL); then, member
// by member, its listing polled until it no longer lists the lease granted through
// it, then listed once more: panics if that listing has the lease again. A member whose grant
// failed is skipped (its lease may exist: an unknown outcome, which the check never looks at).
func RunLeaseExpiry(eps []string) Result {
	clis := make([]*clientv3.Client, len(eps))
	ids := make([]clientv3.LeaseID, len(eps))
	ok := make([]bool, len(eps))
	kaOnce, kaStream := false, false
	for j, a := range eps {
		cli, err := newClient([]string{a})
		if err != nil {
			return ended("leaseExpiry: a client failed to connect")
		}
		defer cli.Close()
		clis[j] = cli
		g, err := leaseGrant(cli, expiryTTL)
		if err == nil {
			ids[j] = g.ID
			ok[j] = true
			o, st := keepAliveCheck(cli, g)
			kaOnce = kaOnce || o
			kaStream = kaStream || st
		}
	}
	n := 0
	for j := range eps {
		if !ok[j] || !gone(clis[j], ids[j]) {
			continue
		}
		ls, err := leaseList(clis[j])
		if err != nil {
			continue
		}
		if listed(ls, ids[j]) {
			panic("dist leaseExpiry: a member listed an expired lease again")
		}
		n++
	}
	if n == 0 {
		return ended("leaseExpiry: no member's check ran")
	}
	return keepAliveResult(kaOnce, kaStream)
}

// keepAliveResult is a checked leaseExpiry's result, noting which renewals answered (for TestDist's
// non-vacuity count; it checks nothing).
func keepAliveResult(once bool, stream bool) Result {
	res := checked()
	if once && stream {
		res.Note = "KeepAliveOnce and KeepAlive answered"
	} else if once {
		res.Note = "KeepAliveOnce answered"
	} else if stream {
		res.Note = "KeepAlive answered"
	}
	return res
}
