// Package leasecatchup is the lease example of a three-member cluster whose member catches up by a
// snapshot (notes/lease-mono3-plan.md, lease-mono3 step 1): three etcd members started in-process
// as examples/etcd/partition starts them (examples/lib/cluster3), snapshots taken often and raft's
// log compacted right below them (SnapCount, SnapCatchUp); a lease granted through member 3; member
// 3 then cut off the two others, filler leases granted through member 1 until the leader's log is
// compacted past member 3's, and the links mended, so that the leader catches member 3 up by a
// snapshot, which member 3 installs (applySnapshot, its lessor recovered from the snapshot's lease
// bucket). Once member 3 lists the last filler, it must list its own lease or confirm that it is
// gone. A minimum-TTL grant before the fillers lets expiry interleave with catch-up.
//
// Each client connects to one member through its bridge. Calls use the examples' request timeout.
// Failed calls cannot establish that a lease has expired.
package leasecatchup

import (
	"context"
	"time"

	"go.uber.org/zap"

	clientv3 "go.etcd.io/etcd/client/v3"

	"github.com/mit-pdos/etcd-grove/examples/lib/cluster3"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// The members' peer, client and bridge addresses: not another example's, so that the examples'
// tests can run at once.
const (
	peerAddr1   = "127.0.0.1:24011"
	peerAddr2   = "127.0.0.1:24012"
	peerAddr3   = "127.0.0.1:24013"
	clientAddr1 = "127.0.0.1:24021"
	clientAddr2 = "127.0.0.1:24022"
	clientAddr3 = "127.0.0.1:24023"
	bridgeAddr1 = "127.0.0.1:24031"
	bridgeAddr2 = "127.0.0.1:24032"
	bridgeAddr3 = "127.0.0.1:24033"
)

// The members' snapshot settings (etcdstart.NewMember), examples/etcd/partition's: a disk snapshot
// every SnapCount applied entries, raft's log then compacted to SnapCatchUp entries below it, so
// that a member a cut kept behind is caught up, once mended, by a snapshot.
const (
	SnapCount   uint64 = 1
	SnapCatchUp uint64 = 1
)

// Give the first lease and fillers a minute and let a separate lease expire during catch-up.
const (
	grantTTL  = 60
	expiryTTL = 1
)

// The number of filler grants made while member 3 is cut off (see the test for why it suffices).
const fillers = 20

// The number of listings of member 3's leases tried after the mend, and the pause after each one
// that does not list the last filler.
const (
	polls     = 60
	pollDelay = 250 * time.Millisecond
)

// run's results: the check passed; a step of the start, or the first grant, failed; member 3 never
// listed the last filler (or no filler was granted).
const (
	Checked     = 0
	StartFailed = 1
	NotCaughtUp = 2
)

// config is the cluster's (cluster3.Config): its token, member names and addresses, and snapshot
// settings.
func config() cluster3.Config {
	return cluster3.Config{
		Token: "leasecatchup", Name1: "leasecatchup-1", Name2: "leasecatchup-2",
		Name3: "leasecatchup-3",
		Peer1: peerAddr1, Peer2: peerAddr2, Peer3: peerAddr3,
		Client1: clientAddr1, Client2: clientAddr2, Client3: clientAddr3,
		Bridge1: bridgeAddr1, Bridge2: bridgeAddr2, Bridge3: bridgeAddr3,
		SnapCount: SnapCount, SnapCatchUp: SnapCatchUp,
	}
}

// grant grants a lease of TTL ttl through cli, in a context with the request timeout.
func grant(cli *clientv3.Client, ttl int64) (*clientv3.LeaseGrantResponse, error) {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	g, err := cli.Lease.Grant(ctx, ttl)
	cancel()
	return g, err
}

// leases lists the leases of cli's member, in a context with the request timeout.
func leases(cli *clientv3.Client) (*clientv3.LeaseLeasesResponse, error) {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	ls, err := cli.Lease.Leases(ctx)
	cancel()
	return ls, err
}

// listed says whether the listing ls has the lease id.
func listed(ls *clientv3.LeaseLeasesResponse, id clientv3.LeaseID) bool {
	found := false
	for i := range ls.Leases {
		if ls.Leases[i].ID == id {
			found = true
		}
	}
	return found
}

// catchupMissing checks a missing lease through the first member. A successful fresh Grant
// means the first member has applied the preceding Raft entries, including any revocation
// already seen by the lagging member. Its local listing can now distinguish expiry from loss.
func catchupMissing(cli *clientv3.Client, id clientv3.LeaseID) bool {
	_, err := grant(cli, expiryTTL)
	if err != nil {
		return false
	}
	ls, err := leases(cli)
	if err != nil {
		return false
	}
	if listed(ls, id) {
		panic("leasecatchup: the member caught up and lost a live lease")
	}
	return true
}

// run is Main with the members' logger lg: it starts the cluster, grants a lease through member 3,
// cuts member 3 off, grants the fillers through member 1, mends the links, waits for member 3 to
// list the last filler and checks the first lease.
func run(lg *zap.Logger) int {
	cfg := config()
	srvs, _, ok := cluster3.StartCluster(cfg, lg)
	if !ok {
		return StartFailed
	}
	c3, err := etcdstart.NewClients([]string{cfg.Bridge3}, lg)
	if err != nil {
		return StartFailed
	}
	c1, err := etcdstart.NewClients([]string{cfg.Bridge1}, lg)
	if err != nil {
		return StartFailed
	}

	// 1. the lease granted through member 3 (which applied it before answering)
	g1, err := grant(c3, grantTTL)
	if err != nil {
		return StartFailed
	}

	// 2. member 3 cut off the two others
	cluster3.PeerStep(srvs, cluster3.PeerCut, 2, 0)
	cluster3.PeerStep(srvs, cluster3.PeerCut, 2, 1)

	// 3. the fillers, through member 1: the log grows, the leader snapshots and compacts it
	var last clientv3.LeaseID
	granted := false
	grant(c1, expiryTTL)
	for i := 0; i < fillers; i++ {
		f, err := grant(c1, grantTTL)
		if err == nil {
			last = f.ID
			granted = true
		}
	}
	if !granted {
		return NotCaughtUp
	}

	// 4. the links mended
	cluster3.PeerStep(srvs, cluster3.PeerMend, 2, 0)
	cluster3.PeerStep(srvs, cluster3.PeerMend, 2, 1)

	// 5. member 3's listing, until it has the last filler; 6. check g1 or its expiry
	for p := 0; p < polls; p++ {
		ls, err := leases(c3)
		if err == nil && listed(ls, last) {
			if !listed(ls, g1.ID) && !catchupMissing(c1, g1.ID) {
				return NotCaughtUp
			}
			return Checked
		}
		time.Sleep(pollDelay)
	}
	return NotCaughtUp
}

// Main runs the example (run) with no logging.
func Main() {
	run(zap.NewNop())
}
