package client

import (
	"context"
	"strconv"

	clientv3 "go.etcd.io/etcd/client/v3"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// The downgrade workload (Lean: Workload.downgrade): etcd's downgrade API, short of starting a downgrade.
// A cluster may be downgraded by one minor version only; a request for any other version is refused, and
// a refused request changes nothing. No client of the deployment asks for a downgrade that is allowed,
// so none is ever pending. The workload writes no key and changes no state, so it runs beside every
// workload but the ones that run alone.
//
// Each round is at one random member, through a client of that member alone:
//
//  1. Validate dgSame, the version the cluster has: a panic if it returns no error;
//  2. Enable dgSkip, two minor versions down: a panic if it returns no error;
//  3. Cancel, with nothing to cancel. It checks nothing: etcd reports success whether or not it
//     cancelled (issues/etcd-downgrade-cancel-reports-success.md);
//  4. Status: a panic if the member reports a downgrade enabled;
//  5. Validate dgNext, the one version allowed. It checks nothing (until the leader's version monitor
//     has set the cluster version to the members' own, dgNext is refused too); its successes are
//     counted for the note.
//
// The rounds start at once, so a member of a new cluster gets requests before it knows the cluster
// version, and must refuse them (the pinned etcd's fix of
// issues/etcd-downgrade-nil-cluster-version-panic.md: it crashed).
//
// dgNext is never enabled: that would lower the cluster version and migrate every member's storage
// under the other workloads, and no Cancel is certain to undo it (its reply says nothing).
const (
	// A bump of etcd's version needs this text reviewed again: all three versions follow from it.
	dgSame = "3.8" // the members' version (api/version's Version), and the cluster's once it is set
	dgNext = "3.7"
	dgSkip = "3.6"
)

// RunDowngrade is the downgrade workload: rounds rounds against the members' client endpoints eps.
func RunDowngrade(eps []string, rounds int) Result {
	clis := make([]*clientv3.Client, len(eps))
	for i, ep := range eps {
		cli, err := newClient([]string{ep})
		if err != nil {
			return ended("downgrade: a member's client failed to connect")
		}
		clis[i] = cli
		defer cli.Close()
	}
	n := 0
	for r := 0; r < rounds; r++ {
		i := pickInt(len(eps))
		dgRefused(clis[i], clientv3.DowngradeValidate, dgSame)
		dgRefused(clis[i], clientv3.DowngradeEnable, dgSkip)
		dgReq(clis[i], clientv3.DowngradeCancel, "")
		dgNotEnabled(clis[i], eps[i])
		if dgReq(clis[i], clientv3.DowngradeValidate, dgNext) {
			n++
		}
	}
	return Result{Checked: true, Note: "Validate accepted: " + strconv.Itoa(n)}
}

// dgReq sends one Downgrade request through cli and reports whether it returned with no error.
func dgReq(cli *clientv3.Client, action clientv3.DowngradeAction, version string) bool {
	return aaReq(func(ctx context.Context) error { _, err := cli.Downgrade(ctx, action, version); return err })
}

// dgRefused panics if a Validate or an Enable of version, which is not one minor version below the
// cluster's, returns with no error.
func dgRefused(cli *clientv3.Client, action clientv3.DowngradeAction, version string) {
	if dgReq(cli, action, version) {
		panic("dist downgrade: a downgrade to " + version + " was not refused")
	}
}

// dgNotEnabled panics if cli's member, at ep, reports a downgrade enabled.
func dgNotEnabled(cli *clientv3.Client, ep string) {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	resp, err := cli.Status(ctx, ep)
	cancel()
	if err == nil && resp.DowngradeInfo.GetEnabled() {
		panic("dist downgrade: a member reports a downgrade enabled")
	}
}
