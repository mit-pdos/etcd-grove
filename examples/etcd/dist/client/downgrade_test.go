package client

import (
	"context"
	"fmt"
	"math/rand/v2"
	"net"
	"net/http"
	"os"
	"strconv"
	"testing"
	"time"

	"github.com/Masterminds/semver/v3"
	"go.uber.org/zap"

	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	"go.etcd.io/etcd/api/v3/version"
	"go.etcd.io/etcd/client/pkg/v3/types"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/etcdserver/api/etcdhttp"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/walarea"
)

// TestDowngradeVersions: the workload's versions are the members' version, one minor below it and two
// (a new etcd pin needs new ones).
func TestDowngradeVersions(t *testing.T) {
	v := semver.MustParse(version.Version)
	for i, s := range []string{dgSame, dgNext, dgSkip} {
		if want := fmt.Sprintf("%d.%d", v.Major(), v.Minor()-uint64(i)); s != want {
			t.Errorf("%s, not %s", s, want)
		}
	}
}

// startDowngradeMembers starts the first n of the three members of a new cluster, in this process, and
// returns their client endpoints and a client of each. The others' peer addresses accept connections
// and never answer.
func startDowngradeMembers(t *testing.T, pfx string, n int) ([]string, []*clientv3.Client) {
	pfx = fmt.Sprintf("%s%d", pfx, os.Getpid()%100000)
	base := uint64(10000 + 10*rand.IntN(2200)) // below Linux's ephemeral ports (32768)
	ms := etcdstart.Members(pfx, 3, base, base+3)
	walarea.ResetMembers(t, ms)
	t.Cleanup(func() {
		for _, m := range ms {
			os.RemoveAll(walarea.Area(m.Name))
			os.RemoveAll(walarea.DataDir(m.Name))
		}
	})
	cluster := types.URLsMap{}
	for _, m := range ms {
		cluster[m.Name] = types.URLs{{Scheme: "http", Host: m.Peer}}
	}
	var eps []string
	var clis []*clientv3.Client
	for i, m := range ms {
		l, err := net.Listen("tcp", m.Peer)
		if err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { l.Close() })
		if i >= n {
			continue
		}
		s, err := etcdstart.BuildServer(m.Name, cluster[m.Name], m.Client, cluster, pfx,
			etcdstart.NoSnapCount, etcdstart.NoSnapCatchUp, zap.NewNop())
		if err != nil {
			t.Fatal(err)
		}
		s.Start()
		t.Cleanup(s.Stop)
		// the whole peer handler, as the deployment's members (server.MainLogger): the leader's version
		// monitor asks the members for their versions (/version)
		go http.Serve(l, etcdhttp.NewPeerHandler(zap.NewNop(), s))
		if err := etcdstart.Serve(s, m.Client); err != nil {
			t.Fatal(err)
		}
		cli, err := newClient([]string{m.Client})
		if err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { cli.Close() })
		eps, clis = append(eps, m.Client), append(clis, cli)
	}
	return eps, clis
}

// TestDowngradeVersionUnset: the downgrade workload while the cluster version is not set. The third
// member never answers, so the leader is still asking it for its version. The members refuse every
// request and none crashes (this process would die).
func TestDowngradeVersionUnset(t *testing.T) {
	eps, clis := startDowngradeMembers(t, "dgunset", 2)
	if !AwaitCluster(eps) {
		t.Fatal("the cluster never served a read")
	}
	unset := func(i int) bool {
		ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
		defer cancel()
		_, err := clis[i].Downgrade(ctx, clientv3.DowngradeValidate, dgNext)
		return err != nil && err.Error() == rpctypes.ErrClusterVersionUnavailable.Error()
	}
	const rounds = 20
	r := RunDowngrade(eps, rounds)
	t.Logf("downgrade: %v", r)
	if !r.Checked || r.Note != "Validate accepted: 0" {
		t.Fatalf("not checked, or a Validate was accepted: %v", r)
	}
	for i := range clis {
		if !unset(i) {
			t.Fatalf("member %d knew the cluster version before the workload ended", i)
		}
	}
}

// TestDowngradeThreeMembers: the downgrade workload against three in-process members, once the cluster
// version is set: Validate dgNext is accepted in every round. Then each of the workload's panics is seen
// to fire: dgRefused on a Validate and on an Enable of the version that is allowed, dgNotEnabled at every
// member once that Enable took effect; and dgRefused passes on a second Enable.
func TestDowngradeThreeMembers(t *testing.T) {
	eps, clis := startDowngradeMembers(t, "downgrade", 3)
	// Validate reads linearizably, so once one member accepts dgNext they all do.
	await(t, "the cluster version", func() bool { return dgReq(clis[0], clientv3.DowngradeValidate, dgNext) })
	const rounds = 50
	r := RunDowngrade(eps, rounds)
	t.Logf("downgrade: %v", r)
	if !r.Checked || r.Note != "Validate accepted: "+strconv.Itoa(rounds) {
		t.Fatalf("not checked, or a Validate was refused: %v", r)
	}

	if !panics(func() { dgRefused(clis[0], clientv3.DowngradeValidate, dgNext) }) {
		t.Fatal("dgRefused did not panic on an accepted Validate")
	}
	if !panics(func() { dgRefused(clis[0], clientv3.DowngradeEnable, dgNext) }) {
		t.Fatal("dgRefused did not panic on an accepted Enable")
	}
	dgRefused(clis[1], clientv3.DowngradeEnable, dgNext)
	for i := range clis {
		await(t, "dgNotEnabled's panic", func() bool { return panics(func() { dgNotEnabled(clis[i], eps[i]) }) })
	}
	if _, err := clis[2].Downgrade(context.Background(), clientv3.DowngradeCancel, ""); err != nil {
		t.Fatal(err)
	}
	for i := range clis {
		await(t, "the cancellation", func() bool { return !panics(func() { dgNotEnabled(clis[i], eps[i]) }) })
	}
}

// await waits until f holds.
func await(t *testing.T, what string, f func() bool) {
	t.Helper()
	for deadline := time.Now().Add(time.Minute); !f(); time.Sleep(20 * time.Millisecond) {
		if time.Now().After(deadline) {
			t.Fatalf("waited too long for %s", what)
		}
	}
}
