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

// TestDowngradeThreeMembers: the downgrade workload against three in-process members: every round is
// checked. Then each of its panics is seen to fire: dgRefused on a Validate and on an Enable of the
// version that is allowed, dgNotEnabled at every member once that Enable took effect; and dgRefused
// passes on a second Enable.
func TestDowngradeThreeMembers(t *testing.T) {
	pfx := fmt.Sprintf("downgrade%d", os.Getpid()%100000)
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
	for _, m := range ms {
		s, err := etcdstart.BuildServer(m.Name, cluster[m.Name], m.Client, cluster, pfx,
			etcdstart.NoSnapCount, etcdstart.NoSnapCatchUp, zap.NewNop())
		if err != nil {
			t.Fatal(err)
		}
		s.Start()
		defer s.Stop()
		// the whole peer handler, as the deployment's members (server.MainLogger): the leader's version
		// monitor asks the members for their versions (/version)
		l, err := net.Listen("tcp", m.Peer)
		if err != nil {
			t.Fatal(err)
		}
		defer l.Close()
		go http.Serve(l, etcdhttp.NewPeerHandler(zap.NewNop(), s))
		if err := etcdstart.Serve(s, m.Client); err != nil {
			t.Fatal(err)
		}
		eps = append(eps, m.Client)
	}
	var clis []*clientv3.Client
	for _, ep := range eps {
		cli, err := newClient([]string{ep})
		if err != nil {
			t.Fatal(err)
		}
		defer cli.Close()
		clis = append(clis, cli)
	}
	// Validate reads linearizably, so once one member accepts dgNext they all do.
	await(t, "the cluster version", func() bool { return dgReq(clis[0], clientv3.DowngradeValidate, dgNext) })
	const rounds = 50
	r := RunDowngrade(eps, rounds)
	t.Logf("downgrade: %v", r)
	if !r.Checked || r.Note != "rounds past Validate: "+strconv.Itoa(rounds) {
		t.Fatalf("not every round was checked: %v", r)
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
