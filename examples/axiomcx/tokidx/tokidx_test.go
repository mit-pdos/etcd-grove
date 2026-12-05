// Package tokidx holds the Go check of the axiom review of C1 (notes/axiom-review/p2-AO-C1.md;
// draft notes/p2-AO-C1.md): a simple token `<prefix>.<index>` that `Authenticate` returns carries the
// consistent index the apply read, the Authenticate entry's index minus one (`tokIdxOf`), after plain
// entries, a conf change and an auth disable/re-enable, on the pinned etcd fork. Tests only, no Goose
// project.
package tokidx

import (
	"context"
	"net/url"
	"strconv"
	"strings"
	"testing"
	"time"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/embed"
)

// The simple token's index is the Authenticate entry's index minus one (the entry is the last
// applied one on a quiet single-member cluster), after normal entries, a conf change and an
// auth disable/enable.
func TestTokenIndex(t *testing.T) {
	cfg := embed.NewConfig()
	cfg.Dir = t.TempDir()
	cu, _ := url.Parse("http://127.0.0.1:23791")
	pu, _ := url.Parse("http://127.0.0.1:23801")
	cfg.ListenClientUrls = []url.URL{*cu}
	cfg.AdvertiseClientUrls = []url.URL{*cu}
	cfg.ListenPeerUrls = []url.URL{*pu}
	cfg.AdvertisePeerUrls = []url.URL{*pu}
	cfg.InitialCluster = "default=http://127.0.0.1:23801"
	cfg.AuthToken = "simple"
	cfg.LogLevel = "error"
	e, err := embed.StartEtcd(cfg)
	if err != nil {
		t.Fatal(err)
	}
	defer e.Close()
	<-e.Server.ReadyNotify()
	time.Sleep(time.Second)
	cli, err := clientv3.New(clientv3.Config{Endpoints: []string{cu.String()}})
	if err != nil {
		t.Fatal(err)
	}
	ctx := context.Background()
	must := func(_ any, err error) {
		if err != nil {
			t.Fatal(err)
		}
	}
	must(cli.UserAdd(ctx, "root", "rpw"))
	must(cli.UserGrantRole(ctx, "root", "root"))
	must(cli.UserAdd(ctx, "alice", "apw"))
	must(cli.AuthEnable(ctx))
	time.Sleep(200 * time.Millisecond)
	check := func(tag string) {
		resp, err := cli.Auth.Authenticate(ctx, "alice", "apw")
		if err != nil {
			t.Fatal(err)
		}
		ai := e.Server.AppliedIndex()
		ci := e.Server.CommittedIndex()
		parts := strings.Split(resp.Token, ".")
		idx, _ := strconv.ParseUint(parts[1], 10, 64)
		t.Logf("%s: token %s idx %d applied %d ci %d", tag, resp.Token, idx, ai, ci)
		if idx != ai-1 {
			t.Errorf("%s: token index %d != applied-1 %d", tag, idx, ai-1)
		}
	}
	check("plain")
	check("plain2")
	root, err := clientv3.New(clientv3.Config{Endpoints: []string{cu.String()}, Username: "root", Password: "rpw"})
	if err != nil {
		t.Fatal(err)
	}
	must(root.MemberAddAsLearner(ctx, []string{"http://127.0.0.1:23999"}))
	time.Sleep(200 * time.Millisecond)
	check("after-confchange")
	must(root.AuthDisable(ctx))
	must(root.AuthEnable(ctx))
	time.Sleep(200 * time.Millisecond)
	check("after-reenable")
}
