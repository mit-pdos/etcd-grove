//go:build memberupdatepanic

// MemberUpdate does not validate the new peer URLs (v3rpc ClusterServer.MemberUpdate, unlike
// MemberAdd, never calls types.NewURLs); the conf change commits, and every other member's apply
// calls rafthttp Transport.UpdatePeer, which panics on types.NewURLs' error ("failed NewURLs").
//
// Run as a package of etcd's tests module:
//
//	mkdir $ETCD/tests/integration/memberupdatepanic
//	cp memberupdate_test.go $ETCD/tests/integration/memberupdatepanic/
//	cd $ETCD/tests && go test -tags memberupdatepanic ./integration/memberupdatepanic -count=1 -v
package memberupdatepanic

import (
	"context"
	"testing"
	"time"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

func TestMemberUpdatePeerURLWithPath(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 3})
	defer clus.Terminate(t)
	clus.WaitLeader(t)
	c := clus.Client(0)
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()
	ml, err := c.MemberList(ctx)
	if err != nil {
		t.Fatal(err)
	}
	id := ml.Members[2].ID
	// a URL with a path: what types.NewURLs (and MemberAdd, and clientv3's MemberUpdate) refuse,
	// sent through the gRPC API itself (any gRPC client of etcdserverpb.Cluster, e.g. another
	// language's client or a proxy), which the server does not validate
	_, err = pb.NewClusterClient(c.ActiveConnection()).MemberUpdate(ctx,
		&pb.MemberUpdateRequest{ID: id, PeerURLs: []string{"http://127.0.0.1:2380/members/promote"}})
	t.Logf("MemberUpdate: %v", err)
	time.Sleep(2 * time.Second)
	// the cluster should still serve
	if _, err := c.Put(ctx, "k", "v"); err != nil {
		t.Fatalf("Put after MemberUpdate: %v", err)
	}
}
