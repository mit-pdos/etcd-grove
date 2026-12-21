package client

import (
	"fmt"
	"math/rand/v2"
	"os"
	"testing"

	"go.uber.org/zap"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/walarea"
)

// TestAuthAdminThreeMembers: the authAdmin workload against three in-process members with the token
// provider (etcdstart.StartMembersAuth, as authN's): it is checked, with every permitted request
// returning (no fault here, so each refusal follows a grant that was in effect); and its check is not
// vacuous: aaRevoked panics on a principal that is still permitted (root, afterwards).
func TestAuthAdminThreeMembers(t *testing.T) {
	pfx := fmt.Sprintf("authadmin%d", os.Getpid()%100000)
	base := uint64(24000 + 10*rand.IntN(1000))
	ms := etcdstart.Members(pfx, 3, base, base+3)
	walarea.ResetMembers(t, ms)
	srvs, err := etcdstart.StartMembersAuth(ms, pfx, etcdstart.NoSnapCount, etcdstart.NoSnapCatchUp, zap.NewNop())
	if err != nil {
		t.Fatal(err)
	}
	var eps []string
	for i, m := range ms {
		defer srvs[i].Stop()
		if err := etcdstart.Serve(srvs[i], m.Client); err != nil {
			t.Fatal(err)
		}
		eps = append(eps, m.Client)
	}
	if !AwaitCluster(eps) {
		t.Fatal("the cluster never served a read")
	}
	r := RunAuthAdmin(eps, func() {})
	t.Logf("authAdmin: %v", r)
	if !r.Checked || r.Note != "permitted requests returned: 12 of 12" {
		t.Fatalf("not checked, or a permitted request failed: %v", r)
	}
	root, err := newUserClient(eps[1], "root", rootPw)
	if err != nil {
		t.Fatal(err)
	}
	defer root.Close()
	if !panics(func() { aaRevoked(root, "root", "nothing", "root/x") }) {
		t.Fatal("aaRevoked did not panic on a permitted principal")
	}
	// step 5's check, live: a client with a wrong password fails to connect (clientv3.New authenticates)
	if bad, err := newUserClient(eps[1], "root", "wrong"); err == nil {
		bad.Close()
		t.Fatal("a client with a wrong password connected")
	}
}
