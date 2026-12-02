package axrev

import (
	"testing"

	"github.com/Masterminds/semver/v3"
	"go.uber.org/zap"

	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/etcdserver/api"
	"go.etcd.io/etcd/server/v3/etcdserver/api/membership"
	betesting "go.etcd.io/etcd/server/v3/storage/backend/testing"
	"go.etcd.io/etcd/server/v3/storage/schema"
)

// The version slot: c.Version() non-nil once, then a Recover from an image whose
// `cluster` bucket has no clusterVersion key makes it nil again.
func TestRecoverDropsKnownVersion(t *testing.T) {
	lg := zap.NewNop()
	be, _ := betesting.NewDefaultTmpBackend(t)
	defer be.Close()
	mb := schema.NewMembershipBackend(lg, be)
	urls, _ := types.NewURLs([]string{"http://127.0.0.1:2380"})
	m := membership.NewMember("a", urls, "tok", nil)
	cid := types.ID(0x1234)
	c := membership.NewClusterFromMembers(lg, cid, []*membership.Member{m})
	c.SetID(m.ID, cid)
	c.SetBackend(mb)
	mb.MustSaveMemberToBackend(m)
	mb.MustSaveClusterVersionToBackend(semver.MustParse("3.6.0"))
	be.ForceCommit()

	c.Recover(api.UpdateCapability)
	v1 := c.Version()
	t.Logf("first Recover: Version() = %v", v1)
	if v1 == nil {
		return // the triple's null branch (not taken in Go: the image has a version)
	}

	// The image without a cluster version (the boot log's image).
	tx := be.BatchTx()
	tx.LockOutsideApply()
	tx.UnsafeDelete(schema.Cluster, schema.ClusterClusterVersionKeyName)
	tx.Unlock()
	be.ForceCommit()

	c.Recover(api.UpdateCapability)
	v2 := c.Version()
	t.Logf("second Recover: Version() = %v", v2)
	// The slot says the version is known: a client that relies on it dereferences it.
	x := *v2 // a plain load: Version.spec (known = true) gives v2 ↦□ x
	t.Logf("%v", x)
}
