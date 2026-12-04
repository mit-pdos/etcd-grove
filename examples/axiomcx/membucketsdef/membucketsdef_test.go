// Package membucketsdef is the Go evidence for the proposed definition of
// `membership.memBucketsOk` (blocker B1, notes/recover-proof.md, "B1 (2026-12-04)"), with the real
// etcd code at the fork pin (examples/go.mod) on a real bbolt backend:
//
//   - TestDefImagesRecover: images meeting each clause of the definition (members saved by
//     MustSaveMemberToBackend under their own ids, strings valid UTF-8, empty and absent
//     members_removed, cluster version absent or semverNorm of an accepted version, no downgrade
//     key) are loaded by RaftCluster.Recover without a panic, to exactly the saved records.
//   - TestKeyIdMismatch: why the clause `mm.id = id` is there: a value under another id's key loads
//     a record whose ID is not its key.
//   - TestInvalidUTF8: why the UTF-8 clause is there: a member saved with an invalid name or URL
//     loads a different record.
//   - TestImageFactsNotInDefinition: what the definition (pure in the buckets) does NOT say and
//     Recover's axiom still needs from its other premise (B6): an image meeting the definition can
//     lack the local member, or carry other peer URLs than the cluster's current members, and
//     Recover loads it anyway, after which Members() returns the image's URLs.
package membucketsdef

import (
	"reflect"
	"testing"

	"github.com/Masterminds/semver/v3"
	"go.uber.org/zap"

	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/etcdserver/api"
	"go.etcd.io/etcd/server/v3/etcdserver/api/membership"
	"go.etcd.io/etcd/server/v3/storage/backend"
	betesting "go.etcd.io/etcd/server/v3/storage/backend/testing"
	"go.etcd.io/etcd/server/v3/storage/schema"
)

// mbT: schema's *membershipBackend (unexported), through the interface the cluster takes.
type mbT interface {
	membership.MembershipBackend
	MustReadMembersFromBackend() (map[types.ID]*membership.Member, map[types.ID]bool)
}

func mem(id uint64, name string, pus, cus []string, learner bool) *membership.Member {
	return &membership.Member{
		ID:             types.ID(id),
		RaftAttributes: membership.RaftAttributes{PeerURLs: pus, IsLearner: learner},
		Attributes:     membership.Attributes{Name: name, ClientURLs: cus},
	}
}

// image: a fresh backend holding exactly the given members, removed ids and cluster version
// (nil: no clusterVersion key); dropRemoved deletes the members_removed bucket.
func image(t *testing.T, ms []*membership.Member, removed []uint64, ver *semver.Version,
	dropRemoved bool) (backend.Backend, mbT) {
	be, _ := betesting.NewDefaultTmpBackend(t)
	mb := schema.NewMembershipBackend(zap.NewNop(), be)
	mb.MustCreateBackendBuckets()
	for _, m := range ms {
		mb.MustSaveMemberToBackend(m)
	}
	for _, id := range removed {
		mb.MustDeleteMemberFromBackend(types.ID(id))
	}
	if ver != nil {
		mb.MustSaveClusterVersionToBackend(ver)
	}
	if dropRemoved {
		tx := be.BatchTx()
		tx.LockOutsideApply()
		tx.UnsafeDeleteBucket(schema.MembersRemoved)
		tx.Unlock()
	}
	be.ForceCommit()
	return be, mb
}

// recoverOn: a cluster whose local member is `local`, recovered from mb.
func recoverOn(local *membership.Member, mb mbT) *membership.RaftCluster {
	cid := types.ID(0x1234)
	c := membership.NewClusterFromMembers(zap.NewNop(), cid, []*membership.Member{local})
	c.SetID(local.ID, cid)
	c.SetBackend(mb)
	c.Recover(api.UpdateCapability)
	return c
}

func norm(l []string) []string {
	if len(l) == 0 {
		return nil
	}
	return l
}

func same(a, b *membership.Member) bool {
	return a.ID == b.ID && a.IsLearner == b.IsLearner && a.Name == b.Name &&
		reflect.DeepEqual(norm(a.PeerURLs), norm(b.PeerURLs)) &&
		reflect.DeepEqual(norm(a.ClientURLs), norm(b.ClientURLs))
}

func TestDefImagesRecover(t *testing.T) {
	ms := []*membership.Member{
		mem(1, "a", []string{"http://127.0.0.1:2380"}, []string{"http://127.0.0.1:2379"}, false),
		mem(0x2b, "", []string{"http://10.0.0.2:2380", "http://10.0.0.2:2381"}, nil, false),
		mem(0xffffffffffffffff, "ünïcode <&>", nil, []string{}, true),
	}
	vers := []*semver.Version{nil, semver.MustParse("3.0.0"), semver.MustParse("v3.7"),
		semver.MustParse("3.8.0-alpha.0"), semver.MustParse("3.6.0+meta")}
	for _, ver := range vers {
		for _, drop := range []bool{false, true} {
			_, mb := image(t, ms, nil, ver, drop)
			c := recoverOn(ms[0], mb)
			got := c.Members()
			if len(got) != len(ms) {
				t.Fatalf("loaded %d members, want %d", len(got), len(ms))
			}
			for _, m := range ms {
				g := c.Member(m.ID)
				if g == nil || !same(g, m) {
					t.Fatalf("member %x: loaded %+v, saved %+v", uint64(m.ID), g, m)
				}
			}
			if ver == nil && c.Version() != nil || ver != nil && c.Version().String() != ver.String() {
				t.Fatalf("version: loaded %v, saved %v", c.Version(), ver)
			}
			if d := c.DowngradeInfo(); d.Enabled || d.TargetVersion != "" {
				t.Fatalf("a downgrade record loaded from an image without the key")
			}
		}
	}
	t.Logf("%d images loaded to their saved records", 2*len(vers))
}

func TestKeyIdMismatch(t *testing.T) {
	be, mb := image(t, nil, nil, nil, false)
	// members/<id 1's key> := json(member 2)
	tx := be.BatchTx()
	tx.LockOutsideApply()
	tx.UnsafePut(schema.Members, schema.BackendMemberKey(types.ID(1)),
		[]byte(`{"id":2,"peerURLs":["http://x:2380"]}`))
	tx.Unlock()
	be.ForceCommit()
	members, _ := mb.MustReadMembersFromBackend()
	t.Logf("members[1].ID = %x", uint64(members[types.ID(1)].ID))
	if members[types.ID(1)].ID == types.ID(1) {
		t.Fatalf("expected the JSON's id to win")
	}
}

func TestInvalidUTF8(t *testing.T) {
	m := mem(7, "n\xff", []string{"http://\xfe:2380"}, nil, false)
	_, mb := image(t, []*membership.Member{m}, nil, nil, false)
	members, _ := mb.MustReadMembersFromBackend()
	g := members[types.ID(7)]
	t.Logf("saved name %q, loaded %q; saved URL %q, loaded %q", m.Name, g.Name, m.PeerURLs[0], g.PeerURLs[0])
	if same(g, m) {
		t.Fatalf("expected the record to change")
	}
}

func TestImageFactsNotInDefinition(t *testing.T) {
	local := mem(1, "a", []string{"http://127.0.0.1:2380"}, nil, false)
	// (a) the image lacks the local member
	other := mem(2, "b", []string{"http://127.0.0.2:2380"}, nil, false)
	_, mb := image(t, []*membership.Member{other}, nil, nil, false)
	c := recoverOn(local, mb)
	if c.Member(local.ID) != nil {
		t.Fatalf("expected no local member")
	}
	t.Logf("(a) Recover loaded an image without the local member: members %v", c.MemberIDs())
	// (b) the local member with other peer URLs than the cluster's current ones
	moved := mem(1, "a", []string{"http://192.0.2.9:2380"}, nil, false)
	_, mb = image(t, []*membership.Member{moved}, nil, nil, false)
	c = recoverOn(local, mb)
	pu := c.Members()[0].PeerURLs
	t.Logf("(b) before Recover the peer URLs were %v; Members() after: %v", local.PeerURLs, pu)
	if reflect.DeepEqual(pu, local.PeerURLs) {
		t.Fatalf("expected the image's URLs")
	}
}
