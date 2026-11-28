//go:build n5item1

// Package n5item1 checks, against the real Go code, the cases the N5 item 1 strengthening of
// KV_DeleteOn_dist / Txn_CommitOn_dist newly admits (notes/axiom-review/n5-item1.md): with auth on,
// DeleteRange and Txn requests whose ranges are empty ([k, k)) or inverted (rangeEnd < key), flat
// and nested. For each it logs Go's verdict and checks the store's change: a refusal changes
// nothing; a granted no-op delete deletes nothing, returns no previous pairs and does not bump the
// revision; a granted transaction commits its put in one revision.
//
// Not compiled in the examples module (its go.mod lacks the integration framework's dependencies):
// run it in a checkout of the etcd fork at etc/goose.py's etcd revision, as a package of etcd's
// tests module:
//
//	export PATH=$PATH:/usr/local/go/bin GOTOOLCHAIN=go1.27.3 TMPDIR=<scratch>
//	(clone https://github.com/upamanyus/etcd into $TMPDIR/etcd, check out 18ab647b02772b34e5fd61b3f3c9417bfffab059)
//	mkdir $TMPDIR/etcd/tests/integration/n5item1
//	cp n5item1_test.go $TMPDIR/etcd/tests/integration/n5item1/
//	cd $TMPDIR/etcd/tests && go test -tags n5item1 ./integration/n5item1 -count=1 -v
//
// The expected verdicts are the model's, auth.coversX (Proof/go_etcd_io/etcd/server/v3/auth/Model.lean),
// evaluated by hand on these one- and two-node trees (the derivation is in the report). The
// pre-N1b-1 coverage auth.covers is vacuously true on every empty or inverted range, so each
// "refused" case below is one the old model granted (the reason the shape premises were added).
package n5item1

import (
	"context"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

func TestN5Item1(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 3})
	defer clus.Terminate(t)

	ctx, cancel := context.WithTimeout(t.Context(), 120*time.Second)
	defer cancel()

	// Users and roles, auth enabled last.
	adm := clus.Client(0)
	must := func(_ any, err error) { require.NoError(t, err) }
	rw := clientv3.PermissionType(clientv3.PermReadWrite)
	must(adm.UserAdd(ctx, "root", "123"))
	must(adm.RoleAdd(ctx, "root"))
	must(adm.UserGrantRole(ctx, "root", "root"))
	// alice: READWRITE [a, c): a one-node tree.
	must(adm.UserAdd(ctx, "alice", "pw"))
	must(adm.RoleAdd(ctx, "ra"))
	must(adm.RoleGrantPermission(ctx, "ra", "a", "c", rw))
	must(adm.UserGrantRole(ctx, "alice", "ra"))
	// carol: READWRITE [a, b) and [c, d): a two-node tree (root [a,b), right child [c,d)).
	must(adm.UserAdd(ctx, "carol", "pw"))
	must(adm.RoleAdd(ctx, "rc"))
	must(adm.RoleGrantPermission(ctx, "rc", "a", "b", rw))
	must(adm.RoleGrantPermission(ctx, "rc", "c", "d", rw))
	must(adm.UserGrantRole(ctx, "carol", "rc"))
	must(adm.AuthEnable(ctx))

	mk := func(i int, u, pw string) *clientv3.Client {
		c, err := integration.NewClient(t, clientv3.Config{Endpoints: []string{clus.Members[i].GRPCURL}, Username: u, Password: pw})
		require.NoError(t, err)
		t.Cleanup(func() { c.Close() })
		return c
	}
	root := mk(0, "root", "123")
	alice := mk(1, "alice", "pw")
	carol := mk(2, "carol", "pw")

	for _, k := range []string{"a1", "b", "b1", "c1", "x"} {
		must(root.Put(ctx, k, "v0"))
	}
	snap := func() (int64, map[string]string) {
		r, err := root.Get(ctx, "\x00", clientv3.WithFromKey())
		require.NoError(t, err)
		m := map[string]string{}
		for _, kv := range r.Kvs {
			m[string(kv.Key)] = string(kv.Value)
		}
		return r.Header.Revision, m
	}

	refused := func(name string, err error, r0 int64, s0 map[string]string) {
		r1, s1 := snap()
		t.Logf("CASE %-75s err=%v rev %d -> %d", name, err, r0, r1)
		require.ErrorIs(t, err, rpctypes.ErrPermissionDenied, name)
		require.Equal(t, r0, r1, name)
		require.Equal(t, s0, s1, name)
	}

	// --- DeleteRange ---
	del := func(name string, c *clientv3.Client, key, end string, prev, wantOK bool) {
		r0, s0 := snap()
		opts := []clientv3.OpOption{clientv3.WithRange(end)}
		if prev {
			opts = append(opts, clientv3.WithPrevKV())
		}
		resp, err := c.Delete(ctx, key, opts...)
		if !wantOK {
			refused(name, err, r0, s0)
			return
		}
		require.NoError(t, err, name)
		r1, s1 := snap()
		t.Logf("CASE %-75s err=%v deleted=%d prevs=%d hdr=%d rev %d -> %d", name, err, resp.Deleted, len(resp.PrevKvs), resp.Header.Revision, r0, r1)
		require.Equal(t, int64(0), resp.Deleted, name)   // m.deleted = |rangeIn σ.kvs o| = 0
		require.Empty(t, resp.PrevKvs, name)             // m.prevs = rangeIn σ.kvs o = []
		require.Equal(t, r0, resp.Header.Revision, name) // (kvOpStep (.deleteRange o) σ).rev = σ.rev (commit [])
		require.Equal(t, r0, r1, name)
		require.Equal(t, s0, s1, name)
	}
	// alice, tree {[a,c)}.
	del("D1 alice delete inverted [b,a) (coversX true)", alice, "b", "a", false, true)
	del("D2 alice delete inverted [b,a) prevKV (write true, read true)", alice, "b", "a", true, true)
	del("D3 alice delete empty [b,b) (true)", alice, "b", "b", false, true)
	del("D4 alice delete inverted [z,y) (false)", alice, "z", "y", false, false)
	del("D5 alice delete inverted [c,b) (false)", alice, "c", "b", false, false)
	del("D6 alice delete empty [c,c) (false)", alice, "c", "c", false, false)
	// carol, tree {[a,b), [c,d)}.
	del("D7 carol delete inverted [c,b) (true)", carol, "c", "b", false, true)
	del("D8 carol delete inverted [d,b) (false)", carol, "d", "b", false, false)
	del("D9 carol delete inverted [b1,a) (false)", carol, "b1", "a", false, false)

	// --- Txn ---
	txn := func(name string, c *clientv3.Client, cmps []clientv3.Cmp, thn []clientv3.Op, wantOK bool, wantPut string) {
		r0, s0 := snap()
		resp, err := c.Txn(ctx).If(cmps...).Then(thn...).Commit()
		if !wantOK {
			refused(name, err, r0, s0)
			return
		}
		require.NoError(t, err, name)
		r1, s1 := snap()
		t.Logf("CASE %-75s err=%v succeeded=%v hdr=%d rev %d -> %d", name, err, resp.Succeeded, resp.Header.Revision, r0, r1)
		require.True(t, resp.Succeeded, name)
		require.Equal(t, r0+1, r1, name)
		require.Equal(t, r1, resp.Header.Revision, name)
		require.Equal(t, wantPut, s1["a1"], name)
	}
	cmpVer := func(k, e string) clientv3.Cmp {
		return clientv3.Compare(clientv3.Version(k).WithRange(e), "=", 0)
	}
	txn("T1 alice cmp inverted [z,y) + put a1 (refused)", alice,
		[]clientv3.Cmp{cmpVer("z", "y")}, []clientv3.Op{clientv3.OpPut("a1", "t1")}, false, "")
	txn("T2 alice cmp inverted [b,a) + put a1 (granted; cmp over no key)", alice,
		[]clientv3.Cmp{cmpVer("b", "a")}, []clientv3.Op{clientv3.OpPut("a1", "t2")}, true, "t2")
	txn("T3 alice put a1 + nested delete [z,y) (refused)", alice, nil,
		[]clientv3.Op{clientv3.OpPut("a1", "t3"),
			clientv3.OpTxn(nil, []clientv3.Op{clientv3.OpDelete("z", clientv3.WithRange("y"))}, nil)}, false, "")
	txn("T4 alice put a1 + nested delete [b,a) (granted)", alice, nil,
		[]clientv3.Op{clientv3.OpPut("a1", "t4"),
			clientv3.OpTxn(nil, []clientv3.Op{clientv3.OpDelete("b", clientv3.WithRange("a"))}, nil)}, true, "t4")
	txn("T5 alice put a1 + nested else-branch get [c,c) (refused)", alice, nil,
		[]clientv3.Op{clientv3.OpPut("a1", "t5"),
			clientv3.OpTxn(nil, nil, []clientv3.Op{clientv3.OpGet("c", clientv3.WithRange("c"))})}, false, "")
	txn("T6 carol cmp inverted [d,b) + put a1 (refused)", carol,
		[]clientv3.Cmp{cmpVer("d", "b")}, []clientv3.Op{clientv3.OpPut("a1", "t6")}, false, "")
	txn("T7 carol cmp inverted [c,b) + put a1 (granted)", carol,
		[]clientv3.Cmp{cmpVer("c", "b")}, []clientv3.Op{clientv3.OpPut("a1", "t7")}, true, "t7")
}
