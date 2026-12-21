package clientv3test

import (
	"testing"

	"github.com/stretchr/testify/require"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/client/v3/namespace"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

// A namespace whose prefix ends in 0xff (but is not all 0xff): a FromKey Get
// ranges up to the prefix with its last non-0xff byte incremented and the 0xff
// bytes turned into 0x00 ("a\xff" -> "b\x00"), which includes the key "b",
// outside the namespace; unprefixGetResponse then slices "b"[2:].
func TestNamespaceFromKeyPrefixEndingFF(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 1})
	defer clus.Terminate(t)

	c := clus.Client(0)
	_, err := c.Put(t.Context(), "b", "outside")
	require.NoError(t, err)

	nsKV := namespace.NewKV(c.KV, "a\xff")
	resp, err := nsKV.Get(t.Context(), "", clientv3.WithFromKey())
	require.NoError(t, err)
	require.Empty(t, resp.Kvs, "keys outside the namespace returned")
}
