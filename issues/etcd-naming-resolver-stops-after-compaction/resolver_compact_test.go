package naming_test

import (
	"net/url"
	"sync"
	"testing"
	"time"

	"github.com/stretchr/testify/require"
	gresolver "google.golang.org/grpc/resolver"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/client/v3/naming/endpoints"
	"go.etcd.io/etcd/client/v3/naming/resolver"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

// recordingConn records what the resolver tells gRPC.
type recordingConn struct {
	gresolver.ClientConn
	mu    sync.Mutex
	addrs map[string]bool
	errs  int
}

func (c *recordingConn) UpdateState(s gresolver.State) error {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.addrs = make(map[string]bool)
	for _, ep := range s.Endpoints {
		c.addrs[ep.Addresses[0].Addr] = true
	}
	return nil
}

func (c *recordingConn) ReportError(error) {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.errs++
}

func (c *recordingConn) has(addr string) bool {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.addrs[addr]
}

// A resolver whose client was cut off from etcd while its revision was compacted must report the
// endpoints registered since, or an error.
func TestEtcdGrpcResolverCompactedWhileDisconnected(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 3, UseBridge: true})
	defer clus.Terminate(t)
	cli, other := clus.Client(0), clus.Client(1)

	em, err := endpoints.NewManager(other, "foo")
	require.NoError(t, err)
	require.NoError(t, em.AddEndpoint(t.Context(), "foo/a", endpoints.Endpoint{Addr: "a"}))
	_, err = cli.Get(t.Context(), "foo/a") // member 0 has it
	require.NoError(t, err)

	b, err := resolver.NewBuilder(cli)
	require.NoError(t, err)
	conn := &recordingConn{}
	r, err := b.Build(gresolver.Target{URL: url.URL{Scheme: "etcd", Path: "/foo"}}, conn, gresolver.BuildOptions{})
	require.NoError(t, err)
	defer r.Close()
	require.Eventually(t, func() bool { return conn.has("a") }, 5*time.Second, 10*time.Millisecond)
	time.Sleep(500 * time.Millisecond) // the watch is open

	clus.Members[0].Bridge().PauseConnections()
	clus.Members[0].Bridge().DropConnections()
	require.NoError(t, em.DeleteEndpoint(t.Context(), "foo/a"))
	require.NoError(t, em.AddEndpoint(t.Context(), "foo/b", endpoints.Endpoint{Addr: "b"}))
	resp, err := other.Get(t.Context(), "foo/b")
	require.NoError(t, err)
	_, err = other.Compact(t.Context(), resp.Header.Revision, clientv3.WithCompactPhysical())
	require.NoError(t, err)
	time.Sleep(time.Second) // member 0 applies the compaction
	clus.Members[0].Bridge().UnpauseConnections()

	require.Eventually(t, func() bool {
		conn.mu.Lock()
		defer conn.mu.Unlock()
		return conn.addrs["b"] || conn.errs > 0
	}, 20*time.Second, 100*time.Millisecond, "20s after reconnecting, the resolver has reported neither the new endpoint nor an error")
}
