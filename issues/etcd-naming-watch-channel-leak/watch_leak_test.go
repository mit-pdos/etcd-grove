package naming_test

import (
	"context"
	"fmt"
	"runtime"
	"strings"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	"go.etcd.io/etcd/client/v3/naming/endpoints"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

// Canceling the context of a watch channel whose reader has stopped must end the manager's goroutine.
func TestEndpointManagerWatchChannelCancel(t *testing.T) {
	integration.BeforeTest(t, integration.WithoutGoLeakDetection())
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 1})
	defer clus.Terminate(t)

	em, err := endpoints.NewManager(clus.RandClient(), "foo")
	require.NoError(t, err)
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()
	_, err = em.NewWatchChannel(ctx)
	require.NoError(t, err)

	for i := 0; i < 3; i++ {
		key := fmt.Sprintf("foo/a%d", i)
		require.NoError(t, em.AddEndpoint(t.Context(), key, endpoints.Endpoint{Addr: key}))
	}
	time.Sleep(time.Second) // the updates reach the client
	cancel()

	require.Eventually(t, func() bool {
		buf := make([]byte, 1<<20)
		return !strings.Contains(string(buf[:runtime.Stack(buf, true)]), "(*endpointManager).watch")
	}, 5*time.Second, 100*time.Millisecond, "endpointManager.watch still runs 5s after its context was canceled")
}
