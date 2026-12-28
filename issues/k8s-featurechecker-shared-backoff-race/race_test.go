package race

import (
	"net"
	"testing"
	"time"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.uber.org/zap"
	"k8s.io/apiserver/pkg/storage"
	"k8s.io/apiserver/pkg/storage/feature"
)

// check runs CheckClient, as etcd3.New does, on an etcd client of n endpoints that are down.
func check(t *testing.T, n int) {
	var eps []string
	for i := 0; i < n; i++ {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		eps = append(eps, l.Addr().String())
		l.Close()
	}
	c, err := clientv3.New(clientv3.Config{Endpoints: eps, Logger: zap.NewNop()})
	if err != nil {
		t.Fatal(err)
	}
	feature.NewDefaultFeatureSupportChecker().CheckClient(c.Ctx(), c, storage.RequestWatchProgress)
	time.Sleep(3 * time.Second)
	c.Close()
	time.Sleep(100 * time.Millisecond)
}

// Passes under -race.
func TestOneEndpoint(t *testing.T) { check(t, 1) }

// Fails under -race: the endpoints' goroutines share one wait.DelayFunc, whose closure writes its state.
func TestThreeEndpoints(t *testing.T) { check(t, 3) }
