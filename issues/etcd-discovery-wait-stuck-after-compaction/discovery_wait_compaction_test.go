package embed_test

import (
	"context"
	"net"
	"net/url"
	"strings"
	"testing"
	"time"

	"github.com/stretchr/testify/require"
	"go.uber.org/zap"
	"go.uber.org/zap/zapcore"
	"go.uber.org/zap/zaptest/observer"

	"go.etcd.io/etcd/client/pkg/v3/types"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/embed"
	"go.etcd.io/etcd/server/v3/etcdserver/api/v3discovery"
)

// TestDiscoveryWaitAcrossCompaction: two members bootstrap a cluster of size 2 through the v3 discovery
// service. While the first waits for the second, the discovery etcd restarts. Both must get the cluster,
// also when the discovery etcd compacted its history before the restart.
func TestDiscoveryWaitAcrossCompaction(t *testing.T) {
	for _, tc := range []struct {
		name    string
		compact bool
	}{{"restart", false}, {"compact and restart", true}} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			dir, client, peer := t.TempDir(), freeURL(t), freeURL(t)
			stop := startDiscoveryEtcd(t, dir, client, peer)
			cli, err := clientv3.New(clientv3.Config{Endpoints: []string{client.String()}, Logger: zap.NewNop()})
			require.NoError(t, err)
			defer cli.Close()
			ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
			defer cancel()
			_, err = cli.Put(ctx, "/_etcd/registry/token/_config/size", "2")
			require.NoError(t, err)

			join := func(lg *zap.Logger, id types.ID, config string) <-chan string {
				ch := make(chan string, 1)
				go func() {
					cluster, jerr := v3discovery.JoinCluster(lg, &v3discovery.DiscoveryConfig{
						Token: "token",
						ConfigSpec: clientv3.ConfigSpec{
							Endpoints:        []string{client.String()},
							DialTimeout:      embed.DefaultDiscoveryDialTimeout,
							RequestTimeout:   embed.DefaultDiscoveryRequestTimeOut,
							KeepAliveTime:    embed.DefaultDiscoveryKeepAliveTime,
							KeepAliveTimeout: embed.DefaultDiscoveryKeepAliveTimeOut,
							Secure:           &clientv3.SecureConfig{InsecureTransport: true},
						},
					}, id, config)
					if jerr != nil {
						cluster = "error: " + jerr.Error()
					}
					ch <- cluster
				}()
				return ch
			}
			core, logs := observer.New(zapcore.InfoLevel)
			waits := func() int { return logs.FilterMessage("waiting for peers from discovery service").Len() }
			first := join(zap.New(core), 1, "m1=http://10.0.0.1:2380")
			require.Eventually(t, func() bool { return waits() > 0 }, 10*time.Second, 10*time.Millisecond)
			time.Sleep(500 * time.Millisecond) // the watch is established

			// other keys of the same discovery etcd (another cluster's registration, say)
			var rev int64
			for i := 0; i < 5; i++ {
				resp, perr := cli.Put(ctx, "/_etcd/registry/other", strings.Repeat("x", i))
				require.NoError(t, perr)
				rev = resp.Header.Revision
			}
			if tc.compact {
				_, err = cli.Compact(ctx, rev)
				require.NoError(t, err)
			}
			stop()
			stop = startDiscoveryEtcd(t, dir, client, peer)
			defer func() { stop() }()

			const want = "m1=http://10.0.0.1:2380,m2=http://10.0.0.2:2380"
			require.Equal(t, want, <-join(zap.NewNop(), 2, "m2=http://10.0.0.2:2380"))
			before := waits()
			select {
			case got := <-first:
				require.Equal(t, want, got)
			case <-time.After(10 * time.Second):
				t.Fatalf("the first member still waits 10s after both registered; it started %d new watches meanwhile", waits()-before)
			}
		})
	}
}

func freeURL(t *testing.T) url.URL {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	require.NoError(t, err)
	defer l.Close()
	return url.URL{Scheme: "http", Host: l.Addr().String()}
}

func startDiscoveryEtcd(t *testing.T, dir string, client, peer url.URL) (stop func()) {
	cfg := embed.NewConfig()
	cfg.Dir, cfg.LogLevel = dir, "fatal"
	cfg.ListenClientUrls, cfg.AdvertiseClientUrls = []url.URL{client}, []url.URL{client}
	cfg.ListenPeerUrls, cfg.AdvertisePeerUrls = []url.URL{peer}, []url.URL{peer}
	cfg.InitialCluster = cfg.InitialClusterFromName(cfg.Name)
	e, err := embed.StartEtcd(cfg)
	require.NoError(t, err)
	<-e.Server.ReadyNotify()
	return e.Close
}
