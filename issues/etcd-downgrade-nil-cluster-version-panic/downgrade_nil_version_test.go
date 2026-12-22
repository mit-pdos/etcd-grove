// Copyright 2026 The etcd Authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

package embed_test

import (
	"context"
	"fmt"
	"net"
	"net/url"
	"strings"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/embed"
)

// TestDowngradeCancelBeforeClusterVersion ensures that a member of a new
// cluster survives a downgrade cancellation that arrives before the cluster
// version is set. One of the three members accepts connections and never
// answers, so the leader is still asking it for its version.
func TestDowngradeCancelBeforeClusterVersion(t *testing.T) {
	var lns []net.Listener
	var urls []url.URL
	for i := 0; i < 5; i++ {
		ln, err := net.Listen("tcp", "127.0.0.1:0")
		require.NoError(t, err)
		lns = append(lns, ln)
		urls = append(urls, url.URL{Scheme: "http", Host: ln.Addr().String()})
	}
	defer lns[4].Close() // the silent member's peer address

	var peers []string
	for i, u := range []url.URL{urls[0], urls[1], urls[4]} {
		peers = append(peers, fmt.Sprintf("m%d=%s", i, u.String()))
	}
	var etcds []*embed.Etcd
	for i := 0; i < 2; i++ {
		lns[i].Close()
		lns[i+2].Close()
		cfg := embed.NewConfig()
		cfg.Name = fmt.Sprintf("m%d", i)
		cfg.Dir = t.TempDir()
		cfg.LogOutputs = []string{"/dev/null"}
		cfg.ListenPeerUrls, cfg.AdvertisePeerUrls = []url.URL{urls[i]}, []url.URL{urls[i]}
		cfg.ListenClientUrls, cfg.AdvertiseClientUrls = []url.URL{urls[i+2]}, []url.URL{urls[i+2]}
		cfg.InitialCluster = strings.Join(peers, ",")
		e, err := embed.StartEtcd(cfg)
		require.NoError(t, err)
		defer e.Close()
		etcds = append(etcds, e)
	}
	<-etcds[0].Server.ReadyNotify()

	cli, err := clientv3.New(clientv3.Config{Endpoints: []string{urls[2].Host}, DialTimeout: 5 * time.Second})
	require.NoError(t, err)
	defer cli.Close()
	ctx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
	defer cancel()
	_, err = cli.Downgrade(ctx, clientv3.DowngradeCancel, "")
	t.Logf("cancel: %v", err)
	_, err = cli.Status(ctx, urls[2].Host)
	require.NoError(t, err)
}
