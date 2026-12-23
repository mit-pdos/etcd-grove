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
	"net/url"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/embed"
)

// TestCloseAfterQueuedPhysicalCompact closes a server that dropped a queued
// physical compaction when it stopped. Close should return.
func TestCloseAfterQueuedPhysicalCompact(t *testing.T) {
	cfg := embed.NewConfig()
	cfg.Dir = t.TempDir()
	cfg.LogLevel = "error"
	u, err := url.Parse("http://127.0.0.1:0")
	require.NoError(t, err)
	cfg.ListenClientUrls, cfg.AdvertiseClientUrls = []url.URL{*u}, []url.URL{*u}
	cfg.ListenPeerUrls, cfg.AdvertisePeerUrls = []url.URL{*u}, []url.URL{*u}
	cfg.InitialCluster = cfg.InitialClusterFromName(cfg.Name)
	// A slow compaction, in place of a large store.
	cfg.CompactionBatchLimit, cfg.CompactionSleepInterval = 5, time.Second
	e, err := embed.StartEtcd(cfg)
	require.NoError(t, err)
	<-e.Server.ReadyNotify()

	ctx := context.Background()
	cli, err := clientv3.New(clientv3.Config{Endpoints: []string{e.Clients[0].Addr().String()}})
	require.NoError(t, err)
	defer cli.Close()
	for i := 0; i < 400; i++ {
		_, err = cli.Put(ctx, "k", "v")
		require.NoError(t, err)
	}
	// Runs for a minute; the physical one waits behind it.
	_, err = e.Server.Compact(ctx, &pb.CompactionRequest{Revision: 300})
	require.NoError(t, err)
	go cli.Compact(ctx, 350, clientv3.WithCompactPhysical())
	time.Sleep(time.Second)
	e.Server.Stop() // as a member removed from its cluster stops itself

	closed := make(chan struct{})
	go func() {
		e.Close()
		close(closed)
	}()
	select {
	case <-closed:
	case <-time.After(30 * time.Second):
		t.Fatal("Close has not returned after 30s")
	}
}
