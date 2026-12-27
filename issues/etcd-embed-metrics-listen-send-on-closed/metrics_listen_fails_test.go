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

package embed

import (
	"net"
	"net/url"
	"os"
	"testing"

	"github.com/stretchr/testify/require"
)

// TestStartEtcdMetricsListenFails starts etcd with metrics URLs of which the last is in use. StartEtcd must return
// the error, and the process must survive.
//
// The failure is a race: the member must become ready just before the listener fails. The test looks for that
// moment without changing etcd: short ticks, so that the member is ready some tens of milliseconds after its start,
// and a varying number of metrics URLs that can be listened on, each a few tens of microseconds, before the one that cannot.
func TestStartEtcdMetricsListenFails(t *testing.T) {
	busy, err := net.Listen("tcp", "127.0.0.1:0")
	require.NoError(t, err)
	defer busy.Close()

	for i := 0; i < 100; i++ {
		cfg := NewConfig()
		cfg.Dir = t.TempDir()
		cfg.LogLevel = "error"
		cfg.TickMs, cfg.ElectionMs = 10, 50
		cfg.ListenClientUrls = []url.URL{{Scheme: "http", Host: "127.0.0.1:0"}}
		cfg.ListenPeerUrls = []url.URL{{Scheme: "http", Host: "127.0.0.1:0"}}
		for n := 0; n < 20*(i%25); n++ {
			cfg.ListenMetricsUrls = append(cfg.ListenMetricsUrls, url.URL{Scheme: "http", Host: "127.0.0.1:0"})
		}
		cfg.ListenMetricsUrls = append(cfg.ListenMetricsUrls, url.URL{Scheme: "http", Host: busy.Addr().String()})

		t.Logf("attempt %d, %d metrics URLs", i, len(cfg.ListenMetricsUrls))
		_, err = StartEtcd(cfg)
		require.ErrorContains(t, err, "address already in use")
		require.NoError(t, os.RemoveAll(cfg.Dir))
	}
}
