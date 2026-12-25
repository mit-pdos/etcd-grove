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
	"testing"

	"github.com/stretchr/testify/require"
)

// TestStartEtcdFailedPeerListenerClosesOthers starts etcd with two peer URLs, the second in use.
// StartEtcd fails, and must have released the first.
func TestStartEtcdFailedPeerListenerClosesOthers(t *testing.T) {
	busy, err := net.Listen("tcp", "127.0.0.1:0")
	require.NoError(t, err)
	defer busy.Close()

	free, err := net.Listen("tcp", "127.0.0.1:0")
	require.NoError(t, err)
	first := free.Addr().String()
	require.NoError(t, free.Close())

	cfg := NewConfig()
	cfg.Dir = t.TempDir()
	cfg.LogLevel = "error"
	cfg.ListenClientUrls = []url.URL{{Scheme: "http", Host: "127.0.0.1:0"}}
	cfg.ListenPeerUrls = []url.URL{{Scheme: "http", Host: first}, {Scheme: "http", Host: busy.Addr().String()}}

	_, err = StartEtcd(cfg)
	require.ErrorContains(t, err, "address already in use")

	l, err := net.Listen("tcp", first)
	require.NoErrorf(t, err, "StartEtcd returned an error, but still listens on %s", first)
	l.Close()
}
