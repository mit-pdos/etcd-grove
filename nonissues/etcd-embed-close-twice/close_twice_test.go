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
	"net/url"
	"testing"

	"github.com/stretchr/testify/require"
)

// TestEtcdCloseTwice closes a running etcd twice.
func TestEtcdCloseTwice(t *testing.T) {
	cfg := NewConfig()
	cfg.Dir = t.TempDir()
	cfg.LogLevel = "error"
	cfg.ListenClientUrls = []url.URL{{Scheme: "http", Host: "127.0.0.1:0"}}
	cfg.ListenPeerUrls = []url.URL{{Scheme: "http", Host: "127.0.0.1:0"}}

	e, err := StartEtcd(cfg)
	require.NoError(t, err)
	<-e.Server.ReadyNotify()

	e.Close()
	require.NotPanics(t, e.Close)
}
