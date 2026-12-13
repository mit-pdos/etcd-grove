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

package etcdserver_test

import (
	"context"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/etcdserver"
	"go.etcd.io/etcd/server/v3/etcdserver/api/etcdhttp"
	"go.etcd.io/etcd/server/v3/etcdserver/api/v3rpc"
)

// serveGRPC serves the restarted server's v3 gRPC API (the real interceptors and services) and
// returns a client of it.
func serveGRPC(t *testing.T, s *etcdserver.EtcdServer) *clientv3.Client {
	ln, err := net.Listen("tcp", "127.0.0.1:0")
	require.NoError(t, err)
	gs := v3rpc.Server(s, nil, nil)
	go gs.Serve(ln)
	t.Cleanup(gs.Stop)
	cli, err := clientv3.New(clientv3.Config{Endpoints: []string{ln.Addr().String()}, DialTimeout: 2 * time.Second})
	require.NoError(t, err)
	t.Cleanup(func() { cli.Close() })
	return cli
}

// TestRestartLocalLastWindowStatus: the Maintenance Status RPC in the window (it reads IsLearner
// without the interceptors' IsMemberExist guard).
func TestRestartLocalLastWindowStatus(t *testing.T) {
	etcdserver.RunLocalLastRestart(t, func(t *testing.T, w etcdserver.LocalLastWindow) {
		cli := serveGRPC(t, w.Srv)
		ctx, cancel := context.WithTimeout(context.Background(), 3*time.Second)
		defer cancel()
		st, err := cli.Status(ctx, cli.Endpoints()[0])
		t.Logf("window: Status: resp=%v err=%v", st, err)
		require.NoError(t, err)
		require.False(t, st.IsLearner)
	})
}

// TestRestartLocalLastWindowKV: serializable Get and MemberList in the window, over gRPC.
func TestRestartLocalLastWindowKV(t *testing.T) {
	etcdserver.RunLocalLastRestart(t, func(t *testing.T, w etcdserver.LocalLastWindow) {
		cli := serveGRPC(t, w.Srv)
		ctx, cancel := context.WithTimeout(context.Background(), 3*time.Second)
		defer cancel()
		g, err := cli.Get(ctx, "foo", clientv3.WithSerializable())
		t.Logf("window: serializable Get: resp=%v err=%v", g, err)
		require.NoError(t, err)
		ml, err := cli.MemberList(ctx, clientv3.WithSerializable())
		require.NoError(t, err)
		var mids []string
		for _, m := range ml.Members {
			mids = append(mids, etcdserverID(m.ID))
		}
		t.Logf("window: serializable MemberList: header member %x, members %v", ml.Header.MemberId, mids)
		require.Len(t, ml.Members, 1, "the applied prefix: the local member is not listed yet")
		ctx2, cancel2 := context.WithTimeout(context.Background(), 500*time.Millisecond)
		defer cancel2()
		_, err = cli.Get(ctx2, "foo")
		t.Logf("window: linearizable Get: err=%v", err)
		require.Error(t, err)
	})
}

func etcdserverID(id uint64) string { return fmt.Sprintf("%x", id) }

// TestRestartLocalLastWindowHealth: /readyz (whose non_learner check calls IsLearner unguarded),
// /livez and /health in the window.
func TestRestartLocalLastWindowHealth(t *testing.T) {
	etcdserver.RunLocalLastRestart(t, func(t *testing.T, w etcdserver.LocalLastWindow) {
		mux := http.NewServeMux()
		etcdhttp.HandleHealth(w.Srv.Logger(), mux, w.Srv)
		hs := httptest.NewServer(mux)
		defer hs.Close()
		for _, p := range []string{"/readyz?verbose", "/livez?verbose", "/health?serializable=true"} {
			resp, err := http.Get(hs.URL + p)
			if err != nil {
				t.Logf("window: GET %s: err=%v", p, err)
				t.Errorf("GET %s failed: %v", p, err)
				continue
			}
			body, _ := io.ReadAll(resp.Body)
			resp.Body.Close()
			t.Logf("window: GET %s: %d %q", p, resp.StatusCode, body)
		}
	})
}
