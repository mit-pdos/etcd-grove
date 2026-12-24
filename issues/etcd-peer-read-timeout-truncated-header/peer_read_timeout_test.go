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

//go:build !cluster_proxy

package embed_test

import (
	"bytes"
	"context"
	"fmt"
	"net"
	"net/url"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/embed"
)

// TestLeaseKeepAlivePeerRequestStall runs three members with the default configuration, whose peer
// traffic goes through a TCP proxy. The proxy delivers every byte unchanged and in order, but once
// holds the rest of a follower's lease renewal back for 5.5s, a little longer than the 5s read
// timeout of the peer listener. The keep-alive may be slow or fail, but must not report that the
// lease, which has minutes to live, does not exist.
func TestLeaseKeepAlivePeerRequestStall(t *testing.T) {
	const members = 3
	var stall, stalled atomic.Bool

	listen := make([]url.URL, members)
	advertise := make([]url.URL, members)
	initial := make([]string, members)
	for i := range members {
		listen[i] = url.URL{Scheme: "http", Host: freeAddr(t)}
		advertise[i] = url.URL{Scheme: "http", Host: stallProxy(t, listen[i].Host, &stall, &stalled)}
		initial[i] = fmt.Sprintf("m%d=%s", i, advertise[i].String())
	}

	etcds := make([]*embed.Etcd, members)
	for i := range members {
		cfg := embed.NewConfig()
		cfg.Name = fmt.Sprintf("m%d", i)
		cfg.Dir = t.TempDir()
		cfg.LogLevel = "error"
		cfg.ListenPeerUrls = []url.URL{listen[i]}
		cfg.AdvertisePeerUrls = []url.URL{advertise[i]}
		client := url.URL{Scheme: "http", Host: freeAddr(t)}
		cfg.ListenClientUrls = []url.URL{client}
		cfg.AdvertiseClientUrls = []url.URL{client}
		cfg.InitialCluster = strings.Join(initial, ",")
		e, err := embed.StartEtcd(cfg)
		require.NoError(t, err)
		t.Cleanup(e.Close)
		etcds[i] = e
	}
	for _, e := range etcds {
		select {
		case <-e.Server.ReadyNotify():
		case <-time.After(30 * time.Second):
			t.Fatal("member not ready")
		}
	}

	follower := etcds[0]
	if follower.Server.Leader() == follower.Server.MemberID() {
		follower = etcds[1]
	}
	cli, err := clientv3.New(clientv3.Config{Endpoints: []string{follower.Config().ListenClientUrls[0].Host}})
	require.NoError(t, err)
	defer cli.Close()

	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()
	lease, err := cli.Grant(ctx, 600)
	require.NoError(t, err)
	_, err = cli.KeepAliveOnce(ctx, lease.ID)
	require.NoError(t, err)

	stall.Store(true)
	_, kaErr := cli.KeepAliveOnce(ctx, lease.ID)
	require.Truef(t, stalled.Load(), "no lease renewal went through the proxy")

	ttl, err := cli.TimeToLive(ctx, lease.ID)
	require.NoError(t, err)
	require.Positive(t, ttl.TTL)
	require.NotErrorIsf(t, kaErr, rpctypes.ErrLeaseNotFound, "the lease has %ds to live", ttl.TTL)
}

func freeAddr(t *testing.T) string {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	require.NoError(t, err)
	defer l.Close()
	return l.Addr().String()
}

// stallProxy forwards TCP connections to backend and returns its address. When stall is set, the
// next lease renewal is delivered up to the end of its User-Agent value, and the rest 5.5s later.
func stallProxy(t *testing.T, backend string, stall, stalled *atomic.Bool) string {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	require.NoError(t, err)
	t.Cleanup(func() { l.Close() })

	forward := func(dst, src net.Conn) {
		defer dst.Close()
		defer src.Close()
		buf := make([]byte, 64*1024)
		for {
			n, rerr := src.Read(buf)
			b := buf[:n]
			if bytes.HasPrefix(b, []byte("POST /leases ")) && stall.CompareAndSwap(true, false) {
				cut := bytes.Index(b, []byte("User-Agent: "))
				cut += bytes.Index(b[cut:], []byte("\r\n"))
				if _, err := dst.Write(b[:cut]); err != nil {
					return
				}
				b = b[cut:]
				stalled.Store(true)
				time.Sleep(5500 * time.Millisecond)
			}
			if _, err := dst.Write(b); err != nil || rerr != nil {
				return
			}
		}
	}
	go func() {
		for {
			c, err := l.Accept()
			if err != nil {
				return
			}
			s, err := net.Dial("tcp", backend)
			if err != nil {
				c.Close()
				continue
			}
			go forward(s, c)
			go forward(c, s)
		}
	}()
	return l.Addr().String()
}
