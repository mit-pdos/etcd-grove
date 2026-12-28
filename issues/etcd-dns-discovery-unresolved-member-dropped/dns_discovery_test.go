// Copy into server/embed of an etcd checkout and run:
//
//	go test ./embed -run '^TestDNSDiscoveryUnresolvedMember$' -count=1 -v
package embed_test

import (
	"context"
	"fmt"
	"net"
	"net/url"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"github.com/stretchr/testify/require"
	"golang.org/x/net/dns/dnsmessage"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/embed"
)

// serveDNS answers for the domain "etcd.test": the SRV records of three members, and their
// addresses, all 127.0.0.1. While unresolved is set, only m0 has an address: the query for another
// member's name fails (SERVFAIL).
func serveDNS(t *testing.T, ports []uint16, unresolved *atomic.Bool) string {
	pc, err := net.ListenPacket("udp", "127.0.0.1:0")
	require.NoError(t, err)
	t.Cleanup(func() { pc.Close() })
	go func() {
		buf := make([]byte, 4096)
		for {
			n, from, err := pc.ReadFrom(buf)
			if err != nil {
				return
			}
			var req dnsmessage.Message
			if req.Unpack(buf[:n]) != nil || len(req.Questions) != 1 {
				continue
			}
			q := req.Questions[0]
			name := q.Name.String()
			resp := dnsmessage.Message{
				Header:    dnsmessage.Header{ID: req.ID, Response: true, Authoritative: true, RecursionAvailable: true},
				Questions: req.Questions,
			}
			add := func(b dnsmessage.ResourceBody) {
				resp.Answers = append(resp.Answers, dnsmessage.Resource{
					Header: dnsmessage.ResourceHeader{Name: q.Name, Type: q.Type, Class: q.Class, TTL: 1}, Body: b,
				})
			}
			member := strings.HasSuffix(name, ".etcd.test.") && strings.HasPrefix(name, "m")
			switch {
			case q.Type == dnsmessage.TypeSRV && name == "_etcd-server._tcp.etcd.test.":
				for i, p := range ports {
					add(&dnsmessage.SRVResource{Port: p, Target: dnsmessage.MustNewName(fmt.Sprintf("m%d.etcd.test.", i))})
				}
			case member && unresolved.Load() && !strings.HasPrefix(name, "m0."):
				resp.RCode = dnsmessage.RCodeServerFailure
			case member && q.Type == dnsmessage.TypeA:
				add(&dnsmessage.AResource{A: [4]byte{127, 0, 0, 1}})
			case member:
			default:
				resp.RCode = dnsmessage.RCodeNameError
			}
			if out, err := resp.Pack(); err == nil {
				pc.WriteTo(out, from)
			}
		}
	}()
	return pc.LocalAddr().String()
}

func freePort(t *testing.T) uint16 {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	require.NoError(t, err)
	defer l.Close()
	return uint16(l.Addr().(*net.TCPAddr).Port)
}

// TestDNSDiscoveryUnresolvedMember starts the three members of one cluster with --discovery-srv.
// DNS always answers with the three SRV records; when the first member starts, the names of the
// other two do not resolve. That member must not serve requests on its own.
func TestDNSDiscoveryUnresolvedMember(t *testing.T) {
	ports := []uint16{freePort(t), freePort(t), freePort(t)}
	var unresolved atomic.Bool
	dns := serveDNS(t, ports, &unresolved)
	old := *net.DefaultResolver
	net.DefaultResolver.PreferGo = true
	net.DefaultResolver.Dial = func(ctx context.Context, _, _ string) (net.Conn, error) {
		return (&net.Dialer{}).DialContext(ctx, "udp", dns)
	}
	defer func() { net.DefaultResolver.PreferGo, net.DefaultResolver.Dial = old.PreferGo, old.Dial }()

	start := func(i int) (*embed.Etcd, string, error) {
		cfg := embed.NewConfig()
		cfg.Name = fmt.Sprintf("member%d", i)
		cfg.Dir = t.TempDir()
		cfg.LogLevel = "error"
		cfg.InitialCluster = ""
		cfg.DNSCluster = "etcd.test"
		client := url.URL{Scheme: "http", Host: fmt.Sprintf("127.0.0.1:%d", freePort(t))}
		cfg.ListenClientUrls, cfg.AdvertiseClientUrls = []url.URL{client}, []url.URL{client}
		cfg.ListenPeerUrls = []url.URL{{Scheme: "http", Host: fmt.Sprintf("127.0.0.1:%d", ports[i])}}
		cfg.AdvertisePeerUrls = []url.URL{{Scheme: "http", Host: fmt.Sprintf("m%d.etcd.test:%d", i, ports[i])}}
		e, err := embed.StartEtcd(cfg)
		return e, client.String(), err
	}
	put := func(endpoint, val string) error {
		cli, err := clientv3.New(clientv3.Config{Endpoints: []string{endpoint}})
		require.NoError(t, err)
		defer cli.Close()
		ctx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
		defer cancel()
		_, err = cli.Put(ctx, "k", val)
		return err
	}

	unresolved.Store(true)
	e0, ep0, err := start(0)
	if err != nil {
		t.Logf("member0 did not start: %v", err)
		return
	}
	defer e0.Close()
	err0 := put(ep0, "from member0")

	unresolved.Store(false)
	e1, ep1, err := start(1)
	require.NoError(t, err)
	defer e1.Close()
	e2, _, err := start(2)
	require.NoError(t, err)
	defer e2.Close()
	<-e1.Server.ReadyNotify()
	err1 := put(ep1, "from member1")

	t.Logf("member0: cluster %s, %d member(s), put: %v", e0.Server.Cluster().ID(), len(e0.Server.Cluster().Members()), err0)
	t.Logf("member1: cluster %s, %d member(s), put: %v", e1.Server.Cluster().ID(), len(e1.Server.Cluster().Members()), err1)
	if err0 == nil && err1 == nil {
		cli, err := clientv3.New(clientv3.Config{Endpoints: []string{ep0}})
		require.NoError(t, err)
		defer cli.Close()
		resp, err := cli.Get(t.Context(), "k")
		require.NoError(t, err)
		require.Equalf(t, "from member1", string(resp.Kvs[0].Value), "two clusters: member0 does not see the later put acknowledged by member1")
	}
}
