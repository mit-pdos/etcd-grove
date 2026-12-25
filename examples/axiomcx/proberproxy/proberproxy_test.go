// Package proberproxy is the Go evidence that rafthttp's prober uses the HTTP proxy of the process's environment (go1.27.3,
// etcd's rafthttp at the pin). `(*Transport).AddPeer` calls `addPeerToProber`, whose axiom (`rafthttp.addPeerToProber.implOk`)
// asked nothing of the peer's address: neither that the process uses no proxy for it, nor that it is an HTTP address. The
// prober's goroutine sends `GET http://A/raft/probing` with etcd's transport, whose Proxy is http.ProxyFromEnvironment
// (client/pkg/transport/transport.go:42). So with HTTP_PROXY=http://B it connects to B and not to A, and B's handler gets a
// request of the host A. Tests only, no Goose project. Every port is of this machine.
//
// The transport's streams dial the same address and use the proxy too: their round tripper's triple asks for `httpProtoAt` of
// the address, which has `proxyOk`. So only the path /raft/probing is counted here.
package proberproxy

import (
	"context"
	"io"
	"log"
	"net"
	"net/http"
	"os"
	"os/exec"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/soheilhy/cmux"
	"go.uber.org/zap"
	"google.golang.org/grpc"

	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/etcdserver/api/rafthttp"
	stats "go.etcd.io/etcd/server/v3/etcdserver/api/v2stats"
	"go.etcd.io/raft/v3"
	"go.etcd.io/raft/v3/raftpb"
)

type nopRaft struct{}

func (nopRaft) Process(context.Context, *raftpb.Message) error { return nil }
func (nopRaft) IsIDRemoved(uint64) bool                        { return false }
func (nopRaft) ReportUnreachable(uint64)                       {}
func (nopRaft) ReportSnapshot(uint64, raft.SnapshotStatus)     {}

// addPeer starts a member's transport and adds the peer at the address a: what etcd's NewServer does for each peer.
func addPeer(t *testing.T, a string) {
	tr := &rafthttp.Transport{
		Logger: zap.NewNop(), ID: 1, ClusterID: 1, Raft: nopRaft{}, DialTimeout: time.Second,
		URLs:        types.MustNewURLs([]string{"http://127.0.0.1:1"}),
		ServerStats: stats.NewServerStats("", "1"), LeaderStats: stats.NewLeaderStats(zap.NewNop(), "1"),
		ErrorC: make(chan error, 1),
	}
	if err := tr.Start(); err != nil {
		t.Fatal(err)
	}
	tr.AddPeer(2, []string{"http://" + a})
}

// probed is what a listener's connections and its handler saw of the prober.
type probed struct {
	mu   sync.Mutex
	raw  []string // what each read of a connection gave
	reqs []string // "Host RequestURI" of each /raft/probing request
}

func (p *probed) handler() http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if strings.HasSuffix(r.URL.Path, rafthttp.ProbingPrefix) {
			p.mu.Lock()
			p.reqs = append(p.reqs, r.Host+" "+r.RequestURI)
			p.mu.Unlock()
		}
		w.WriteHeader(http.StatusForbidden)
	})
}

func (p *probed) got() (first string, n int) {
	p.mu.Lock()
	defer p.mu.Unlock()
	if len(p.reqs) == 0 {
		return "", 0
	}
	return p.reqs[0], len(p.reqs)
}

// line is the first request line of a probe among the bytes the listener read ("" if none).
func (p *probed) line() string {
	p.mu.Lock()
	defer p.mu.Unlock()
	for _, l := range p.raw {
		l, _, _ = strings.Cut(l, "\r\n")
		if strings.HasPrefix(l, "GET ") && strings.Contains(l, rafthttp.ProbingPrefix) {
			return l
		}
	}
	return ""
}

type tapLis struct {
	net.Listener
	p *probed
}

// tapConn records what arrives, reading as much as there is (a gRPC server alone reads the preface's 24 bytes and closes).
type tapConn struct {
	net.Conn
	p    *probed
	left []byte // read from the connection, not yet given to the server
}

func (l tapLis) Accept() (net.Conn, error) {
	c, err := l.Listener.Accept()
	if err != nil {
		return nil, err
	}
	return &tapConn{Conn: c, p: l.p}, nil
}

func (c *tapConn) Read(b []byte) (int, error) {
	if len(c.left) == 0 {
		buf := make([]byte, 4096)
		n, err := c.Conn.Read(buf)
		c.p.mu.Lock()
		c.p.raw = append(c.p.raw, string(buf[:n]))
		c.p.mu.Unlock()
		if n == 0 {
			return 0, err
		}
		c.left = buf[:n]
	}
	n := copy(b, c.left)
	c.left = c.left[n:]
	return n, nil
}

// serve serves a new port of host: by net/http ("http"), by gRPC ("grpc"), or by both behind cmux ("cmux").
func serve(t *testing.T, host, kind string) (string, *probed) {
	l, err := net.Listen("tcp", host+":0")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { l.Close() })
	p := &probed{}
	tl := tapLis{l, p}
	srv := &http.Server{ErrorLog: log.New(io.Discard, "", 0), Handler: p.handler()}
	switch kind {
	case "http":
		go srv.Serve(tl)
	case "grpc":
		go grpc.NewServer().Serve(tl)
	case "cmux":
		m := cmux.New(tl)
		h1, h2 := m.Match(cmux.HTTP1()), m.Match(cmux.HTTP2())
		go srv.Serve(h1)
		go grpc.NewServer().Serve(h2)
		go m.Serve()
	}
	return l.Addr().String(), p
}

func hostIP(t *testing.T) string {
	as, err := net.InterfaceAddrs()
	if err != nil {
		t.Fatal(err)
	}
	for _, a := range as {
		if n, ok := a.(*net.IPNet); ok && !n.IP.IsLoopback() && n.IP.To4() != nil {
			return n.IP.String()
		}
	}
	t.Skip("no address but loopback")
	return ""
}

// runSelf runs one test of this binary in a child process, whose only proxy variables are env's (they are read once per process).
func runSelf(test string, env ...string) (string, error) {
	cmd := exec.Command(os.Args[0], "-test.run=^"+test+"$", "-test.v")
	for _, e := range os.Environ() {
		k := strings.ToUpper(strings.SplitN(e, "=", 2)[0])
		if !strings.Contains(k, "_PROXY") && k != "REQUEST_METHOD" {
			cmd.Env = append(cmd.Env, e)
		}
	}
	cmd.Env = append(cmd.Env, env...)
	out, err := cmd.CombinedOutput()
	return string(out), err
}

// probeTime is longer than the prober's interval, ConnReadTimeout - 1s.
var probeTime = rafthttp.ConnReadTimeout + time.Second

// TestProbe: the peer is at A, the proxy variables name B.
func TestProbe(t *testing.T) {
	if a := os.Getenv("PROBER_PEER"); a != "" {
		addPeer(t, a)
		time.Sleep(probeTime)
		return
	}
	host := hostIP(t)
	const lo = "127.0.0.1"
	for _, c := range []struct {
		name         string
		aHost, bKind string
		env          []string // PROXY stands for http://B, HOST for A's host
		atA, atB     bool
	}{
		{"no proxy variable", host, "http", nil, true, false},
		{"HTTP_PROXY, B by net/http", host, "http", []string{"HTTP_PROXY=PROXY"}, false, true},
		{"http_proxy", host, "http", []string{"http_proxy=PROXY"}, false, true},
		{"HTTP_PROXY, B by cmux", host, "cmux", []string{"HTTP_PROXY=PROXY"}, false, true},
		{"HTTP_PROXY, B by gRPC", host, "grpc", []string{"HTTP_PROXY=PROXY"}, false, true},
		{"HTTPS_PROXY only", host, "http", []string{"HTTPS_PROXY=PROXY"}, true, false},
		{"HTTP_PROXY and NO_PROXY", host, "http", []string{"HTTP_PROXY=PROXY", "NO_PROXY=HOST"}, true, false},
		{"HTTP_PROXY and REQUEST_METHOD", host, "http", []string{"HTTP_PROXY=PROXY", "REQUEST_METHOD=GET"}, false, false},
		{"HTTP_PROXY, A loopback", lo, "http", []string{"HTTP_PROXY=PROXY"}, true, false},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			a, pa := serve(t, c.aHost, "http")
			b, pb := serve(t, host, c.bKind)
			env := []string{"PROBER_PEER=" + a}
			for _, e := range c.env {
				env = append(env, strings.ReplaceAll(strings.ReplaceAll(e, "PROXY=PROXY", "PROXY=http://"+b), "proxy=PROXY", "proxy=http://"+b))
			}
			for i := range env {
				env[i] = strings.ReplaceAll(env[i], "=HOST", "="+c.aHost)
			}
			if out, err := runSelf("TestProbe", env...); err != nil {
				t.Fatal(out)
			}
			ra, na := pa.got()
			rb, nb := pb.got()
			t.Logf("A=%s B=%s: A's handler got %d probes (%q); B's handler got %d (%q), B's connections read %q", a, b, na, ra, nb, rb, pb.line())
			if (na > 0) != c.atA || (pb.line() != "") != c.atB {
				t.Error("unexpected")
			}
			if c.atB && (pb.line() != "GET http://"+a+rafthttp.ProbingPrefix+" HTTP/1.1" ||
				c.bKind != "grpc" && rb != a+" http://"+a+rafthttp.ProbingPrefix) {
				t.Error("B got another request")
			}
		})
	}
}

// TestProbeNotHTTP: with no proxy, the prober writes its GET on the peer's address whatever is served there, here gRPC.
func TestProbeNotHTTP(t *testing.T) {
	a, pa := serve(t, hostIP(t), "grpc")
	if out, err := runSelf("TestProbe", "PROBER_PEER="+a); err != nil {
		t.Fatal(out)
	}
	t.Logf("the gRPC server at A read %q", pa.line())
	if pa.line() == "" {
		t.Error("no probe")
	}
}

// TestProbeCrash: one process serves B with a handler that crashes on a request of another host, and adds the peer A. With
// HTTP_PROXY=http://B it crashes; without, it does not. This is no program with a proof, so by itself it does not refute the old
// axiom: `handlerOk` says that the request's host is the address (`R.host = a`), but no proof can read r.Host, of which `reqAt`
// (Proof/net/http/Boundary.lean) says nothing. The program that refutes it is rawMain (raw_test.go).
func TestProbeCrash(t *testing.T) {
	if a := os.Getenv("PROBER_CRASH"); a != "" {
		l, err := net.Listen("tcp", os.Getenv("PROBER_B"))
		if err != nil {
			t.Fatal(err)
		}
		go http.Serve(l, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			if r.URL.Path == rafthttp.ProbingPrefix && r.Host != l.Addr().String() {
				go panic("a request of the host " + r.Host) // (net/http recovers a panic of the handler's own goroutine)
			}
		}))
		addPeer(t, a)
		time.Sleep(probeTime)
		return
	}
	host := hostIP(t)
	a, _ := serve(t, host, "http")
	free, err := net.Listen("tcp", host+":0")
	if err != nil {
		t.Fatal(err)
	}
	b := free.Addr().String()
	free.Close()
	for _, proxy := range []bool{true, false} {
		env := []string{"PROBER_CRASH=" + a, "PROBER_B=" + b}
		if proxy {
			env = append(env, "HTTP_PROXY=http://"+b)
		}
		out, err := runSelf("TestProbeCrash", env...)
		crashed := strings.Contains(out, "panic: a request of the host "+a)
		t.Logf("HTTP_PROXY set %v: crashed %v (%v)", proxy, crashed, err)
		if crashed != proxy || (err != nil) != proxy {
			t.Errorf("unexpected:\n%s", out)
		}
	}
}
