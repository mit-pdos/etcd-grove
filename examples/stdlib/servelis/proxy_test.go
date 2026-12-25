package servelis

// Which gRPC clients write HTTP/2's preface first on a connection to a served port, when the environment names that port
// as the HTTPS proxy: evidence on the condition of the law "what a gRPC client writes starts with the preface".
// Each client runs in a process of its own, because net/http reads the proxy variables once.

import (
	"context"
	"io"
	"log"
	"net"
	"net/http"
	"os"
	"os/exec"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"github.com/soheilhy/cmux"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.uber.org/zap"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/health"
	healthpb "google.golang.org/grpc/health/grpc_health_v1"
)

// proxyClients are the ways our programs make a connection to addr. Each result is the RPC's error, or "no RPC".
var proxyClients = map[string]func(addr string) string{
	"NewClient":             func(a string) string { return proxyCheck(a) },
	"NewClient/WithNoProxy": func(a string) string { return proxyCheck(a, grpc.WithNoProxy()) },
	// quepaxa's setupgRPC (examples/dsverify/quepaxa/replica/src/server.go:116). No RPC is ever made.
	"Dial": func(a string) string {
		cc, err := grpc.Dial(a, grpc.WithInsecure())
		if err != nil {
			return err.Error()
		}
		time.Sleep(500 * time.Millisecond)
		cc.Close()
		return "no RPC"
	},
	"Dial/WithNoProxy": func(a string) string {
		cc, err := grpc.Dial(a, grpc.WithInsecure(), grpc.WithNoProxy())
		if err != nil {
			return err.Error()
		}
		time.Sleep(500 * time.Millisecond)
		cc.Close()
		return "no RPC"
	},
	// NewClient with no RPC: the connection stays idle.
	"NewClient/idle": func(a string) string {
		cc, err := grpc.NewClient("passthrough:///"+a, grpc.WithTransportCredentials(insecure.NewCredentials()))
		if err != nil {
			return err.Error()
		}
		time.Sleep(500 * time.Millisecond)
		cc.Close()
		return "no RPC"
	},
	// examples/etcd/dist/backup's configuration, then etcdstart.NewClients's.
	"clientv3":             func(a string) string { return proxyEtcd(a) },
	"clientv3/WithNoProxy": func(a string) string { return proxyEtcd(a, grpc.WithNoProxy()) },
}

func proxyCheck(addr string, opts ...grpc.DialOption) string {
	cc, err := grpc.NewClient("passthrough:///"+addr, append(opts, grpc.WithTransportCredentials(insecure.NewCredentials()))...)
	if err != nil {
		return err.Error()
	}
	defer cc.Close()
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Second)
	defer cancel()
	if _, err = healthpb.NewHealthClient(cc).Check(ctx, &healthpb.HealthCheckRequest{}); err != nil {
		return err.Error()
	}
	return "ok"
}

func proxyEtcd(addr string, opts ...grpc.DialOption) string {
	c, err := clientv3.New(clientv3.Config{Endpoints: []string{addr}, Logger: zap.NewNop(), DialOptions: opts})
	if err != nil {
		return err.Error()
	}
	defer c.Close()
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Second)
	defer cancel()
	if _, err = c.Get(ctx, "k"); err != nil {
		return err.Error()
	}
	return "ok"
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

// runSelf runs this test in a process with no proxy variable but env.
func runSelf(test string, env ...string) (string, error) {
	cmd := exec.Command(os.Args[0], "-test.run=^"+test+"$", "-test.v")
	for _, e := range os.Environ() {
		if !strings.Contains(strings.ToUpper(strings.SplitN(e, "=", 2)[0]), "_PROXY") {
			cmd.Env = append(cmd.Env, e)
		}
	}
	cmd.Env = append(cmd.Env, env...)
	out, err := cmd.CombinedOutput()
	return string(out), err
}

func TestProxyIsServedPort(t *testing.T) {
	if name := os.Getenv("PROXYCLIENT"); name != "" {
		t.Logf("RESULT %s", proxyClients[name](os.Getenv("PROXYTARGET")))
		return
	}
	host := hostIP(t)
	for _, c := range []struct {
		client, target, proxyVar string
		http                     bool // whether the HTTP listener gets a connection
	}{
		{"NewClient", host, "HTTPS_PROXY", true},
		{"NewClient", host, "https_proxy", true},
		{"NewClient", host, "HTTP_PROXY", false},
		{"NewClient", host, "ALL_PROXY", false},
		{"NewClient", "127.0.0.1", "HTTPS_PROXY", false},
		{"NewClient/WithNoProxy", host, "HTTPS_PROXY", false},
		{"NewClient/idle", host, "HTTPS_PROXY", false},
		{"Dial", host, "HTTPS_PROXY", true},
		{"Dial/WithNoProxy", host, "HTTPS_PROXY", false},
		{"clientv3", host, "HTTPS_PROXY", true},
		{"clientv3", "127.0.0.1", "HTTPS_PROXY", false},
		{"clientv3/WithNoProxy", host, "HTTPS_PROXY", false},
	} {
		l, err := net.Listen("tcp", "0.0.0.0:0")
		if err != nil {
			t.Fatal(err)
		}
		_, port, _ := net.SplitHostPort(l.Addr().String())
		var method atomic.Value
		method.Store("")
		m := cmux.New(l)
		srv := &http.Server{ErrorLog: log.New(io.Discard, "", 0), Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			method.Store(r.Method)
			w.WriteHeader(http.StatusForbidden)
		})}
		httpl := &countLis{Listener: m.Match(cmux.HTTP1())}
		grpcl := &countLis{Listener: m.Match(cmux.HTTP2())}
		gs := grpc.NewServer()
		healthpb.RegisterHealthServer(gs, health.NewServer())
		go srv.Serve(httpl)
		go gs.Serve(grpcl)
		go m.Serve()
		out, _ := runSelf("TestProxyIsServedPort", "PROXYCLIENT="+c.client, "PROXYTARGET="+net.JoinHostPort(c.target, port),
			c.proxyVar+"=http://"+net.JoinHostPort(host, port))
		_, res, _ := strings.Cut(out, "RESULT ")
		res, _, _ = strings.Cut(res, "\n")
		h, g := httpl.n.Load(), grpcl.n.Load()
		target := "host"
		if c.target != host {
			target = "loopback"
		}
		t.Logf("%-22s target %-8s %-11s: http listener %d (method %q), grpc listener %d; %.110s", c.client, target, c.proxyVar, h, method.Load(), g, res)
		if (h > 0) != c.http {
			t.Errorf("http listener got %d", h)
		}
		l.Close()
	}
}

// A program that crashes only because of a proxy: the client dials and makes no RPC, and the HTTP server, whose clients
// are all gRPC, has a handler that must never run. With the law and no condition on the connection it would have a proof.
func TestProxyCrash(t *testing.T) {
	if os.Getenv("PROXYCRASH") != "" {
		addr := os.Getenv("PROXYCRASH")
		l, err := net.Listen("tcp", addr)
		if err != nil {
			t.Fatal(err)
		}
		m := cmux.New(l)
		srv := &http.Server{ErrorLog: log.New(io.Discard, "", 0), Handler: http.HandlerFunc(func(http.ResponseWriter, *http.Request) {
			go panic("a request on the HTTP side")
		})}
		go srv.Serve(m.Match(cmux.HTTP1()))
		go grpc.NewServer().Serve(m.Match(cmux.HTTP2()))
		go m.Serve()
		opts := []grpc.DialOption{grpc.WithInsecure()}
		if os.Getenv("PROXYCRASH_NOPROXY") != "" {
			opts = append(opts, grpc.WithNoProxy())
		}
		if _, err := grpc.Dial(addr, opts...); err != nil {
			t.Fatal(err)
		}
		time.Sleep(time.Second)
		return
	}
	l, err := net.Listen("tcp", net.JoinHostPort(hostIP(t), "0"))
	if err != nil {
		t.Fatal(err)
	}
	addr := l.Addr().String()
	l.Close()
	const want = "panic: a request on the HTTP side"
	for _, c := range []struct {
		env   []string
		crash bool
	}{
		{[]string{"HTTPS_PROXY=http://" + addr}, true},
		{[]string{"HTTPS_PROXY=http://" + addr, "PROXYCRASH_NOPROXY=1"}, false},
		{nil, false},
	} {
		out, err := runSelf("TestProxyCrash", append(c.env, "PROXYCRASH="+addr)...)
		crash := err != nil && strings.Contains(out, want)
		t.Logf("%v: crash %v, exit %v", c.env, crash, err)
		if crash != c.crash || (!crash && err != nil) {
			t.Errorf("%s", out)
		}
	}
}
