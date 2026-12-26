package axservestop

// grpc's Stop after Serve has returned: the order of etcd's embed (serve.go:193), and the variants of the claim that are false.

import (
	"context"
	"errors"
	"fmt"
	"net"
	"net/url"
	"os"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/soheilhy/cmux"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/embed"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/health"
	healthpb "google.golang.org/grpc/health/grpc_health_v1"
)

// slow is a health server whose Check blocks until release, whatever its context says.
type slow struct {
	*health.Server
	started, running atomic.Int32
	release          chan struct{}
}

func (s *slow) Check(ctx context.Context, r *healthpb.HealthCheckRequest) (*healthpb.HealthCheckResponse, error) {
	s.started.Add(1)
	s.running.Add(1)
	defer s.running.Add(-1)
	<-s.release
	return &healthpb.HealthCheckResponse{Status: healthpb.HealthCheckResponse_SERVING}, nil
}

func must(err error) {
	if err != nil {
		panic(err)
	}
}

type run struct {
	gs    *grpc.Server
	h     *slow
	l     net.Listener
	errc  chan error // Serve's result
	conns []*grpc.ClientConn
	calls chan error
}

// start serves n blocked unary calls and n open streams, behind cmux as embed does.
func start(n int) *run {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	must(err)
	r := &run{gs: grpc.NewServer(), h: &slow{Server: health.NewServer(), release: make(chan struct{})}, l: l, errc: make(chan error, 1), calls: make(chan error, n)}
	healthpb.RegisterHealthServer(r.gs, r.h)
	m := cmux.New(l)
	gl := m.Match(cmux.HTTP2())
	go func() { r.errc <- r.gs.Serve(gl) }()
	go m.Serve()
	for i := 0; i < n; i++ {
		c, err := grpc.NewClient(l.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()))
		must(err)
		r.conns = append(r.conns, c)
		w, err := healthpb.NewHealthClient(c).Watch(context.Background(), &healthpb.HealthCheckRequest{})
		must(err)
		_, err = w.Recv()
		must(err)
		go func() {
			_, err := healthpb.NewHealthClient(c).Check(context.Background(), &healthpb.HealthCheckRequest{})
			r.calls <- err
		}()
	}
	for r.h.started.Load() < int32(n) {
		time.Sleep(time.Millisecond)
	}
	return r
}

func (r *run) end() {
	close(r.h.release)
	for _, c := range r.conns {
		c.Close()
	}
}

// The claim: Serve returned, then one Stop. Also more Stops at once (true too, not proposed).
func TestStopAfterServe(t *testing.T) {
	for i := 0; i < 200; i++ {
		r := start(3)
		r.l.Close()
		if err := <-r.errc; err == nil {
			t.Fatal("Serve returned nil")
		}
		r.gs.Stop()
		var wg sync.WaitGroup
		for j := 0; j < 4; j++ {
			wg.Add(1)
			go func() { defer wg.Done(); r.gs.Stop() }()
		}
		wg.Wait()
		r.end()
	}
}

// A Serve that fails at its first Accept, then Stop.
func TestFailedServe(t *testing.T) {
	for i := 0; i < 500; i++ {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		must(err)
		l.Close()
		gs := grpc.NewServer()
		if gs.Serve(l) == nil {
			t.Fatal("Serve returned nil")
		}
		gs.Stop()
	}
}

// Not needed on our path: Stop, or GracefulStop and then Stop, while Serve runs, or before it (Etcd.Close; a TLS error in serve).
func TestStopBesideServe(t *testing.T) {
	for i := 0; i < 200; i++ {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		must(err)
		gs := grpc.NewServer()
		errc := make(chan error, 1)
		go func() { errc <- gs.Serve(l) }()
		g := make(chan struct{})
		go func() { gs.GracefulStop(); close(g) }()
		gs.Stop()
		<-g
		if err := <-errc; err != nil && !errors.Is(err, grpc.ErrServerStopped) {
			t.Fatal(err)
		}
	}
}

// etcd itself: the client listener is closed, so serve returns an error and its deferred function calls Stop.
func TestEmbed(t *testing.T) {
	cfg := embed.NewConfig()
	cfg.Dir = t.TempDir()
	cfg.EnableGRPCGateway = false
	log := cfg.Dir + "/log"
	cfg.LogOutputs = []string{log}
	free := func() url.URL {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		must(err)
		defer l.Close()
		return url.URL{Scheme: "http", Host: l.Addr().String()}
	}
	c, p := free(), free()
	cfg.ListenClientUrls, cfg.AdvertiseClientUrls = []url.URL{c}, []url.URL{c}
	cfg.ListenPeerUrls, cfg.AdvertisePeerUrls = []url.URL{p}, []url.URL{p}
	cfg.InitialCluster = cfg.InitialClusterFromName(cfg.Name)
	e, err := embed.StartEtcd(cfg)
	must(err)
	<-e.Server.ReadyNotify()
	cl, err := clientv3.New(clientv3.Config{Endpoints: []string{c.Host}})
	must(err)
	defer cl.Close()
	_, err = cl.Put(context.Background(), "k", "v")
	must(err)
	cl.Watch(context.Background(), "k")
	e.Clients[0].Close()
	<-e.Err()
	for i := 0; ; i++ {
		b, _ := os.ReadFile(log)
		if strings.Contains(string(b), "stopped insecure grpc server due to error") {
			break
		}
		if i > 500 {
			t.Fatal("serve's deferred Stop did not return")
		}
		time.Sleep(10 * time.Millisecond)
	}
	e.Close()
}

// The variants that are false. Each program panics; the panic is recovered and printed.
func panics(t *testing.T, f func()) {
	defer func() {
		p := recover()
		if p == nil {
			t.Fatal("no panic: the variant is not refuted")
		}
		fmt.Printf("%s: panic: %v\n", t.Name(), p)
	}()
	f()
}

func TestV1HandlersEnded(t *testing.T) {
	r := start(1)
	defer r.end()
	panics(t, func() {
		r.l.Close()
		<-r.errc
		r.gs.Stop()
		if r.h.running.Load() != 0 {
			panic("claim: no handler runs once Stop has returned")
		}
	})
}

func TestV2AnyServer(t *testing.T) {
	panics(t, func() { new(grpc.Server).Stop() })
}

func TestV3ServeAgain(t *testing.T) {
	r := start(1)
	defer r.end()
	panics(t, func() {
		r.l.Close()
		<-r.errc
		r.gs.Stop()
		l, err := net.Listen("tcp", "127.0.0.1:0")
		must(err)
		go func() { time.Sleep(200 * time.Millisecond); l.Close() }()
		if err := r.gs.Serve(l); errors.Is(err, grpc.ErrServerStopped) {
			panic("claim: the server can serve again: " + err.Error())
		}
	})
}

func TestV4CallsAnswered(t *testing.T) {
	r := start(1)
	defer r.end()
	panics(t, func() {
		r.l.Close()
		<-r.errc
		r.gs.Stop()
		if err := <-r.calls; err != nil {
			panic("claim: Stop waits for the calls: " + err.Error())
		}
	})
}

func TestV5ServeErr(t *testing.T) {
	r := start(1)
	defer r.end()
	panics(t, func() {
		r.gs.Stop()
		if err := <-r.errc; err == nil {
			panic("claim: Serve returns an error")
		}
	})
}
