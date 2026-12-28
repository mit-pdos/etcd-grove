package client

import (
	"context"
	"fmt"
	"math/rand/v2"
	"net"
	"net/http"
	"os"
	"slices"
	"sync/atomic"
	"testing"
	"time"

	"go.uber.org/zap"

	"go.etcd.io/etcd/client/pkg/v3/transport"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/etcdserver/api/etcdhttp"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/walarea"
)

// serveHTTP serves h on a listener of its own until the test ends and returns its address.
func serveHTTP(t *testing.T, h http.Handler) string {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	s := &http.Server{Handler: h}
	go s.Serve(l)
	t.Cleanup(func() { s.Close() })
	return l.Addr().String()
}

// TestStops: a 503 is allowed only of a member whose program can stop: StopAfter set, with auth off or on.
func TestStops(t *testing.T) {
	d := deployment.Deployment{Members: []deployment.Member{{StopAfter: 1}, {}, {StopAfter: -1}}}
	if s := d.Stops(); !slices.Equal(s, []bool{true, false, false}) {
		t.Errorf("Stops %v", s)
	}
	d.Cfg.Auth = true
	if s := d.Stops(); !slices.Equal(s, []bool{true, false, false}) {
		t.Errorf("Stops with auth %v", s)
	}
}

// TestHealthThreeMembers: the health workload against three in-process members serving etcd's health
// endpoints: it is checked and both of its checks ran. Then its checks are not vacuous, with the third member
// cut from the others and so behind a write they acknowledged: its real quorum checks are unhealthy, so
// freshCheck passes without comparing, and its real local checks stay healthy; but behind an endpoint that
// wrongly answers healthy, freshCheck panics; and localCheck panics on an endpoint that answers unhealthy.
func TestHealthThreeMembers(t *testing.T) {
	for _, k := range []string{"HTTP_PROXY", "http_proxy", "HTTPS_PROXY", "https_proxy"} {
		t.Setenv(k, "")
	}
	pfx := fmt.Sprintf("health%d", os.Getpid()%100000)
	base := uint64(24000 + 10*rand.IntN(700))
	ms := etcdstart.Members(pfx, 3, base, base+3)
	walarea.ResetMembers(t, ms)
	t.Cleanup(func() {
		for _, m := range ms {
			os.RemoveAll(walarea.Area(m.Name))
			os.RemoveAll(walarea.DataDir(m.Name))
		}
	})
	srvs, err := etcdstart.StartMembers(ms, pfx, etcdstart.NoSnapCount, etcdstart.NoSnapCatchUp, zap.NewNop())
	if err != nil {
		t.Fatal(err)
	}
	var eps, heps []string
	for i, m := range ms {
		defer srvs[i].Stop()
		if err := etcdstart.Serve(srvs[i], m.Client); err != nil {
			t.Fatal(err)
		}
		mux := http.NewServeMux()
		etcdhttp.HandleHealth(zap.NewNop(), mux, srvs[i])
		eps = append(eps, m.Client)
		heps = append(heps, serveHTTP(t, mux))
	}
	if !AwaitCluster(eps) {
		t.Fatal("the cluster never served a read")
	}
	writer, err := newClient(eps[:1])
	if err != nil {
		t.Fatal(err)
	}
	defer writer.Close()
	put := func() {
		ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
		defer cancel()
		if _, err := writer.Put(ctx, "x", "y"); err != nil {
			t.Fatal(err)
		}
	}
	stop, done := make(chan struct{}), make(chan struct{})
	go func() {
		defer close(done)
		for {
			select {
			case <-stop:
				return
			default:
				ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
				writer.Put(ctx, "x", "y")
				cancel()
			}
		}
	}()
	r := RunHealth(eps, heps, make([]bool, len(eps)), 2, 200)
	close(stop)
	<-done
	var fresh, local int
	fmt.Sscanf(r.Note, "fresh after healthy %d, local checks %d", &fresh, &local)
	t.Logf("health: %v", r)
	if !r.Checked || fresh == 0 || local == 0 {
		t.Fatalf("not checked, or a check that never ran: %v", r)
	}

	// cut the third member off both ways, then write
	for i := 0; i < 2; i++ {
		srvs[i].CutPeer(srvs[2].MemberID())
		srvs[2].CutPeer(srvs[i].MemberID())
	}
	time.Sleep(3 * time.Second) // the first two members have a leader again
	put()
	member, err := newClient(eps[2:])
	if err != nil {
		t.Fatal(err)
	}
	defer member.Close()
	tr, err := transport.NewTimeoutTransport(transport.TLSInfo{}, time.Second, etcdstart.RequestTimeout*2, etcdstart.RequestTimeout*2)
	if err != nil {
		t.Fatal(err)
	}
	cnt := &healthCount{}
	for k := 0; k < healthPaths; k++ {
		if k < healthFreshPaths {
			if st, ok := healthGet(tr, heps[2], healthPath(k)); ok && st != http.StatusServiceUnavailable {
				t.Errorf("the cut member answered %d to %s", st, healthPath(k))
			}
			freshCheck(writer, member, heps[2], healthPath(k), tr, cnt)
		} else {
			localCheck(heps[2], healthPath(k), false, tr, cnt)
		}
	}
	if cnt.fresh != 0 || cnt.local != healthPaths-healthFreshPaths {
		t.Errorf("at the cut member: %d quorum checks healthy, %d local checks answered", cnt.fresh, cnt.local)
	}
	healthy := serveHTTP(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { fmt.Fprint(w, "ok\n") }))
	if !panics(func() { freshCheck(writer, member, healthy, "/readyz", tr, cnt) }) {
		t.Error("freshCheck did not panic on a stale member that answered healthy")
	}
	unhealthy := serveHTTP(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		http.Error(w, "[-]serializable_read failed", http.StatusServiceUnavailable)
	}))
	if !panics(func() { localCheck(unhealthy, "/livez", false, tr, cnt) }) {
		t.Error("localCheck did not panic on an unhealthy answer")
	}

	// at a member that may stop, a 503 is allowed to the endpoints that read the store and to no other
	var asked atomic.Value
	stopped := serveHTTP(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		asked.Store(r.URL.Path)
		http.Error(w, "failed", http.StatusServiceUnavailable)
	}))
	panicked := map[string]bool{} // by the path asked
	for n := 0; n < 300; n++ {
		p := panics(func() { healthRound([]*clientv3.Client{writer}, []string{stopped}, []bool{true}, tr, cnt) })
		panicked[asked.Load().(string)] = p
	}
	for k := 0; k < healthPaths; k++ {
		path := healthPath(k)
		p, ok := panicked[path]
		if want := path == "/readyz/data_corruption" || path == "/readyz/non_learner"; !ok || p != want {
			t.Errorf("a 503 to %s at a member that may stop: asked %v, panicked %v, expected %v", path, ok, p, want)
		}
	}
}
