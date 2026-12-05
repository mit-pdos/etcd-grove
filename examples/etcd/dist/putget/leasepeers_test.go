package putget

import (
	"bytes"
	"context"
	"errors"
	"math/rand/v2"
	"net"
	"net/http"
	"os"
	"path/filepath"
	"strconv"
	"syscall"
	"testing"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/robust"
)

// TestLeasePeers is the deployment evidence for the interim axiom putget.leasePeersOk_holds
// (notes/p2-serve.md §8; the premise leasePeersOk, Proof/go_etcd_io/etcd/server/v3/etcdserver/
// LeaseRead.lean): putget's member serves nothing at its peer address (etcdstart.StartServer: the
// peer URL is not served), so a POST to /leases/internal there (what a follower's TimeToLiveHTTP
// sends to the leader's peer URL), with a malformed body, gets no answer: the connection is
// refused. It runs the real deployment (TestPutGet's: the member machine, its data directories,
// Member over the deployment's addresses), sends the request from the member's machine (the only
// one that could, and with one member nothing does), and checks that the member's client address on
// the same IP accepts at the same time, so that the refusal is the peer port's, not an unreachable
// host's. It runs only with DIST_RUN set, as TestPutGet.
func TestLeasePeers(t *testing.T) {
	if os.Getenv("DIST_RUN") == "" {
		t.Skip("set DIST_RUN=1 to run (processes; namespaces need root)")
	}
	if robust.RerunTest(t, "TestLeasePeers", "10m", testing.Short(), []string{"DIST_RUN=1"}) {
		return
	}
	netns := robust.NetnsAvailable() == nil
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	n, err := robust.NewNetworkOrLocal(netns, "pl")
	if err != nil {
		t.Fatal(err)
	}
	defer n.Close()
	mm, err := n.AddMachine("member")
	if err != nil {
		t.Fatal(err)
	}
	peer, client := mm.IP+":2380", mm.IP+":2379"
	if !n.Namespaces() {
		base := 21000 + 2*rand.IntN(4000)
		peer, client = mm.IP+":"+strconv.Itoa(base), mm.IP+":"+strconv.Itoa(base+1)
	}
	work, err := os.MkdirTemp("", "putgetlease-")
	if err != nil {
		t.Fatal(err)
	}
	cfg := robust.Config{Crash: robust.CrashKill, Netns: netns, Deadline: 2 * time.Minute, SetupWait: time.Minute}
	r, err := robust.NewRun(cfg, robust.Command{Path: exe, Env: []string{"PUTGET_PROC=1"}}, n, work)
	if err != nil {
		t.Fatal(err)
	}
	defer r.Stop()
	g := r.NewGroup()
	mb, err := g.Add(Name, mm)
	if err != nil {
		t.Fatal(err)
	}
	links := []string{filepath.Join(etcdstart.DataBase, Name+".etcd"), filepath.Join(etcdstart.WALBase, Name+".etcd")}
	for j, sub := range []string{"data", "wal"} {
		if err := os.MkdirAll(filepath.Join(mb.Dir, sub), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := robust.Symlink(filepath.Join(mb.Dir, sub), links[j]); err != nil {
			t.Fatal(err)
		}
		defer os.Remove(links[j])
	}
	mb.Args = []string{"member", peer, client}
	if err := g.Start(); err != nil {
		t.Fatal(err)
	}
	up := false
	for k := 0; k < 300 && r.Err() == nil; k++ {
		if c, err := mm.Dial(client, time.Second); err == nil {
			c.Close()
			up = true
			break
		}
		time.Sleep(100 * time.Millisecond)
	}
	if !up {
		t.Fatalf("the member's client address %s never accepted (%v); its log:\n%s", client, r.Err(),
			robust.Tail(r.LogPath(Name), 40))
	}
	hc := &http.Client{Timeout: 10 * time.Second, Transport: &http.Transport{
		Proxy: nil,
		DialContext: func(_ context.Context, _, addr string) (net.Conn, error) {
			return mm.Dial(addr, 5*time.Second)
		}}}
	resp, err := hc.Post("http://"+peer+"/leases/internal", "application/protobuf",
		bytes.NewReader([]byte("not a LeaseInternalRequest")))
	if err == nil {
		resp.Body.Close()
		t.Fatalf("POST %s/leases/internal answered %s: expected no answer", peer, resp.Status)
	}
	if !errors.Is(err, syscall.ECONNREFUSED) {
		t.Fatalf("POST %s/leases/internal failed with %v: expected the connection refused", peer, err)
	}
	t.Logf("POST http://%s/leases/internal from the member's machine: %v (no answer)", peer, err)
	// the host is reachable: the client address on the same IP still accepts
	c, err := mm.Dial(client, time.Second)
	if err != nil {
		t.Fatalf("the client address %s no longer accepts: %v", client, err)
	}
	c.Close()
	t.Logf("the client address %s on the same IP accepts (netns %v)", client, n.Namespaces())
	if err := r.Err(); err != nil {
		t.Fatalf("the run failed: %v (work directory kept: %s)", err, work)
	}
	os.RemoveAll(work)
}
