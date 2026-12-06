package putgetk

import (
	"bytes"
	"context"
	"fmt"
	"io"
	"math/rand/v2"
	"net"
	"net/http"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/robust"
)

// TestLeasePeers is the deployment evidence for the interim axiom putgetk.leasePeersOk_holds
// (notes/p2-serve.md §8; the premise leasePeersOk, Proof/go_etcd_io/etcd/server/v3/etcdserver/
// LeaseRead.lean): every putgetk member serves only the raft handler at its peer address
// (etcdstart.StartMember: http.Serve(l, s.RaftHandler())), so a POST to /leases/internal there (what a
// follower's TimeToLiveHTTP sends to the leader's peer URL), with a malformed body, gets 404, never
// 200. It runs the real deployment (TestPutGetK's: k = 3 member machines with random valid ports,
// their data directories, Member over the deployment's lists), and from each member's machine
// sends the request to every member's peer address (a follower may ask any member it takes for the
// leader). To check the request reaches the member's peer listener (not some other listener), it
// also asks GET /raft/probing at the same address, which the raft handler answers 200
// (rafthttp's probing handler). It runs only with DIST_RUN set, as TestPutGetK.
func TestLeasePeers(t *testing.T) {
	if os.Getenv("DIST_RUN") == "" {
		t.Skip("set DIST_RUN=1 to run (processes; namespaces need root)")
	}
	if robust.RerunTest(t, "TestLeasePeers", "10m", testing.Short(), []string{"DIST_RUN=1"}) {
		return
	}
	netns := robust.NetnsAvailable() == nil
	const k = 3
	rng := rand.New(rand.NewPCG(uint64(time.Now().UnixNano()), 7))
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	n, err := robust.NewNetworkOrLocal(netns, "pl")
	if err != nil {
		t.Fatal(err)
	}
	defer n.Close()
	var mms []*robust.Machine
	var ips []string
	for j := 0; j < k; j++ {
		m, err := n.AddMachine(fmt.Sprintf("member-%d", j))
		if err != nil {
			t.Fatal(err)
		}
		mms = append(mms, m)
		ips = append(ips, m.IP)
	}
	var peers, clients []string
	for tries := 0; ; tries++ {
		peers, clients = randConfig(rng, k, ips)
		if Valid(peers, clients) {
			break
		}
		if tries > 100 {
			t.Fatal("no Valid configuration found")
		}
	}
	work, err := os.MkdirTemp("", "putgetklease-")
	if err != nil {
		t.Fatal(err)
	}
	cfg := robust.Config{Crash: robust.CrashKill, Netns: netns, Deadline: 2 * time.Minute, SetupWait: time.Minute}
	r, err := robust.NewRun(cfg, robust.Command{Path: exe, Env: []string{"PUTGETK_PROC=1"}}, n, work)
	if err != nil {
		t.Fatal(err)
	}
	defer r.Stop()
	g := r.NewGroup()
	for j, m := range mms {
		mb, err := g.Add(Name(uint64(j)), m)
		if err != nil {
			t.Fatal(err)
		}
		name := Name(uint64(j)) + ".etcd"
		links := []string{filepath.Join(etcdstart.DataBase, name), filepath.Join(etcdstart.WALBase, name)}
		for l, sub := range []string{"data", "wal"} {
			if err := os.MkdirAll(filepath.Join(mb.Dir, sub), 0o755); err != nil {
				t.Fatal(err)
			}
			if err := robust.Symlink(filepath.Join(mb.Dir, sub), links[l]); err != nil {
				t.Fatal(err)
			}
			defer os.Remove(links[l])
		}
		mb.Args = []string{"member", strconv.Itoa(j), strings.Join(peers, ","), strings.Join(clients, ",")}
	}
	if err := g.Start(); err != nil {
		t.Fatal(err)
	}
	for j, c := range clients {
		up := false
		for w := 0; w < 300 && r.Err() == nil; w++ {
			if conn, err := mms[0].Dial(c, time.Second); err == nil {
				conn.Close()
				up = true
				break
			}
			time.Sleep(100 * time.Millisecond)
		}
		if !up {
			t.Fatalf("member %d's client address %s never accepted (%v); its log:\n%s", j, c, r.Err(),
				robust.Tail(r.LogPath(Name(uint64(j))), 40))
		}
	}
	for from, m := range mms {
		hc := &http.Client{Timeout: 10 * time.Second, Transport: &http.Transport{
			Proxy: nil,
			DialContext: func(_ context.Context, _, addr string) (net.Conn, error) {
				return m.Dial(addr, 5*time.Second)
			}}}
		for to, p := range peers {
			resp, err := hc.Post("http://"+p+"/leases/internal", "application/protobuf",
				bytes.NewReader([]byte("not a LeaseInternalRequest")))
			if err != nil {
				t.Fatalf("member %d -> member %d: POST %s/leases/internal: %v", from, to, p, err)
			}
			body, _ := io.ReadAll(resp.Body)
			resp.Body.Close()
			if resp.StatusCode != http.StatusNotFound {
				t.Fatalf("member %d -> member %d: POST %s/leases/internal answered %s %q: expected 404",
					from, to, p, resp.Status, body)
			}
			pr, err := hc.Get("http://" + p + "/raft/probing")
			if err != nil {
				t.Fatalf("member %d -> member %d: GET %s/raft/probing: %v", from, to, p, err)
			}
			pr.Body.Close()
			if pr.StatusCode != http.StatusOK {
				t.Fatalf("member %d -> member %d: GET %s/raft/probing answered %s: expected the raft handler's 200",
					from, to, p, pr.Status)
			}
			t.Logf("member %d -> member %d (%s): POST /leases/internal %s %q; GET /raft/probing %s",
				from, to, p, resp.Status, strings.TrimSpace(string(body)), pr.Status)
		}
	}
	if err := r.Err(); err != nil {
		t.Fatalf("the run failed: %v (work directory kept: %s)", err, work)
	}
	os.RemoveAll(work)
}
