package dist

import (
	"context"
	"encoding/json"
	"fmt"
	"io"
	"math/rand/v2"
	"net"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/etcdserver/api/v3discovery"
	"google.golang.org/grpc"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/client"
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/server"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/robust"
)

// withDiscovery is d with a discovery service of k members at the addresses addr(i).
func withDiscovery(d Deployment, tag string, k int, addr func(i int) (peer, client string)) (Deployment, error) {
	for i := 0; i < k; i++ {
		p, c := addr(i)
		d.Discovery = append(d.Discovery, Member{Name: fmt.Sprintf("%s-disc-%d", tag, i), Peer: p, Client: c})
	}
	for n := 0; n < 1000; n++ {
		d.DiscoveryToken = fmt.Sprintf("%s-disc-%d", tag, n)
		if deployment.IdsOk(d.DiscoveryService()) {
			break
		}
	}
	return d, WellFormed(d)
}

func TestWellFormedDiscovery(t *testing.T) {
	addr := func(base int) func(int) (string, string) {
		return func(i int) (string, string) {
			return fmt.Sprintf("10.%d.%d.1:2380", base, i+1), fmt.Sprintf("10.%d.%d.1:2379", base, i+1)
		}
	}
	ws := []Workload{{Kind: deployment.KV, Clients: 2, Ops: 5}}
	plain, err := RandomDeployment("wf", 3, addr(77), ws, testNodes(ws))
	if err != nil {
		t.Fatal(err)
	}
	good, err := withDiscovery(plain, "wf", 3, addr(79))
	if err != nil {
		t.Fatalf("%v: %v", good, err)
	}
	for name, f := range map[string]func(d *Deployment){
		"no discovery token":           func(d *Deployment) { d.DiscoveryToken = "" },
		"a token that is a path":       func(d *Deployment) { d.Token = "a/../b" },
		"a member's peer address":      func(d *Deployment) { d.Discovery[1].Peer = d.Members[0].Peer },
		"a member's client address":    func(d *Deployment) { d.Discovery[1].Client = d.Members[2].Client },
		"a member's health address":    func(d *Deployment) { d.Discovery[1].Health = d.Members[0].Health },
		"a client machine's address":   func(d *Deployment) { d.Discovery[0].Client = d.Nodes[0][1] },
		"a repeated discovery address": func(d *Deployment) { d.Discovery[0].Client = d.Discovery[1].Client },
		"a bad discovery member name":  func(d *Deployment) { d.Discovery[0].Name = "a=b" },
	} {
		d := good
		d.Discovery = slices.Clone(good.Discovery)
		f(&d)
		if WellFormed(d) == nil {
			t.Errorf("%s passed", name)
		}
	}
	unused := plain
	unused.DiscoveryToken = "t"
	if err := WellFormed(unused); err != nil {
		t.Errorf("a token for no discovery service: %v", err)
	}
	// both start-ups are told to discover, and not given the cluster
	args := strings.Join(server.Args(server.ConfigOf(good, 0)), " ")
	want := "--discovery-endpoints=10.79.1.1:2379,10.79.2.1:2379,10.79.3.1:2379 --discovery-token=" + good.Token
	if !strings.Contains(args, want) || strings.Contains(args, "--initial-cluster=") || strings.Contains(args, "--initial-cluster-token") {
		t.Errorf("arguments with discovery: %s", args)
	}
	args = strings.Join(server.Args(server.ConfigOf(plain, 0)), " ")
	if strings.Contains(args, "discovery") || !strings.Contains(args, "--initial-cluster=") {
		t.Errorf("arguments without discovery: %s", args)
	}
}

// awaitRegistered waits until want members of d have registered with its discovery service, asked from m.
func awaitRegistered(t *testing.T, d Deployment, m *robust.Machine, want int) {
	t.Helper()
	cli, err := clientv3.New(clientv3.Config{Endpoints: d.DiscoveryService().Endpoints(), DialOptions: []grpc.DialOption{
		grpc.WithContextDialer(func(_ context.Context, a string) (net.Conn, error) { return m.Dial(a, time.Second) })}})
	if err != nil {
		t.Fatal(err)
	}
	defer cli.Close()
	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()
	for {
		r, err := cli.Get(ctx, "/_etcd/registry/"+d.Token+"/members/", clientv3.WithPrefix(), clientv3.WithCountOnly())
		if err != nil {
			t.Fatalf("reading the registrations: %v", err)
		}
		if r.Count >= int64(want) {
			return
		}
		time.Sleep(50 * time.Millisecond)
	}
}

// TestDiscovery runs a kv workload on a cluster that bootstraps through a discovery service. Every
// member but the last crashes after it has registered and before it has bootstrapped, so that it registers
// again; members of both clusters crash while the cluster starts; then come TestDist's faults, on both. Like
// TestDist it runs only with DIST_RUN set (about a minute).
func TestDiscovery(t *testing.T) {
	if os.Getenv("DIST_RUN") == "" {
		t.Skip("set DIST_RUN=1 to run")
	}
	if robust.RerunTest(t, "TestDiscovery", "10m", testing.Short(), []string{"DIST_RUN=1"}) {
		return
	}
	netns := robust.NetnsAvailable() == nil
	n, err := robust.NewNetworkOrLocal(netns, "dc")
	if err != nil {
		t.Fatal(err)
	}
	defer n.Close()
	const k = 3
	ms, addr, err := MemberMachines(n, 2*k, 20000+2*rand.IntN(5000))
	if err != nil {
		t.Fatal(err)
	}
	ws := []Workload{{Kind: deployment.KV, Clients: ShortSizes.KVClients, Ops: ShortSizes.KVOps}, {Kind: deployment.Maint, Clients: 1, Ops: 20}}
	nms, nodes, err := NodeMachines(n, ws)
	if err != nil {
		t.Fatal(err)
	}
	tag := fmt.Sprintf("dc%d", os.Getpid())
	d, err := RandomDeployment(tag, k, addr, ws, nodes)
	if err == nil {
		d, err = withDiscovery(d, tag, k, func(i int) (string, string) { return addr(k + i) })
	}
	if err != nil {
		t.Fatalf("%v: %v", d, err)
	}
	work := t.TempDir()
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	r, err := robust.NewRun(robust.Config{Crash: robust.CrashKill, CrashPause: 2 * time.Second, Downtime: time.Second, Netns: netns,
		NetPause: time.Second, NetHold: 2 * time.Second, Deadline: 4 * time.Minute, SetupWait: 3 * time.Minute},
		robust.Command{Path: exe, Env: []string{"DIST_PROC=1"}}, n, work)
	if err != nil {
		t.Fatal(err)
	}
	defer r.Stop()
	// The last member cannot reach the discovery service at first, so the others register and wait for it.
	if netns {
		if err := n.SetBlocks(robust.Partition([][]*robust.Machine{ms[k-1 : k], ms[k:]}, false)); err != nil {
			t.Fatal(err)
		}
	}
	c, err := Start(d, r, n, ms, nms)
	if err != nil {
		t.Fatalf("%v: %v", d, err)
	}
	defer c.Stop()
	crash := func(j int, between func()) { r.CrashThen(c.members[j], between) }
	if netns {
		awaitRegistered(t, d, ms[0], k-1)
		for j := 0; j < k-1; j++ {
			crash(j, func() {
				if _, err := os.Stat(filepath.Join(c.members[j].Dir, "wal", "wal")); !os.IsNotExist(err) {
					t.Errorf("member %d had bootstrapped without the last one (%v)", j, err)
				}
			})
		}
		crash(k+rand.IntN(k), nil)
		if err := n.Heal(); err != nil {
			t.Fatal(err)
		}
	}
	for i := 0; i < 4; i++ {
		time.Sleep(time.Duration(rand.IntN(300)) * time.Millisecond)
		crash(rand.IntN(len(c.members)), nil)
	}
	res := c.Run()
	t.Logf("%v\n  %s; network: %s\n  %s", d, &r.Stats, r.NetStats(), strings.Join(res.Lines, "\n  "))
	if res.Err != nil {
		t.Fatal(res.Err)
	}
	if res.Checked() != len(ws) {
		t.Errorf("%d of %d workloads checked", res.Checked(), len(ws))
	}
}

// TestDiscoveryNoSize: a member that starts before the cluster's size is written ends with etcd's error, by both
// start-ups and again when restarted, and does not panic; once the size is written the same members start.
func TestDiscoveryNoSize(t *testing.T) {
	if os.Getenv("DIST_RUN") == "" {
		t.Skip("set DIST_RUN=1 to run")
	}
	n := robust.LocalNetwork()
	defer n.Close()
	ms, addr, err := MemberMachines(n, 2, 20000+2*rand.IntN(5000))
	if err != nil {
		t.Fatal(err)
	}
	tag := fmt.Sprintf("dn%d", os.Getpid())
	ws := []Workload{{Kind: deployment.PutGet}}
	d, err := RandomDeployment(tag, 1, addr, ws, [][]string{{}})
	if err == nil {
		d.Members[0].Health = "" // with a health address only MainLogger runs
		d, err = withDiscovery(d, tag, 1, func(i int) (string, string) { return addr(1 + i) })
	}
	if err != nil {
		t.Fatalf("%v: %v", d, err)
	}
	work := t.TempDir()
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	b, err := json.Marshal(d)
	if err != nil {
		t.Fatal(err)
	}
	file := filepath.Join(work, "deployment.json")
	if err := os.WriteFile(file, b, 0o644); err != nil {
		t.Fatal(err)
	}
	for _, m := range slices.Concat(d.Members, d.Discovery) {
		for _, base := range []string{etcdstart.DataBase, etcdstart.WALBase} {
			dir := filepath.Join(base, m.Name+".etcd")
			if err := os.MkdirAll(dir, 0o755); err != nil {
				t.Fatal(err)
			}
			defer os.RemoveAll(dir)
		}
	}
	start := func(m *robust.Machine, role string, out io.Writer) *robust.Proc {
		p, err := m.Start(exe, []string{role, file, "0"}, []string{"DIST_PROC=1"}, out, nil)
		if err != nil {
			t.Fatal(err)
		}
		return p
	}
	defer start(ms[1], RoleDiscovery, io.Discard).Kill()
	if err := awaitAddr(ms[1], d.Discovery[0].Client); err != nil {
		t.Fatal(err)
	}
	returned := 0 // server.MainLogger returned; otherwise etcd's main exited
	const tries = 16
	for i := 0; i < tries; i++ {
		path := filepath.Join(work, fmt.Sprintf("member-%d.log", i))
		f, err := os.Create(path)
		if err != nil {
			t.Fatal(err)
		}
		p := start(ms[0], RoleServer, f)
		select {
		case <-p.Exited():
		case <-time.After(20 * time.Second):
			p.Kill()
			t.Fatal("the member did not end")
		}
		f.Close()
		b, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		if strings.Contains(string(b), "panic") {
			t.Fatalf("the member panicked:\n%s", b)
		}
		if strings.Contains(string(b), "server.MainDeployment returned") {
			returned++
		} else if !strings.Contains(string(b), v3discovery.ErrSizeNotFound.Error()) {
			t.Errorf("etcd's main ended by another error:\n%s", b)
		}
	}
	if returned == 0 || returned == tries {
		t.Errorf("only one start-up ran: MainLogger %d of %d times", returned, tries)
	}
	t.Logf("%d starts without a size: %d by MainLogger, %d by etcd's main", tries, returned, tries-returned)
	client.MainDiscoverySize(d)
	defer start(ms[0], RoleServer, io.Discard).Kill()
	if r := client.MainDeployment(d, 0, func() {}); !r.Checked {
		t.Errorf("after the size was written: %v", r)
	}
}
