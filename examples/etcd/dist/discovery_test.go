package dist

import (
	"context"
	"fmt"
	"math/rand/v2"
	"net"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	clientv3 "go.etcd.io/etcd/client/v3"
	"google.golang.org/grpc"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/server"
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
		"no discovery token":               func(d *Deployment) { d.DiscoveryToken = "" },
		"a discovery token and no service": func(d *Deployment) { d.Discovery = nil },
		"a token that is a path":           func(d *Deployment) { d.Token = "a/../b" },
		"a member's peer address":          func(d *Deployment) { d.Discovery[1].Peer = d.Members[0].Peer },
		"a member's client address":        func(d *Deployment) { d.Discovery[1].Client = d.Members[2].Client },
		"a member's health address":        func(d *Deployment) { d.Discovery[1].Health = d.Members[0].Health },
		"a client machine's address":       func(d *Deployment) { d.Discovery[0].Client = d.Nodes[0][1] },
		"a repeated discovery address":     func(d *Deployment) { d.Discovery[0].Client = d.Discovery[1].Client },
		"a bad discovery member name":      func(d *Deployment) { d.Discovery[0].Name = "a=b" },
	} {
		d := good
		d.Discovery = slices.Clone(good.Discovery)
		f(&d)
		if WellFormed(d) == nil {
			t.Errorf("%s passed", name)
		}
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
