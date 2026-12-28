package dist

import (
	"encoding/json"
	"fmt"
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"time"

	"go.uber.org/zap"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/client"
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/readlaunch"
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/server"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/robust"
)

// The processes' roles, the first argument of RunProcess.
const (
	RoleServer = "server" // a member: server.MainDeployment
	RoleClient = "client" // a workload's orchestrator: client.MainDeployment
	RoleNode   = "node"   // a workload's client machine: client.NodeDeployment

	RoleDiscovery     = "discovery"      // a member of the discovery service: server.MainDiscovery
	RoleDiscoverySize = "discovery-size" // the machine that prepares it: client.MainDiscoverySize (index unused)

	RoleReadProxy = "read-proxy" // readlaunch.Serve
	RoleReadNode  = "read-node"  // readlaunch.Node
)

// ReadyFile is the file the orchestrator of workload j marks its set-up done with, beside the
// deployment's file.
func ReadyFile(file string, j int) string {
	return fmt.Sprintf("%s.client-%d.ready", file, j)
}

// RunProcess runs a test process: ROLE DEPLOYMENT.json INDEX, the whole deployment's JSON and the
// machine's index (among the members, the workloads, or the client machines in Deployment.Node's
// order). Role RoleServer runs server.MainDeployment (with DIST_LOG set, MainDeploymentLogger to
// standard error); RoleClient client.MainDeployment, its result printed, its set-up done marked by
// ReadyFile, for the test to hold its faults until then; RoleNode client.NodeDeployment, which never
// returns on a well-formed deployment. What cmd/server and cmd/client do, for a binary that is both
// (the test binary). RoleReadProxy and RoleReadNode take one more argument, the proxy address.
// They run readlaunch.Serve (index 0) and readlaunch.Node (the original node index).
func RunProcess(args []string) error {
	argc := 3
	if len(args) > 0 && (args[0] == RoleReadProxy || args[0] == RoleReadNode) {
		argc++
	}
	if len(args) != argc {
		return fmt.Errorf("usage: ROLE DEPLOYMENT.json INDEX [PROXY]")
	}
	b, err := os.ReadFile(args[1])
	if err != nil {
		return err
	}
	var d Deployment
	if err := json.Unmarshal(b, &d); err != nil {
		return err
	}
	i, err := strconv.Atoi(args[2])
	if err != nil {
		return err
	}
	switch args[0] {
	case RoleServer, RoleDiscovery:
		lg := zap.NewNop()
		if os.Getenv("DIST_LOG") != "" {
			if l, err := zap.NewDevelopment(); err == nil {
				lg = l
			}
		}
		if args[0] == RoleDiscovery {
			server.MainDiscoveryLogger(d, i, lg)
			return fmt.Errorf("server.MainDiscovery returned")
		}
		server.MainDeploymentLogger(d, i, lg)
		return fmt.Errorf("server.MainDeployment returned")
	case RoleDiscoverySize:
		client.MainDiscoverySize(d)
		return nil
	case RoleClient:
		ready := func() { os.WriteFile(ReadyFile(args[1], i), nil, 0o644) }
		r := client.MainDeployment(d, i, ready)
		if i >= 0 && i < len(d.Workloads) {
			fmt.Printf("%s: %v\n", d.Workloads[i].Kind, r)
		} else {
			fmt.Printf("%v\n", r)
		}
		return nil
	case RoleReadProxy:
		readlaunch.Serve(d, args[3])
		return fmt.Errorf("readlaunch.Serve returned")
	case RoleReadNode:
		readlaunch.Node(d, i, args[3])
		return fmt.Errorf("readlaunch.Node returned")
	case RoleNode:
		client.NodeDeployment(d, i)
		return fmt.Errorf("client.NodeDeployment returned")
	}
	return fmt.Errorf("unknown role %q", args[0])
}

// NodePort is the port a workload's client machine serves the orchestrator's calls at, in the
// namespace mode (in the local mode, ports of the one loopback address from 31000).
const NodePort = 2390

// Cluster is a running deployment: its members, restartables of a run (examples/lib/robust's
// Run), its workloads' orchestrator machines and client machines, and the deployment's file.
type Cluster struct {
	d        Deployment
	file     string
	run      *robust.Run
	members  []*robust.Restartable // d's members, then its discovery service's
	clients  []*robust.Machine
	nodes    [][]*robust.Machine // nodes[j][c] is at d.Nodes[j][c]
	machines []*robust.Machine   // every machine of the deployment: the network faults'

	proxy     *robust.Machine
	proxyAddr string
	readCount int
}

// Result is a run's outcome: each workload's result line (in the workloads' order), and the first
// failure (a panic, a member exiting on its own, a client not done by the deadline), nil if none.
type Result struct {
	Lines []string
	Err   error
}

// Checked is how many workloads' checks ran.
func (r Result) Checked() int {
	n := 0
	for _, l := range r.Lines {
		if strings.HasSuffix(l, ": checked") || strings.Contains(l, ": checked (") {
			n++
		}
	}
	return n
}

// MemberAddrs gives member i's addresses on the machines ms of n: port 2380 (peer) and 2379
// (client) of its machine's address in the namespace mode; in the local mode, ports of the one
// loopback address, from base.
func MemberAddrs(n *robust.Network, ms []*robust.Machine, base int) func(int) (string, string) {
	return func(i int) (string, string) {
		if n.Namespaces() {
			return ms[i].IP + ":2380", ms[i].IP + ":2379"
		}
		return fmt.Sprintf("%s:%d", ms[i].IP, base+2*i), fmt.Sprintf("%s:%d", ms[i].IP, base+2*i+1)
	}
}

// MemberMachines adds k members' machines to n and returns them with their addresses
// (MemberAddrs).
func MemberMachines(n *robust.Network, k int, base int) ([]*robust.Machine, func(int) (string, string), error) {
	var ms []*robust.Machine
	for i := 0; i < k; i++ {
		m, err := n.AddMachine(fmt.Sprintf("member-%d", i))
		if err != nil {
			return nil, nil, err
		}
		ms = append(ms, m)
	}
	return ms, MemberAddrs(n, ms, base), nil
}

// NodeMachines adds the client machines of the workloads ws to n (deployment.NodeCount(ws[j]) for
// workload j) and returns them with their addresses (a Deployment's Nodes): port NodePort of the
// machine's address in the namespace mode; in the local mode, ports of the one loopback address,
// from a random base.
func NodeMachines(n *robust.Network, ws []Workload) ([][]*robust.Machine, [][]string, error) {
	localPort := 31000 + 20*rand.IntN(80)
	var nms [][]*robust.Machine
	var addrs [][]string
	for j, w := range ws {
		var ms []*robust.Machine
		as := []string{}
		for c := 0; c < deployment.NodeCount(w); c++ {
			m, err := n.AddMachine(fmt.Sprintf("client-%d-%s-node-%d", j, w.Kind, c))
			if err != nil {
				return nil, nil, err
			}
			ms = append(ms, m)
			if n.Namespaces() {
				as = append(as, m.IP+":"+strconv.Itoa(NodePort))
			} else {
				as = append(as, fmt.Sprintf("%s:%d", m.IP, localPort))
				localPort++
			}
		}
		nms = append(nms, ms)
		addrs = append(addrs, as)
	}
	return nms, addrs, nil
}

// addMembers adds the members, on the machines ms, to the group g: their directories, linked from the paths
// the programs use, and their processes' arguments.
func (c *Cluster) addMembers(g *robust.Group, members []Member, ms []*robust.Machine, role string) error {
	for i := range members {
		mb, err := g.Add(members[i].Name, ms[i])
		if err != nil {
			return err
		}
		c.members = append(c.members, mb)
		for _, sub := range []string{"data", "wal"} {
			if err := os.MkdirAll(filepath.Join(mb.Dir, sub), 0o755); err != nil {
				return err
			}
		}
		name := members[i].Name + ".etcd"
		if err := robust.Symlink(filepath.Join(mb.Dir, "data"), filepath.Join(etcdstart.DataBase, name)); err != nil {
			return err
		}
		if err := robust.Symlink(filepath.Join(mb.Dir, "wal"), filepath.Join(etcdstart.WALBase, name)); err != nil {
			return err
		}
		if err := robust.SyncFS(mb.Dir); err != nil {
			return err
		}
		mb.Args = []string{role, c.file, strconv.Itoa(i)}
	}
	return nil
}

// prepareDiscovery runs the machine that writes the cluster's size to the discovery service, once its
// members accept connections, to its end.
func (c *Cluster) prepareDiscovery(n *robust.Network) error {
	m, err := n.AddMachine(RoleDiscoverySize)
	if err != nil {
		return err
	}
	for _, a := range c.d.DiscoveryService().Endpoints() {
		if err := awaitAddr(m, a); err != nil {
			return err
		}
	}
	exe, err := os.Executable()
	if err != nil {
		return err
	}
	failed := make(chan error, 1)
	p, err := m.Start(exe, []string{RoleDiscoverySize, c.file, "0"}, []string{"DIST_PROC=1"}, os.Stderr, func(err error) { failed <- err })
	if err != nil {
		return err
	}
	defer p.Kill()
	select {
	case err := <-failed:
		return err
	case <-time.After(awaitFor):
		return fmt.Errorf("the discovery service's size was not written within %v", awaitFor)
	}
}

// Start starts the deployment d in the run r on the network n, whose first
// machines ms are the members' and whose machines nodes are d's client machines (nodes[j][c] at
// d.Nodes[j][c]: NodeMachines): it writes d to the run's work directory (the file every machine's
// process reads); each member is a restartable of a group of its own (its directory, on a disk of
// its own in the power modes), linked from its data directory and WAL area
// (etcdstart.DataBase/<name>.etcd, etcdstart.WALBase/<name>.etcd, the paths server.Main uses), its
// process started with role RoleServer; then an orchestrator machine per workload. The clients are
// started by Run. On an error, it removes its links; the caller stops r.
// The machines of d.Discovery, if any, follow the members' in ms. They are started first and the
// cluster's size is written there before the members start: a member that finds no size ends.
func Start(d Deployment, r *robust.Run, n *robust.Network, ms []*robust.Machine, nodes [][]*robust.Machine) (_ *Cluster, err error) {
	c := &Cluster{d: d, run: r, nodes: nodes, file: filepath.Join(r.Work(), "deployment.json")}
	defer func() {
		if err != nil {
			c.Stop()
		}
	}()
	b, _ := json.MarshalIndent(d, "", "  ")
	if err := os.WriteFile(c.file, b, 0o644); err != nil {
		return nil, err
	}
	g := r.NewGroup()
	if err := c.addMembers(g, d.Members, ms, RoleServer); err != nil {
		return nil, err
	}
	if len(d.Discovery) > 0 {
		dg := r.NewGroup()
		if err := c.addMembers(dg, d.Discovery, ms[len(d.Members):], RoleDiscovery); err != nil {
			return nil, err
		}
		if err := dg.Start(); err != nil {
			return nil, err
		}
		if err := c.prepareDiscovery(n); err != nil {
			return nil, err
		}
	}
	if err := g.Start(); err != nil {
		return nil, err
	}
	c.machines = append(c.machines, ms...)
	for _, nms := range nodes {
		c.machines = append(c.machines, nms...)
	}
	for j, w := range d.Workloads {
		m, err := n.AddMachine(fmt.Sprintf("client-%d-%s", j, w.Kind))
		if err != nil {
			return nil, err
		}
		c.clients = append(c.clients, m)
		c.machines = append(c.machines, m)
	}
	return c, nil
}

// readProxyEligible checks that count selects a nonempty prefix of a KV workload.
func readProxyEligible(d Deployment, count int) bool {
	if count <= 0 || d.Cfg.Auth || WellFormed(d) != nil {
		return false
	}
	for _, w := range d.Workloads {
		if w.Kind == deployment.KV && count <= w.Clients {
			return true
		}
	}
	return false
}

func readProxyAddrOK(d Deployment, addr string) bool {
	if len(addr) > deployment.MaxLen || !deployment.AddrOk(addr) {
		return false
	}
	for _, m := range d.Members {
		if addr == m.Client || addr == m.Peer || addr == m.Health {
			return false
		}
	}
	for _, ns := range d.Nodes {
		if slices.Contains(ns, addr) {
			return false
		}
	}
	return true
}

// StartWithReadProxy routes the first count KV clients' linearizable reads
// through a stable machine. An invalid plan leaves the ordinary run unchanged.
func StartWithReadProxy(d Deployment, r *robust.Run, n *robust.Network, ms []*robust.Machine, nodes [][]*robust.Machine, count int) (*Cluster, error) {
	if !readProxyEligible(d, count) {
		return Start(d, r, n, ms, nodes)
	}
	m, err := n.AddMachine(RoleReadProxy)
	if err != nil {
		return nil, err
	}
	addr := m.IP + ":" + strconv.Itoa(NodePort)
	c, err := Start(d, r, n, ms, nodes)
	if err == nil && readProxyAddrOK(d, addr) {
		c.proxy, c.proxyAddr, c.readCount = m, addr, count
		c.machines = append(c.machines, m)
	}
	return c, err
}

func (c *Cluster) nodeArgs(kind deployment.Kind, i, k int) []string {
	if kind == deployment.KV && i < c.readCount {
		return []string{RoleReadNode, c.file, strconv.Itoa(k), c.proxyAddr}
	}
	return []string{RoleNode, c.file, strconv.Itoa(k)}
}

// Run runs the deployment's clients (robust.Run.RunClients: every client machine's process, role
// RoleNode or RoleReadNode, in Deployment.Node's order, then the optional proxy, then every
// workload's orchestrator, role RoleClient) while
// members crash and the network fails over every machine of the deployment; once they are done, it
// stops the faults. It returns the result; the caller stops the run and the cluster (Stop).
func (c *Cluster) Run() Result {
	var nodes, orchs []robust.Client
	k := 0
	for j, w := range c.d.Workloads {
		for i, nm := range c.nodes[j] {
			nodes = append(nodes, robust.Client{Name: fmt.Sprintf("client-%d-%s-node-%d", j, w.Kind, i),
				Machine: nm, Args: c.nodeArgs(w.Kind, i, k)})
			k++
		}
		orchs = append(orchs, robust.Client{Name: fmt.Sprintf("client-%d-%s", j, w.Kind), Machine: c.clients[j],
			Args: []string{RoleClient, c.file, strconv.Itoa(j)}, Ready: ReadyFile(c.file, j)})
	}
	if c.proxy != nil {
		nodes = append(nodes, robust.Client{Name: RoleReadProxy, Machine: c.proxy,
			Args: []string{RoleReadProxy, c.file, "0", c.proxyAddr}})
	}
	lines := c.run.RunClientsAwait(nodes, orchs, c.machines, c.await)
	return Result{Lines: lines, Err: c.run.Err()}
}

// How long, and how often, the harness waits for an address to accept a connection (await).
const (
	awaitFor   = 3 * time.Minute
	awaitPause = 100 * time.Millisecond
)

// await is the harness's liveness wait before the orchestrators start (the programs do not retry,
// client.MainReady): from each workload's orchestrator machine, every member's client address
// (a member serves it only once it is ready, server.MainLogger) and the workload's client
// machines' addresses, plus the KV proxy when used, accept TCP connections within awaitFor.
func (c *Cluster) await() error {
	for j := range c.d.Workloads {
		m := c.clients[j]
		addrs := append(c.d.Endpoints(), c.d.Nodes[j]...)
		if c.proxy != nil && c.d.Workloads[j].Kind == deployment.KV {
			addrs = append(addrs, c.proxyAddr)
		}
		for _, a := range addrs {
			if err := awaitAddr(m, a); err != nil {
				return err
			}
		}
	}
	return nil
}

// awaitAddr waits until a accepts a connection from the machine m, at most awaitFor.
func awaitAddr(m *robust.Machine, a string) error {
	deadline := time.Now().Add(awaitFor)
	for {
		conn, err := m.Dial(a, time.Second)
		if err == nil {
			conn.Close()
			return nil
		}
		if time.Now().After(deadline) {
			return fmt.Errorf("%s did not accept a connection from %s within %v", a, m.Name, awaitFor)
		}
		time.Sleep(awaitPause)
	}
}

// Stop removes the members' links (the run's Stop kills the members and removes their disks).
func (c *Cluster) Stop() {
	for _, m := range slices.Concat(c.d.Members, c.d.Discovery) {
		name := m.Name + ".etcd"
		os.Remove(filepath.Join(etcdstart.DataBase, name))
		os.Remove(filepath.Join(etcdstart.WALBase, name))
	}
}
