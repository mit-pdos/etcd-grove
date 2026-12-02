package craqnet

import "github.com/mit-pdos/etcd-grove/examples/lib/scw"

// The deployment, as every machine's program receives it (hraftnet's, vsrnet's and etcd/dist's
// pattern): one value, checked first by every program (WellFormed), which returns at once if the
// check fails. So the theorem quantifies over every deployment, with no premise on it.

// NodeAddrs is a chain machine's two addresses: its chain node's net/rpc server's (it serves
// net/rpc over HTTP there, http.ListenAndServe, and announces it to the coordinator, so the
// coordinator, the other nodes and the clients reach it there) and its configuration listener's
// (awaitConf).
type NodeAddrs struct {
	RPC  string
	Conf string
}

// ClientAddrs is a client machine's two addresses: the one it serves the orchestrator's calls at
// (remote.ServeClient) and its configuration listener's (awaitConf). Its go-craq clients only
// dial, so it has no address of its own for them.
type ClientAddrs struct {
	Serve string
	Conf  string
}

// Deployment is the system's deployment: the coordinator machine's net/rpc address (it serves
// net/rpc over HTTP there from its start; it needs no configuration, so it has no configuration
// address), the chain machines (Nodes[i] runs chain node i: every chain machine runs a node) and
// the client machines (Clients[c] is client c's). The orchestrator listens nowhere, so it has no
// address.
type Deployment struct {
	Coordinator string
	Nodes       []NodeAddrs
	Clients     []ClientAddrs
}

// MaxNodes bounds a deployment's chain: the configuration message carries the number of chain
// nodes N (len(Nodes)), and each removal its node's index, in one byte (Conf.encode). The code
// needs at least one node and one client (choose and plan draw a number below each).
const MaxNodes uint64 = 255

// MaxClients bounds a deployment's clients: the proof's bound, remote's checker's (remote.Check's
// spec takes fewer than 2^31 client addresses, and their number times the operations per client
// below 2^60). The code itself has none (client c is c's index in Clients).
const MaxClients uint64 = 1 << 30

// Addrs is every address of d: the coordinator's, then the chain machines' net/rpc addresses, then
// their configuration addresses, then the clients' serve addresses, then their configuration
// addresses.
func (d Deployment) Addrs() []string {
	as := []string{d.Coordinator}
	for _, n := range d.Nodes {
		as = append(as, n.RPC)
	}
	for _, n := range d.Nodes {
		as = append(as, n.Conf)
	}
	for _, c := range d.Clients {
		as = append(as, c.Serve)
	}
	for _, c := range d.Clients {
		as = append(as, c.Conf)
	}
	return as
}

// WellFormed says whether d is a deployment the system runs: 1 to MaxNodes chain nodes, 1 to
// MaxClients clients, and every address (Addrs) valid (AddrOk) and distinct from the others.
func WellFormed(d Deployment) bool {
	n := uint64(len(d.Nodes))
	m := uint64(len(d.Clients))
	if n < 1 || MaxNodes < n || m < 1 || MaxClients < m {
		return false
	}
	seen := make(map[string]bool)
	for _, a := range d.Addrs() {
		if !scw.AddrOk(a) || seen[a] {
			return false
		}
		seen[a] = true
	}
	return true
}

// ExampleDeployment is the deployment the system ran at before the deployment value: the
// coordinator, five chain machines and five clients, every address on 127.0.0.1 (the coordinator
// at 7501, the chain machines' net/rpc servers at 7502..7506 and their configuration listeners at
// 7531..7535, the clients' serve addresses at 7511..7515 and configuration listeners at
// 7521..7525), as the old ServerAddrs(), ClientAddrs() and ConfAddrs() had them, less the
// coordinator's unused configuration address.
func ExampleDeployment() Deployment {
	d := Deployment{Coordinator: "127.0.0.1:7501"}
	for i := uint64(0); i < 5; i++ {
		d.Nodes = append(d.Nodes, NodeAddrs{RPC: "127.0.0.1:" + digits(7502+i), Conf: "127.0.0.1:" + digits(7531+i)})
	}
	for c := uint64(0); c < 5; c++ {
		d.Clients = append(d.Clients, ClientAddrs{Serve: "127.0.0.1:" + digits(7511+c), Conf: "127.0.0.1:" + digits(7521+c)})
	}
	return d
}
