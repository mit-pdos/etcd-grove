package hraftnet

import "github.com/mit-pdos/etcd-grove/examples/lib/scw"

// The deployment, as every machine's program receives it (etcd/dist's pattern: notes/dsv-hraft.md,
// "The deployment"): one value, checked first by every program (WellFormed), which returns at
// once if the check fails. So the theorems quantify over every deployment, with no premise on it.

// Member is a server machine's two addresses: its net/rpc server's (raft's RPCs and the API) and
// its configuration listener's (awaitConf).
type Member struct {
	RPC  string
	Conf string
}

// Deployment is the driver's deployment: the server machines (Servers[i] is server i+1's: raft's
// server IDs are 1..len(Servers)) and the client machines' addresses (Clients[c] is client c's,
// for the orchestrator's calls). The orchestrator listens nowhere, so it has no address.
type Deployment struct {
	Servers []Member
	Clients []string
}

// The driver's bounds on a deployment's sizes, each for a reason of the code:
const (
	// MaxServers: configure sends the first configuration's size n0 (1..len(Servers)) in one
	// byte, and rserver's marker keeps it in one byte.
	MaxServers uint64 = 255
	// MaxClients: an operation's id names its client in its top byte (opID), so clients
	// 0..255 have distinct ids and with more two clients' ids collide.
	MaxClients uint64 = 256
)

// Addrs is every address of d: the servers' net/rpc addresses, then their configuration
// addresses, then the client machines'.
func (d Deployment) Addrs() []string {
	var as []string
	for _, s := range d.Servers {
		as = append(as, s.RPC)
	}
	for _, s := range d.Servers {
		as = append(as, s.Conf)
	}
	for _, c := range d.Clients {
		as = append(as, c)
	}
	return as
}

// WellFormed says whether d is a deployment the driver runs: 1 to MaxServers servers, 1 to
// MaxClients clients, and every address (Addrs) valid (scw.AddrOk) and distinct from the others.
func WellFormed(d Deployment) bool {
	n := uint64(len(d.Servers))
	m := uint64(len(d.Clients))
	if n < 1 || MaxServers < n || m < 1 || MaxClients < m {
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

// ExampleDeployment is an example deployment (the multi-process runs', examples/dsverify/hraftrobust's,
// and the tests'; until 2026-12-01 KitDeployment, the driver's): six servers and five
// clients, machine k at 10.77.k.1 (examples/lib/robust's machine addresses), servers 1..6 on
// machines 1..6 (net/rpc at port 7700, the configuration at 7701), clients 0..4 on machines 7..11
// (port 7700).
func ExampleDeployment() Deployment {
	return Deployment{
		Servers: []Member{
			{RPC: "10.77.1.1:7700", Conf: "10.77.1.1:7701"},
			{RPC: "10.77.2.1:7700", Conf: "10.77.2.1:7701"},
			{RPC: "10.77.3.1:7700", Conf: "10.77.3.1:7701"},
			{RPC: "10.77.4.1:7700", Conf: "10.77.4.1:7701"},
			{RPC: "10.77.5.1:7700", Conf: "10.77.5.1:7701"},
			{RPC: "10.77.6.1:7700", Conf: "10.77.6.1:7701"},
		},
		Clients: []string{"10.77.7.1:7700", "10.77.8.1:7700", "10.77.9.1:7700", "10.77.10.1:7700",
			"10.77.11.1:7700"},
	}
}
