package epaxosnet

import "github.com/mit-pdos/etcd-grove/examples/lib/scw"

// The deployment, as every machine's program receives it (hraftnet's, vsrnet's and etcd/dist's
// pattern): one value, checked first by every program (WellFormed), which returns at once if the
// check fails. So the theorem quantifies over every deployment, with no premise on it.

// Deployment is the system's deployment: the master's machine's address (SwiftPaxos's master
// listens at its port on every local address, master.Run's ":port"; the replicas register with it
// there), the replicas' machines' addresses (Replicas[i] runs a replica: its peers and the clients
// reach it there, and its net/rpc server listens at RPCAddr(Replicas[i]), where the master dials
// it; the replicas' EPaxos ids are the master's registration order), and the client machines'
// addresses, where each serves the orchestrator's calls (Clients[c] is client c's, ClientId c).
// The orchestrator listens nowhere, so it has no address.
type Deployment struct {
	Master   string
	Replicas []string
	Clients  []string
}

// The bounds on a deployment's sizes:
const (
	// MinReplicas, MaxReplicas: the numbers N of replicas the deployment runs, odd ones in this
	// range: N = 2F+1 replicas tolerating F = (N-1)/2 failures, with EPaxos*'s fast quorum
	// F + floor((F+1)/2) (epaxos.fastFailuresFor; OPODIS'25, Theorem 14). Odd, as before
	// (upstream's quorums are unsafe at an even N, issues/epaxos-even-replicas-disjoint-fast-
	// quorums.md; EPaxos*'s are not, but an even N is not part of this deployment). From 3:
	// EPaxos*'s recovery runs no Phase 1 above ballot 0, so N = 3's lowered promise
	// (issues/epaxos-three-replicas-slow-path-lowers-promise.md) is gone. The upper bound is the
	// old proof's (notes/epaxos-optimized-quorum-plan.md §7.2: M4 widens it).
	MinReplicas uint64 = 3
	MaxReplicas uint64 = 7
	// MaxClients: the code's: a client's commands carry ClientId int32(c), and remote.Check's spec
	// takes fewer than 2^31 clients.
	MaxClients uint64 = 1<<31 - 1
)

// RPCOff is a replica's net/rpc port's offset above its port: the master dials replica (ip,
// port)'s net/rpc server at ip:(port+1000) (the fork's master.go, master.run), so the driver
// listens there.
const RPCOff uint64 = 1000

// host is addr's host part (addr is "host:port").
func host(addr string) string {
	for i := len(addr) - 1; i >= 0; i-- {
		if addr[i] == ':' {
			return addr[:i]
		}
	}
	return addr
}

// port is addr's port (addr is "host:port" with a canonical decimal port, read with scw.Decimal;
// 0 otherwise).
func port(addr string) uint64 {
	for i := len(addr) - 1; i >= 0; i-- {
		if addr[i] == ':' {
			p, _ := scw.Decimal(addr[i+1:], 65535)
			return p
		}
	}
	return 0
}

// RPCAddr is the net/rpc address of the replica at addr: its host, its port RPCOff above (as the
// master forms it: fmt.Sprintf("%s:%d", ip, port+1000)).
func RPCAddr(addr string) string {
	return host(addr) + ":" + string(itoa(port(addr)+RPCOff))
}

// Addrs is every address d gives: the master's, the replicas', the clients'.
func (d Deployment) Addrs() []string {
	as := []string{d.Master}
	for _, a := range d.Replicas {
		as = append(as, a)
	}
	for _, a := range d.Clients {
		as = append(as, a)
	}
	return as
}

// WellFormed says whether d is a deployment the system runs: an odd number of replicas from
// MinReplicas to MaxReplicas, 1 to MaxClients
// clients; every address (Addrs, and every replica's RPCAddr) valid (AddrOk) and distinct from
// the others; and the master's port the port of no other address (the master listens there on
// every local address: in the net extension, a wildcard listener takes every valid address with
// its port, D21).
func WellFormed(d Deployment) bool {
	n := uint64(len(d.Replicas))
	m := uint64(len(d.Clients))
	if n%2 != 1 || n < MinReplicas || MaxReplicas < n || m < 1 || MaxClients < m {
		return false
	}
	all := d.Addrs()
	for _, a := range d.Replicas {
		if !scw.AddrOk(a) {
			return false
		}
		all = append(all, RPCAddr(a))
	}
	seen := make(map[string]bool)
	for _, a := range all {
		if !scw.AddrOk(a) || seen[a] {
			return false
		}
		seen[a] = true
	}
	return portAlone(all, d.Master)
}

// portAlone says whether no address of as but w has w's port (as's addresses valid).
func portAlone(as []string, w string) bool {
	for _, a := range as {
		if a != w && port(a) == port(w) {
			return false
		}
	}
	return true
}

// ExampleDeployment is the deployment the system ran at before the deployment value: the master
// at 127.0.0.1:7501, five replicas at 127.0.0.1:7502..7506 (net/rpc 8502..8506), ten clients
// serving at 127.0.0.1:7511..7520, as the old ServerAddrs() and ClientAddrs() had them.
func ExampleDeployment() Deployment {
	d := Deployment{Master: "127.0.0.1:7501"}
	for i := uint64(0); i < 5; i++ {
		d.Replicas = append(d.Replicas, "127.0.0.1:"+string(itoa(7502+i)))
	}
	for c := uint64(0); c < 10; c++ {
		d.Clients = append(d.Clients, "127.0.0.1:"+string(itoa(7511+c)))
	}
	return d
}
