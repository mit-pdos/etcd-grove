package swiftnet

import (
	"fmt"
	"strings"
)

// The deployment, as every machine's program receives it (hraftnet's, vsrnet's and etcd/dist's
// pattern): one value, checked first by every program (WellFormed), which returns at once if the
// check fails. So the theorem quantifies over every deployment, with no premise on it.

// ServerAddrs is a server machine's two addresses: its SwiftPaxos address (the master's: where
// the clients and the replicas reach its net/rpc server; a replica's: where its peers and the
// clients reach it) and its configuration listener's (awaitConf). The master and the replicas
// listen at their SwiftPaxos address's port on every local address (the fork's master.Run listens
// at ":port", a replica's waitForPeerConnections at "0.0.0.0:port"); a replica's net/rpc server
// listens at RPCAddr(Addr), where the master dials it (master.go: port+1000).
type ServerAddrs struct {
	Addr string
	Conf string
}

// ClientAddrs is a client machine's three addresses: the one it serves the orchestrator's calls
// at (remote.ServeClient), its configuration listener's (awaitConf) and its start listener's (the
// orchestrator's second message, once every server is configured). Its SwiftPaxos client only
// dials, so it has no address of its own.
type ClientAddrs struct {
	Serve string
	Conf  string
	Start string
}

// Deployment is the system's deployment: the master's machine, the replicas' machines
// (Replicas[i] runs replica i of the deployment; SwiftPaxos's own replica ids are the master's
// registration order) and the client machines (Clients[c] is client c's, SwiftPaxos client ID
// c+1). The orchestrator listens nowhere, so it has no address.
type Deployment struct {
	Master   ServerAddrs
	Replicas []ServerAddrs
	Clients  []ClientAddrs
}

// The bounds on a deployment's sizes:
const (
	// MaxReplicas: the code's own limit. Each leader's fast quorums (the N/2+1 replicas containing
	// it) number C(N-1, N/2), which the quorum table counts in int32 (int32(len(qs[repId])) in
	// replica/quorum.go's subsets, int32(len(lqs)) in QuorumSet.AQ): C(33, 17) = 1166803110 < 2^31
	// at N = 34, but C(34, 17) = 2333606220 > 2^31 at N = 35, where the counts wrap (the proof:
	// replica.quorum.numAQ_eq and pascal_half_lt, replica/QuorumPure.lean). The configuration
	// message carries N, and each leader change its replica's index, in one byte (Conf.encode).
	// Every replica enumerates all C(N, N/2+1) majority quorums at its start
	// (replica.NewQuorumSet), about 2^N time and memory, which makes a large N impractical
	// (N = 22: 2 GB; notes/swiftpaxos-plain-plan.md, §1).
	MaxReplicas uint64 = 34
	// MaxClients: a bound of the proof, not of the code (whose client IDs are int32): the new
	// leader's MSync carries every client's commands, fewer than MaxOps of each, and its gob
	// encoding must stay under the size encoding/gob's axioms bound (2^31 bytes of the measure
	// swift.syncFits_of counts: about 2^16 + 120 bytes per entry, a command depending on at most
	// two others per entry in all), which clients*1000 entries meet for up to 32 clients. The
	// code's own limit is about 130 clients (gob refuses a message over 2^33 bytes;
	// notes/swiftpaxos-plain-plan.md, §1).
	MaxClients uint64 = 32
)

// RPCOff is a replica's net/rpc port's offset above its SwiftPaxos port: the master dials replica
// (ip, port)'s net/rpc server at ip:(port+1000) (the fork's master.go, master.run), so the driver
// listens there.
const RPCOff uint64 = 1000

// host is the host of the address addr ("host:port").
func host(addr string) string {
	return strings.Split(addr, ":")[0]
}

// port is the port of the address addr ("host:port"), its decimal digits read one by one.
func port(addr string) uint64 {
	p := strings.Split(addr, ":")[1]
	n := uint64(0)
	for i := 0; i < len(p); i++ {
		n = n*10 + uint64(p[i]-'0')
	}
	return n
}

// RPCAddr is the net/rpc address of the replica at addr: its host, its port RPCOff above (as the
// master forms it: fmt.Sprintf("%s:%d", ip, port+1000)).
func RPCAddr(addr string) string {
	return fmt.Sprintf("%s:%d", host(addr), port(addr)+RPCOff)
}

// Addrs is every address d gives: the master's two, each replica's two, each client's three.
func (d Deployment) Addrs() []string {
	as := []string{d.Master.Addr, d.Master.Conf}
	for _, s := range d.Replicas {
		as = append(as, s.Addr)
		as = append(as, s.Conf)
	}
	for _, c := range d.Clients {
		as = append(as, c.Serve)
		as = append(as, c.Conf)
		as = append(as, c.Start)
	}
	return as
}

// WellFormed says whether d is a deployment the system runs: 1 to MaxReplicas replicas, 1 to
// MaxClients clients; every address (Addrs, and every replica's RPCAddr) valid (AddrOk) and
// distinct from the others; and the port of the master's and of each replica's SwiftPaxos address
// the port of no other address (they listen there on every local address: in the net extension, a
// wildcard listener takes every valid address with its port, D21).
func WellFormed(d Deployment) bool {
	n := uint64(len(d.Replicas))
	m := uint64(len(d.Clients))
	if n < 1 || MaxReplicas < n || m < 1 || MaxClients < m {
		return false
	}
	all := d.Addrs()
	for _, s := range d.Replicas {
		if !AddrOk(s.Addr) {
			return false
		}
		all = append(all, RPCAddr(s.Addr))
	}
	seen := make(map[string]bool)
	for _, a := range all {
		if !AddrOk(a) || seen[a] {
			return false
		}
		seen[a] = true
	}
	if !portAlone(all, d.Master.Addr) {
		return false
	}
	for _, s := range d.Replicas {
		if !portAlone(all, s.Addr) {
			return false
		}
	}
	return true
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

// AddrOk is the net extension's addrOk (Lean: Net.addrOk): a canonical a.b.c.d:p, the first octet
// 1-223, the port 1-65535 outside Linux's ephemeral range. hraftnet's AddrOk's code (itself
// etcd/dist's deployment.AddrOk's), copied with its decimal helper, so that its proof is reused.
func AddrOk(a string) bool {
	var parts [5]string
	n := 0
	start := 0
	for i := 0; i <= len(a); i++ {
		end := i == len(a)
		if end || a[i] == '.' || a[i] == ':' {
			// three dots, then one colon, in that order
			if n >= 5 || (!end && a[i] == '.' && n >= 3) || (!end && a[i] == ':' && n != 3) || (end && n != 4) {
				return false
			}
			parts[n] = a[start:i]
			n++
			start = i + 1
		}
	}
	var v [5]uint64
	for i := 0; i < 5; i++ {
		x, ok := decimal(parts[i], 65535)
		if !ok {
			return false
		}
		v[i] = x
	}
	return 1 <= v[0] && v[0] < 224 && v[1] <= 255 && v[2] <= 255 && v[3] <= 255 &&
		1 <= v[4] && (v[4] < 32768 || 60999 < v[4])
}

// decimal is the value of s as a canonical decimal numeral (digits, at least one, no leading
// zero), at most max; false otherwise.
func decimal(s string, max uint64) (uint64, bool) {
	if len(s) == 0 || len(s) > 5 || (len(s) > 1 && s[0] == '0') {
		return 0, false
	}
	n := uint64(0)
	for i := 0; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return 0, false
		}
		n = n*10 + uint64(s[i]-'0')
	}
	return n, n <= max
}

// ExampleDeployment is the deployment the system ran at before the deployment value: the master
// at 127.0.0.1:7001, five replicas at 127.0.0.1:7002..7006 (net/rpc 8002..8006), six clients
// serving at 7101..7106; configuration addresses 9001..9006 (the servers') and 8101..8106 (the
// clients'), start addresses 9101..9106, as the old Addrs(), ClientAddrs() and offsets had them,
// less the orchestrator's and the client machines' unused first addresses.
func ExampleDeployment() Deployment {
	d := Deployment{Master: ServerAddrs{Addr: "127.0.0.1:7001", Conf: "127.0.0.1:9001"}}
	for i := 0; i < 5; i++ {
		d.Replicas = append(d.Replicas, ServerAddrs{Addr: "127.0.0.1:" + digits(uint64(7002+i)),
			Conf: "127.0.0.1:" + digits(uint64(9002+i))})
	}
	for c := 0; c < 6; c++ {
		d.Clients = append(d.Clients, ClientAddrs{Serve: "127.0.0.1:" + digits(uint64(7101+c)),
			Conf: "127.0.0.1:" + digits(uint64(8101+c)), Start: "127.0.0.1:" + digits(uint64(9101+c))})
	}
	return d
}
