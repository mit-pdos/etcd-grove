// Package antithesis is hraft's driver's deployment traced for Antithesis's TLA+ model of
// hashicorp raft (issue #68; design note §3 Option B, §4): server machines running raft with
// every step reported (package tracer) to a collector machine (package collector, which runs the
// checker, package check, on each report as it arrives), the driver's clients (hraftnet.Client,
// unchanged), and an orchestrator whose admin only transfers leadership (the model has a fixed
// voter set) before the driver's linearizability check.
//
// Stage H2 (the verified program: Server, Client, Collector, Orch over a Deployment): servers that
// never crash, over in-memory stores, no snapshots (tracer.ScopeSnapshots) and no pipelined
// replication (tracer.ScopePipeline). The runner's crash runs use ServerR (serverr.go, not
// translated: stage H3's).
package antithesis

import (
	"strconv"

	"github.com/hashicorp/raft/examples/hraftnet"
	"github.com/mit-pdos/etcd-grove/examples/lib/scw"
)

// Deployment is the cluster (hraftnet's deployment: its servers and clients) with the collector's
// net/rpc address, and the run's pre-vote setting (every server's, and the checker's PreVote
// constant).
type Deployment struct {
	Cluster   hraftnet.Deployment
	Collector string
	PreVote   bool
}

// MinServers is the fewest servers a deployment has: two, what the proof of the tracer's report laws
// uses (HashicorpRaft.tla's header says "three or more fixed voters"; one server is a follow-up,
// etcd-grove#76).
const MinServers uint64 = 2

// WellFormed says whether d is a deployment the programs run: the cluster's (hraftnet.WellFormed: at
// most MaxServers servers and 1 to MaxClients clients, every address valid and distinct), at least
// MinServers servers, and the collector's address valid and distinct from the cluster's.
func WellFormed(d Deployment) bool {
	if !hraftnet.WellFormed(d.Cluster) || uint64(len(d.Cluster.Servers)) < MinServers || !scw.AddrOk(d.Collector) {
		return false
	}
	for _, a := range d.Cluster.Addrs() {
		if a == d.Collector {
			return false
		}
	}
	return true
}

// Port is every machine's port (the server's configuration listener, unused here, at Port+1).
const Port = 7700

// MachineAddr is examples/lib/robust's address of machine k (from 1), at port p.
func MachineAddr(k int, p int) string {
	return "10.77." + strconv.Itoa(k) + ".1:" + strconv.Itoa(p)
}

// NewDeployment is the deployment of n servers on machines 1..n, m clients on machines
// n+1..n+m, the collector on machine n+m+1 (and the orchestrator on n+m+2, which listens
// nowhere).
func NewDeployment(n, m int, preVote bool) Deployment {
	var d Deployment
	for k := 1; k <= n; k++ {
		d.Cluster.Servers = append(d.Cluster.Servers, hraftnet.Member{RPC: MachineAddr(k, Port), Conf: MachineAddr(k, Port+1)})
	}
	for c := 0; c < m; c++ {
		d.Cluster.Clients = append(d.Cluster.Clients, MachineAddr(n+1+c, Port))
	}
	d.Collector = MachineAddr(n+m+1, Port)
	d.PreVote = preVote
	return d
}

// ConfigName is the TLC configuration of Antithesis's spec/ that d's stream is checked with
// (their Server sets are raft1..raft3 and raft1..raft5), "" for another size.
func (d Deployment) ConfigName() string {
	pv := ""
	if !d.PreVote {
		pv = "NoPV"
	}
	if len(d.Cluster.Servers) == 3 {
		return "RaftBinding" + pv + ".cfg"
	}
	if len(d.Cluster.Servers) == 5 {
		return "RaftBinding" + pv + "5.cfg"
	}
	return ""
}
