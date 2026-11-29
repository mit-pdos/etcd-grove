// Package antithesis is the hraft kit's deployment traced for Antithesis's TLA+ model of
// hashicorp raft (issue #68, stage H0; design note §3 Option B, §4): server machines running
// rserver's program with every report of package tracer sent to a collector machine (package
// collector), the kit's clients (hraftnet.Client, unchanged), and an orchestrator whose admin
// only transfers leadership and takes snapshots (the model has a fixed voter set). Go only for
// now: not in the Goose translation (etc/dsv/hraft.py lists its packages).
package antithesis

import (
	"strconv"

	"github.com/hashicorp/raft/examples/antithesis/tracer"
	"github.com/hashicorp/raft/examples/hraftnet"
)

// Deployment is the kit's deployment with the collector's net/rpc address, and the run's
// pre-vote setting (every server's, and the checker's PreVote constant).
type Deployment struct {
	Kit       hraftnet.Deployment
	Collector string
	PreVote   bool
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
		d.Kit.Servers = append(d.Kit.Servers, hraftnet.Member{RPC: MachineAddr(k, Port), Conf: MachineAddr(k, Port+1)})
	}
	for c := 0; c < m; c++ {
		d.Kit.Clients = append(d.Kit.Clients, MachineAddr(n+1+c, Port))
	}
	d.Collector = MachineAddr(n+m+1, Port)
	d.PreVote = preVote
	return d
}

// ServerNames is the checker's names of d's servers (tracer.Name of raft IDs 1..n).
func (d Deployment) ServerNames() []string {
	var ns []string
	for i := range d.Kit.Servers {
		ns = append(ns, tracer.Name(strconv.Itoa(i+1)))
	}
	return ns
}

// ConfigName is the TLC configuration of Antithesis's spec/ that d's stream is checked with
// (their Server sets are raft1..raft3 and raft1..raft5), "" for another size.
func (d Deployment) ConfigName() string {
	pv := ""
	if !d.PreVote {
		pv = "NoPV"
	}
	switch len(d.Kit.Servers) {
	case 3:
		return "RaftBinding" + pv + ".cfg"
	case 5:
		return "RaftBinding" + pv + "5.cfg"
	}
	return ""
}
