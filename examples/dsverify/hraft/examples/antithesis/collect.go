package antithesis

import (
	"net/rpc"
	"time"

	"github.com/hashicorp/raft/examples/antithesis/check"
	"github.com/hashicorp/raft/examples/antithesis/tracer"
	"github.com/hashicorp/raft/examples/antithesis/collector"
	"github.com/hashicorp/raft/examples/hraftnet"
)

// ServerNames is the checker's names of d's servers (tracer.Name of raft IDs 1..n), in order.
func ServerNames(d Deployment) []string {
	var ns []string
	for i := uint64(1); i <= uint64(len(d.Cluster.Servers)); i++ {
		ns = append(ns, tracer.Name(string(hraftnet.ServerID(i))))
	}
	return ns
}

// CheckConfig is the checker's configuration for d: Server the servers' names, Nil "", PreVote
// as the run has it, Snapshots TRUE (as every configuration of Antithesis's spec/; this stage takes
// none).
func CheckConfig(d Deployment) *check.Config {
	return check.NewConfig(ServerNames(d), "", d.PreVote, true)
}

// Collector is the collector machine's program: it returns at once if d is not well formed
// (WellFormed); otherwise it runs Collect with no dump.
func Collector(d Deployment) {
	Collect(d, nil)
}

// Collect is the collector (package collector) of d's servers, checking every report with the
// checker of CheckConfig(d) (it panics if the checker rejects the stream or finds an invariant
// broken), served at d.Collector; dump (the runner's, nil in the verified program) is told each
// accepted report. It never returns, unless d is not well formed or the collector cannot be
// registered.
func Collect(d Deployment, dump collector.Dump) {
	if !WellFormed(d) {
		return
	}
	Register()
	s := collector.New(uint64(len(d.Cluster.Servers)), CheckConfig(d), dump)
	srv := rpc.NewServer()
	if err := srv.Register(s); err != nil {
		return
	}
	go srv.Accept(hraftnet.Listen(d.Collector))
	for {
		time.Sleep(time.Duration(hraftnet.IdleMs) * time.Millisecond)
	}
}
