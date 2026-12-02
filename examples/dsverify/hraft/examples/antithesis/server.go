package antithesis

import (
	"net/rpc"
	"time"

	"github.com/hashicorp/raft"
	"github.com/hashicorp/raft/examples/antithesis/tracer"
	"github.com/hashicorp/raft/examples/hraftnet"
	"github.com/hashicorp/raft/examples/hraftnet/rpctransport"
	"github.com/hashicorp/raft/examples/hraftnet/service"
)

// Timing is raft's timers for a run. The driver's (50 ms heartbeat and election timeouts and lease,
// 5 ms commit timeout) make a leader send an AppendEntries to every follower every 5-10 ms, each
// four reports; TLC's 65,535 states per behaviour bound a stream's length, so the harness slows
// them down (Antithesis's server: 2 s, commit timeout 500 ms).
type Timing struct {
	Heartbeat time.Duration // heartbeat and election timeouts, and the leader lease
	Commit    time.Duration // the commit timeout
}

// The timers of the verified program (the runner's defaults).
const (
	HeartbeatMs uint64 = 300
	CommitMs    uint64 = 50
)

// DefaultTiming is the verified program's timers.
func DefaultTiming() Timing {
	return Timing{Heartbeat: time.Duration(HeartbeatMs) * time.Millisecond,
		Commit: time.Duration(CommitMs) * time.Millisecond}
}

// The tracer's report calls: a call's wait for the collector's answer, and the wait before a
// failed call is resent.
const (
	ReportTimeoutMs uint64 = 2000
	ReportRetryMs   uint64 = 5
)

// ReportTimeout is ReportTimeoutMs as a duration.
func ReportTimeout() time.Duration { return time.Duration(ReportTimeoutMs) * time.Millisecond }

// ReportRetry is ReportRetryMs as a duration.
func ReportRetry() time.Duration { return time.Duration(ReportRetryMs) * time.Millisecond }

// NoSnapshotThreshold is raft's SnapshotThreshold with ScopeSnapshots off: more entries than any
// log holds (and the snapshot store refuses to make one anyway).
const NoSnapshotThreshold uint64 = 1 << 62

// raftConfig is server id's raft configuration: the run's timers, pre-vote, a removed server
// keeps running (no server is removed), at random how many entries one AppendEntries carries (1,
// or up to upstream's default 64), RestoreCommittedLogs off (the model's restart has commit 0:
// design note §2), and no snapshots (tracer.ScopeSnapshots: the threshold is never reached).
func raftConfig(id uint64, tm Timing, preVote bool) *raft.Config {
	conf := raft.DefaultConfig()
	conf.LocalID = hraftnet.ServerID(id)
	conf.HeartbeatTimeout = tm.Heartbeat
	conf.ElectionTimeout = tm.Heartbeat
	conf.LeaderLeaseTimeout = tm.Heartbeat
	conf.CommitTimeout = tm.Commit
	conf.ShutdownOnRemove = false
	conf.SnapshotThreshold = NoSnapshotThreshold
	conf.SnapshotInterval = 10 * time.Second
	conf.TrailingLogs = 32
	if hraftnet.Rnd(2) == 0 {
		conf.MaxAppendEntries = 1
	}
	conf.RestoreCommittedLogs = false
	conf.PreVoteDisabled = !preVote
	return conf
}

// Server is the program of the machine of d's server i (0 <= i < len(d.Cluster.Servers); raft server
// ID i+1), a machine that never crashes: it returns at once if d is not well formed (WellFormed) or
// i is not a server's index; otherwise it runs server.
func Server(d Deployment, i uint64) {
	if !WellFormed(d) || uint64(len(d.Cluster.Servers)) <= i {
		return
	}
	server(d, i+1)
}

// server is server id's program (1 <= id <= len(d.Cluster.Servers)) in the well-formed deployment d:
// raft over in-memory log and stable stores, bootstrapped with every server as a voter (through
// the stores themselves, unreported), and no snapshot store (tracer.NoSnapshots), with the driver's
// list as its state machine, over the driver's net/rpc transport, every step at raft's stores, state
// machine, transport and role reported to the collector (package tracer: its boot first, what the
// stores hold, then each step acknowledged before raft goes on), and its raft RPCs and its API
// served on one net/rpc server at its RPC address. It returns only if its raft configuration is
// invalid or raft does not start.
func server(d Deployment, id uint64) {
	Register()
	n := uint64(len(d.Cluster.Servers))
	me := d.Cluster.Servers[id-1]
	conf := raftConfig(id, DefaultTiming(), d.PreVote)
	if err := raft.ValidateConfig(conf); err != nil {
		return
	}
	logs := raft.NewInmemStore()
	stable := raft.NewInmemStore()
	snaps := tracer.NoSnapshots()
	inner := rpctransport.New(hraftnet.ServerAddr(id), hraftnet.Peers(d.Cluster), time.Duration(hraftnet.RPCTimeoutMs)*time.Millisecond)
	srv := rpc.NewServer()
	if err := srv.Register(inner.Receiver()); err != nil {
		return
	}
	if err := raft.BootstrapCluster(conf, logs, stable, snaps, inner, hraftnet.BootConfiguration(n)); err != nil {
		return
	}
	t := tracer.New(tracer.NewSink(id, tracer.Name(string(hraftnet.ServerID(id))), 1,
		tracer.NewRPCSender(d.Collector, ReportTimeout(), ReportRetry())))
	t.Boot(stable, logs)
	fsm := service.NewStore()
	r, err := raft.NewRaft(conf, t.FSM(fsm), t.Logs(logs), t.Stable(stable), snaps, t.Transport(inner))
	if err != nil {
		return
	}
	t.Attach(r)
	api := service.New(r, fsm, time.Duration(hraftnet.EnqueueMs)*time.Millisecond, time.Duration(hraftnet.FutureMs)*time.Millisecond)
	if err := srv.Register(api); err != nil {
		return
	}
	go srv.Accept(hraftnet.Listen(me.RPC))
	for {
		time.Sleep(time.Duration(hraftnet.IdleMs) * time.Millisecond)
	}
}
