package antithesis

import (
	"net"
	"net/rpc"
	"strconv"
	"time"

	"github.com/goose-lang/primitive"
	"github.com/hashicorp/raft"
	"github.com/hashicorp/raft/examples/antithesis/tracer"
	"github.com/hashicorp/raft/examples/hraftnet"
	"github.com/hashicorp/raft/examples/hraftnet/disk"
	"github.com/hashicorp/raft/examples/hraftnet/rpctransport"
	"github.com/hashicorp/raft/examples/hraftnet/service"
	"github.com/mit-pdos/etcd-grove/examples/lib/durable"
)

// Timing is raft's timers for a run. The kit's (50 ms heartbeat and election timeouts and lease,
// 5 ms commit timeout) make a leader send an AppendEntries to every follower every 5-10 ms, each
// four reports; TLC's 65,535 states per behaviour bound a stream's length, so the harness slows
// them down (Antithesis's server: 2 s, commit timeout 500 ms).
type Timing struct {
	Heartbeat time.Duration // heartbeat and election timeouts, and the leader lease
	Commit    time.Duration // the commit timeout
}

// rnd is a number below n, at random (rserver's).
func rnd(n uint64) uint64 {
	return primitive.RandomUint64() % n
}

// serverID is server s's raft ID and its raft address (the kit's: its number in decimal).
func serverID(s uint64) raft.ServerID { return raft.ServerID(strconv.Itoa(int(s))) }

func serverAddr(s uint64) raft.ServerAddress { return raft.ServerAddress(strconv.Itoa(int(s))) }

// peers is every server's net/rpc address in d, by raft address (rserver's).
func peers(d hraftnet.Deployment) map[raft.ServerAddress]string {
	ps := make(map[raft.ServerAddress]string)
	for i, s := range d.Servers {
		ps[serverAddr(uint64(i)+1)] = s.RPC
	}
	return ps
}

// bootConfiguration is the first configuration: servers 1..n, voters.
func bootConfiguration(n uint64) raft.Configuration {
	var servers []raft.Server
	for i := uint64(1); i <= n; i++ {
		servers = append(servers, raft.Server{Suffrage: raft.Voter, ID: serverID(i), Address: serverAddr(i)})
	}
	return raft.Configuration{Servers: servers}
}

// raftConfig is rserver's configuration of server id (random snapshot threshold, trailing logs
// and batch size), with the run's timers, pre-vote and RestoreCommittedLogs off (the model's
// restart has commit 0: design note §2).
func raftConfig(id uint64, tm Timing, preVote bool) *raft.Config {
	conf := raft.DefaultConfig()
	conf.LocalID = serverID(id)
	conf.HeartbeatTimeout = tm.Heartbeat
	conf.ElectionTimeout = tm.Heartbeat
	conf.LeaderLeaseTimeout = tm.Heartbeat
	conf.CommitTimeout = tm.Commit
	conf.ShutdownOnRemove = false
	conf.SnapshotThreshold = 4 + rnd(16)
	conf.SnapshotInterval = 10 * time.Millisecond
	conf.TrailingLogs = []uint64{1, 4, 32}[rnd(3)]
	if rnd(2) == 0 {
		conf.MaxAppendEntries = 1
	}
	conf.RestoreCommittedLogs = false
	conf.PreVoteDisabled = !preVote
	return conf
}

// listen listens at addr, retrying a failed Listen.
func listen(addr string) net.Listener {
	l, err := net.Listen("tcp", addr)
	for err != nil {
		time.Sleep(time.Duration(hraftnet.RetryMs) * time.Millisecond)
		l, err = net.Listen("tcp", addr)
	}
	return l
}

func markerFile(dir string) string { return dir + "/n0" }
func genFile(dir string) string    { return dir + "/gen" }

// nextGen is the generation of this start: one more than the last one dir records (0 if none),
// written durably before anything is reported.
func nextGen(dir string) uint64 {
	g := uint64(0)
	if s, ok := durable.Read(genFile(dir)); ok {
		if v, err := strconv.ParseUint(s, 10, 64); err == nil {
			g = v
		}
	}
	g++
	durable.Write(genFile(dir), strconv.FormatUint(g, 10))
	return g
}

// Server is the machine program of d's server i (raft ID i+1) over its data directory dir:
// rserver's serverR with every server bootstrapped and reports to the collector.
//
// First start (dir has no marker): fresh stores, raft.BootstrapCluster of servers 1..n through
// the raw stores (unreported), then the marker. A crash before the marker repeats the first
// start. Then, on every start: the generation (nextGen), the boot report (what the stores hold:
// on a first start the bootstrapped state, the model's Init), NewRaft over the wrapped stores,
// state machine and transport, Attach, and the API. It returns only if raft cannot start or a
// store's file does not decode.
func Server(d Deployment, i uint64, dir string, tm Timing) {
	if !hraftnet.WellFormed(d.Kit) || uint64(len(d.Kit.Servers)) <= i {
		return
	}
	id := i + 1
	n := uint64(len(d.Kit.Servers))
	me := d.Kit.Servers[id-1]
	conf := raftConfig(id, tm, d.PreVote)
	if err := raft.ValidateConfig(conf); err != nil {
		panic("antithesis: " + err.Error())
	}
	inner := rpctransport.New(serverAddr(id), peers(d.Kit), time.Duration(hraftnet.RPCTimeoutMs)*time.Millisecond)
	srv := rpc.NewServer()
	if err := srv.Register(inner.Receiver()); err != nil {
		return
	}
	var st *disk.Disk
	var snaps *disk.Snaps
	if _, ok := durable.Read(markerFile(dir)); ok {
		var err error
		if st, err = disk.Open(dir); err != nil {
			panic("antithesis: " + err.Error())
		}
		if snaps, err = disk.OpenSnaps(dir); err != nil {
			panic("antithesis: " + err.Error())
		}
	} else {
		st = disk.Fresh(dir)
		snaps = disk.FreshSnaps(dir)
		if err := raft.BootstrapCluster(conf, st, st, snaps, inner, bootConfiguration(n)); err != nil {
			panic("antithesis: bootstrap: " + err.Error())
		}
		durable.Write(markerFile(dir), string([]byte{byte(n)}))
	}
	gen := nextGen(dir)
	t := tracer.New(tracer.NewSink(tracer.Name(string(serverID(id))), gen,
		tracer.NewRPCSender(d.Collector, 2*time.Second, 5*time.Millisecond)))
	t.Boot(st, st, snaps)
	fsm := service.NewStore()
	r, err := raft.NewRaft(conf, t.FSM(fsm), t.Logs(st), t.Stable(st), t.Snaps(snaps), t.Transport(inner))
	if err != nil {
		panic("antithesis: NewRaft: " + err.Error())
	}
	t.Attach(r)
	api := service.New(r, fsm, time.Duration(hraftnet.EnqueueMs)*time.Millisecond, time.Duration(hraftnet.FutureMs)*time.Millisecond)
	if err := srv.Register(api); err != nil {
		return
	}
	go srv.Accept(listen(me.RPC))
	for {
		time.Sleep(time.Duration(hraftnet.IdleMs) * time.Millisecond)
	}
}
