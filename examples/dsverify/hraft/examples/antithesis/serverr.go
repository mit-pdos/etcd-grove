//go:build !goose

package antithesis

import (
	"net/rpc"
	"strconv"
	"time"

	"github.com/hashicorp/raft"
	"github.com/hashicorp/raft/examples/antithesis/tracer"
	"github.com/hashicorp/raft/examples/hraftnet"
	"github.com/hashicorp/raft/examples/hraftnet/disk"
	"github.com/hashicorp/raft/examples/hraftnet/rpctransport"
	"github.com/hashicorp/raft/examples/hraftnet/service"
	"github.com/mit-pdos/etcd-grove/examples/lib/durable"
)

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

// ServerR (stage H0's server, for the runner's crash runs; not in the verified program until
// H3) is the machine program of d's server i (raft ID i+1) over its data directory dir:
// rserver's serverR with every server bootstrapped and reports to the collector.
//
// No snapshots (as the verified Server: tracer.ScopeSnapshots). First start (dir has no marker): fresh stores, raft.BootstrapCluster of servers 1..n through
// the raw stores (unreported), then the marker. A crash before the marker repeats the first
// start. Then, on every start: the generation (nextGen), the boot report (what the stores hold:
// on a first start the bootstrapped state, the model's Init), NewRaft over the wrapped stores,
// state machine and transport, Attach, and the API. It returns only if raft cannot start or a
// store's file does not decode.
func ServerR(d Deployment, i uint64, dir string, tm Timing) {
	if !hraftnet.WellFormed(d.Cluster) || uint64(len(d.Cluster.Servers)) <= i {
		return
	}
	id := i + 1
	n := uint64(len(d.Cluster.Servers))
	me := d.Cluster.Servers[id-1]
	conf := raftConfig(id, tm, d.PreVote)
	if err := raft.ValidateConfig(conf); err != nil {
		panic("antithesis: " + err.Error())
	}
	Register()
	inner := rpctransport.New(hraftnet.ServerAddr(id), hraftnet.Peers(d.Cluster), time.Duration(hraftnet.RPCTimeoutMs)*time.Millisecond)
	srv := rpc.NewServer()
	if err := srv.Register(inner.Receiver()); err != nil {
		return
	}
	var st *disk.Disk
	if _, ok := durable.Read(markerFile(dir)); ok {
		var err error
		if st, err = disk.Open(dir); err != nil {
			panic("antithesis: " + err.Error())
		}
	} else {
		st = disk.Fresh(dir)
		if err := raft.BootstrapCluster(conf, st, st, tracer.NoSnapshots(), inner, hraftnet.BootConfiguration(n)); err != nil {
			panic("antithesis: bootstrap: " + err.Error())
		}
		durable.Write(markerFile(dir), string([]byte{byte(n)}))
	}
	gen := nextGen(dir)
	t := tracer.New(tracer.NewSink(id, tracer.Name(string(hraftnet.ServerID(id))), gen,
		tracer.NewRPCSender(d.Collector, ReportTimeout(), ReportRetry())))
	t.Boot(st, st)
	fsm := service.NewStore()
	r, err := raft.NewRaft(conf, t.FSM(fsm), t.Logs(st), t.Stable(st), tracer.NoSnapshots(), t.Transport(inner))
	if err != nil {
		panic("antithesis: NewRaft: " + err.Error())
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
