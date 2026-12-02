// Package rserver is hraft's driver's restartable server machine (hraft_robust; notes/dsv-hraft.md,
// "hraft_robust"): hraftnet.Server's program over durable stores (package disk), for machines that
// crash and restart. A package of its own, so that hraftnet (the program of hraft_nocrash_robust,
// whose servers never crash) is unchanged: Server's unexported helpers (raftConfig, serverAddr,
// peers, bootConfiguration, listen, rnd, confAck) are copied here (helpers.go), unchanged.
package rserver

import (
	"io"
	"net/rpc"
	"time"

	"github.com/hashicorp/raft"
	"github.com/hashicorp/raft/examples/hraftnet"
	"github.com/hashicorp/raft/examples/hraftnet/disk"
	"github.com/hashicorp/raft/examples/hraftnet/rpctransport"
	"github.com/hashicorp/raft/examples/hraftnet/service"
	"github.com/mit-pdos/etcd-grove/examples/lib/durable"
)

// DataDir is a restartable server machine's data directory (the theorem's machines run ServerR
// over it): an empty root of its file system at its first start.
const DataDir = "/var/lib/hraft"

// n0File is the marker of a completed first start in dir: the first configuration's size, one
// byte, written last.
func n0File(dir string) string { return dir + "/n0" }

// readN0 is the size dir's marker holds, and true, or false if dir has no valid marker (no first
// start completed; a size from 1 to n, the number of servers, is valid).
func readN0(dir string, n uint64) (uint64, bool) {
	s, ok := durable.Read(n0File(dir))
	if !ok || len(s) != 1 {
		return 0, false
	}
	n0 := uint64(s[0])
	if n0 < 1 || n < n0 {
		return 0, false
	}
	return n0, true
}

// awaitConfDurable is awaitConf for a machine that persists the first configuration's size before
// it acknowledges it: it listens on addr (retrying a failed Listen) and answers each connection
// in turn. Until it knows n0 (known 0: a first start), the first size it reads (1 to n) is sent
// on ch, and acknowledged once persisted is closed (the marker written); from then on (or from the
// start, known the marker's size, on a restart) every connection whose byte is n0 is acknowledged
// (the orchestrator sends again until it has an answer, which a crash may have lost). A connection
// that fails, or whose byte is anything else, is closed without an answer.
func awaitConfDurable(addr string, n uint64, known uint64, ch chan uint64, persisted chan struct{}) {
	l := listen(addr)
	n0 := known
	for {
		c, err := l.Accept()
		if err != nil {
			continue
		}
		var b [1]byte
		if _, err := io.ReadFull(c, b[:]); err == nil {
			m := uint64(b[0])
			if n0 == 0 && 1 <= m && m <= n {
				ch <- m
				<-persisted
				n0 = m
			}
			if n0 != 0 && m == n0 {
				c.Write([]byte{confAck})
			}
		}
		c.Close()
	}
}

// ServerR is the program of the restartable machine of dep's server i (0 <= i <
// len(dep.Servers); raft server ID i+1), over its data directory dir: it returns at once if dep is
// not well formed (hraftnet.WellFormed) or i is not a server's index; otherwise it runs serverR.
func ServerR(dep hraftnet.Deployment, i uint64, dir string) {
	if !hraftnet.WellFormed(dep) || uint64(len(dep.Servers)) <= i {
		return
	}
	serverR(dep, i+1, dir)
}

// serverR is restartable server id's program (1 <= id <= len(dep.Servers)) in the well-formed
// deployment dep, over its data directory dir: hraftnet's server's, with raft's stores durable in
// dir (package disk) and RestoreCommittedLogs on or off at random (each start draws its own raft
// options).
//
// The first start (dir has no marker n0File): it waits for the first configuration's size n0,
// starts from empty stores (disk.Fresh, disk.FreshSnaps: whatever an earlier first start, cut
// short by a crash, wrote is overwritten), bootstraps servers 1..n0 as voters if it is one of them,
// and only then writes the marker and acknowledges n0. A crash before the marker repeats the
// first start, so a first start is all or nothing. A restart (a marker): the stores as dir holds
// them (disk.Open, disk.OpenSnaps), no bootstrap; it acknowledges the marker's size to an
// orchestrator that sends it again. Then, as Server: raft over the driver's transport, with a fresh
// register as its state machine (raft restores it from the latest snapshot and, with
// RestoreCommittedLogs, the committed entries after it), and its API, on one net/rpc server. It
// returns only if its raft configuration is invalid, a store's file does not decode, or raft does
// not start.
func serverR(dep hraftnet.Deployment, id uint64, dir string) {
	me := dep.Servers[id-1]
	n := uint64(len(dep.Servers))
	hraftnet.Register()
	conf := raftConfig(id)
	conf.RestoreCommittedLogs = rnd(2) == 0
	if err := raft.ValidateConfig(conf); err != nil {
		return
	}
	// The transport after n0 is known (on a first start, from the orchestrator): its RPCs' meaning
	// is the protocol of the drawn size (nothing listens before Accept, below).
	n0, ok := readN0(dir, n)
	var persisted chan struct{}
	if ok {
		go awaitConfDurable(me.Conf, n, n0, nil, nil)
	} else {
		ch := make(chan uint64, 1)
		persisted = make(chan struct{})
		go awaitConfDurable(me.Conf, n, 0, ch, persisted)
		n0 = <-ch
	}
	trans := rpctransport.New(serverAddr(id), peers(dep), time.Duration(hraftnet.RPCTimeoutMs)*time.Millisecond)
	srv := rpc.NewServer()
	if err := srv.Register(trans.Receiver()); err != nil {
		return
	}
	var d *disk.Disk
	var snaps *disk.Snaps
	if ok {
		var err error
		if d, err = disk.Open(dir); err != nil {
			return
		}
		if snaps, err = disk.OpenSnaps(dir); err != nil {
			return
		}
	} else {
		d = disk.Fresh(dir)
		snaps = disk.FreshSnaps(dir)
		if id <= n0 {
			if err := raft.BootstrapCluster(conf, d, d, snaps, trans, bootConfiguration(n0)); err != nil {
				return
			}
		}
		durable.Write(n0File(dir), string([]byte{byte(n0)}))
		close(persisted)
	}
	fsm := service.NewStore()
	r, err := raft.NewRaft(conf, fsm, d, d, snaps, trans)
	if err != nil {
		return
	}
	api := service.New(r, fsm, time.Duration(hraftnet.EnqueueMs)*time.Millisecond, time.Duration(hraftnet.FutureMs)*time.Millisecond)
	if err := srv.Register(api); err != nil {
		return
	}
	// Serve once both services are registered (kit change 6: a request that arrives before its
	// service is registered would be answered "can't find service"; peers and clients retry a
	// failed dial).
	go srv.Accept(listen(me.RPC))
	for {
		time.Sleep(time.Duration(hraftnet.IdleMs) * time.Millisecond)
	}
}
