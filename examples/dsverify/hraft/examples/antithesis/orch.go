package antithesis

import (
	"sync/atomic"
	"time"

	"github.com/goose-lang/primitive"
	"github.com/hashicorp/raft/examples/hraftnet"
	"github.com/hashicorp/raft/examples/hraftnet/rpctransport"
	"github.com/hashicorp/raft/examples/hraftnet/service"
	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
)

// Copies of the kit's unexported orchestrator helpers (kit.go), the admin restricted.

// opID is the 8-byte id of client c's operation seq (the kit's).
func opID(c uint64, seq uint64) []byte {
	x := c<<56 | seq%(1<<56)
	b := make([]byte, 8)
	for i := uint64(0); i < 8; i++ {
		b[i] = byte(x >> (56 - 8*i))
	}
	return b
}

// newGen is the kit's generator of nc clients' inputs: an append of a fresh element one time in
// two, else a read in one of the three ways.
func newGen(nc uint64) func(int) any {
	ctr := make([]*atomic.Uint64, nc)
	for i := uint64(0); i < nc; i++ {
		ctr[i] = new(atomic.Uint64)
	}
	return func(c int) any {
		n := primitive.RandomUint64()
		if n%2 == 0 {
			k := ctr[uint64(c)%nc].Add(1)
			return hraftnet.In{Put: true, Way: 0, V: string(opID(uint64(c), k))}
		}
		return hraftnet.In{Put: false, Way: (n / 2) % 3, V: ""}
	}
}

func apiTimeout() time.Duration { return time.Duration(hraftnet.APITimeoutMs) * time.Millisecond }

func serverConns(d hraftnet.Deployment) []*rpctransport.Conn {
	var cs []*rpctransport.Conn
	for _, s := range d.Servers {
		cs = append(cs, rpctransport.NewConn(s.RPC))
	}
	return cs
}

// adminTarget is the kit's: a random server, or, one time in two, the leader it names.
func adminTarget(conns []*rpctransport.Conn) uint64 {
	n := uint64(len(conns))
	j := 1 + rnd(n)
	if rnd(2) == 0 {
		return j
	}
	st := new(service.StatusReply)
	if conns[j-1].Call("API.Status", &service.AdminArgs{ID: "", Addr: ""}, st, apiTimeout()) != rpctransport.CallOK {
		return j
	}
	if st.Leader {
		return j
	}
	for i := uint64(1); i <= n; i++ {
		if string(serverID(i)) == st.LeaderID {
			return i
		}
	}
	return j
}

// admin is the kit's admin restricted to what the model has (design note §4): forever, at most
// pauseMs apart, a leadership transfer (to the server raft picks, or to a random one) or a
// snapshot, at a random server or the leader one names. No membership change: the model's voter
// set is fixed.
func admin(d hraftnet.Deployment, pauseMs uint64) {
	conns := serverConns(d)
	n := uint64(len(conns))
	for {
		time.Sleep(time.Duration(rnd(pauseMs+1)) * time.Millisecond)
		j := adminTarget(conns)
		method := "API.Snapshot"
		args := &service.AdminArgs{ID: "", Addr: ""}
		if rnd(2) == 0 {
			method = "API.LeadershipTransfer"
			if rnd(2) == 0 {
				s := 1 + rnd(n)
				args = &service.AdminArgs{ID: string(serverID(s)), Addr: string(serverAddr(s))}
			}
		}
		conns[j-1].Call(method, args, new(service.AdminReply), apiTimeout())
	}
}

// Orch is the orchestrator's program: the restricted admin (a request at most adminMs apart),
// alone for warmMs, then remote.Check of ops operations per client (it panics if porcupine
// rejects the history). No configure step: every server bootstraps the whole cluster itself.
func Orch(d Deployment, ops uint64, warmMs uint64, adminMs uint64) {
	if !hraftnet.WellFormed(d.Kit) {
		return
	}
	hraftnet.Register()
	go admin(d.Kit, adminMs)
	time.Sleep(time.Duration(warmMs) * time.Millisecond)
	remote.Check(hraftnet.Model(), d.Kit.Clients, hraftnet.Codec(), newGen(uint64(len(d.Kit.Clients))), int(ops),
		time.Duration(hraftnet.AttemptMs)*time.Millisecond)
}
