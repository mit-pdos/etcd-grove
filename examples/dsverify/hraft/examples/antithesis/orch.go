package antithesis

import (
	"time"

	"github.com/hashicorp/raft/examples/antithesis/tracer"
	"github.com/hashicorp/raft/examples/hraftnet"
	"github.com/hashicorp/raft/examples/hraftnet/service"
)

// admin is the driver's admin restricted to what the model has and the stage's scope (design note
// §4): forever, at most adminMs apart, a leadership transfer (to the server raft picks, or to a
// random one), at a random server or the leader one names; a snapshot too with ScopeSnapshots (H4).
// No membership change: the model's voter set is fixed. Every request waits for its answer
// (APITimeoutMs at most); its outcome does not matter.
func admin(d hraftnet.Deployment, adminMs uint64) {
	conns := hraftnet.ServerConns(d)
	n := uint64(len(conns))
	for {
		time.Sleep(time.Duration(hraftnet.Rnd(adminMs+1)) * time.Millisecond)
		j := hraftnet.AdminTarget(conns)
		method := "API.LeadershipTransfer"
		args := &service.AdminArgs{ID: "", Addr: ""}
		if tracer.ScopeSnapshots && hraftnet.Rnd(2) == 0 {
			method = "API.Snapshot"
		} else if hraftnet.Rnd(2) == 0 {
			s := 1 + hraftnet.Rnd(n)
			args = &service.AdminArgs{ID: string(hraftnet.ServerID(s)), Addr: string(hraftnet.ServerAddr(s))}
		}
		conns[j-1].Call(method, args, new(service.AdminReply), hraftnet.APITimeout())
	}
}

// Orch is the orchestrator machine's program: it returns at once if d is not well formed
// (WellFormed); otherwise it runs OrchRun with a random 1 to MaxOps operations per client and the
// driver's admin pause.
func Orch(d Deployment) {
	OrchRun(d, 1+hraftnet.Rnd(hraftnet.MaxOps), 0, hraftnet.AdminMs)
}

// OrchRun is the orchestrator (1 <= ops <= MaxOps): the restricted admin (a request at most
// adminMs apart), alone for warmMs, then remote.Check of ops operations per client (it panics if
// porcupine rejects the history: the driver's check). No configure step: every server bootstraps
// the whole cluster itself.
func OrchRun(d Deployment, ops uint64, warmMs uint64, adminMs uint64) {
	if !WellFormed(d) {
		return
	}
	Register()
	go admin(d.Cluster, adminMs)
	time.Sleep(time.Duration(warmMs) * time.Millisecond)
	hraftnet.RemoteCheck(d.Cluster, ops)
}

// Client is the program of the machine of d's client c: it returns at once if d is not well
// formed (WellFormed); otherwise it is the driver's client (hraftnet.Client, unchanged).
func Client(d Deployment, c uint64) {
	if !WellFormed(d) {
		return
	}
	hraftnet.Client(d.Cluster, c)
}
