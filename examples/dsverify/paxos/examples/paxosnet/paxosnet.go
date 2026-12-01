// Package paxosnet is a write-once register decided by xiang90/paxos (dsverify-lab's paxos-net-3
// fork) over TCP (Go's net package), whose clients each run on a machine of their own, checked by
// porcupine on an orchestrator machine (examples/lib/remote). A deployment d (Deployment,
// deployment.go: 1 to MaxAcceptors acceptors, 0 to MaxLearners learners and 1 to MaxClients clients,
// at the addresses d gives) has one machine per acceptor, per learner and per client and the
// orchestrator's, each running one of four programs, which receive d and first check it
// (WellFormed), returning at once if it fails:
//
//   - the orchestrator (Orch): remote.Check of the clients' proposals, 1 to Ops each (a number drawn
//     at random; Ops is 1, since a client proposes once), made at the clients' own machines, against
//     the write-once register with pending proposals (Model): it panics unless porcupine accepts the
//     history;
//   - client c's machine, 0 <= c < len(d.Clients) (Client): its own node of the paxos deployment
//     (paxos.NewNetCluster: its proposer 1001+c and its box 3001+c, at d.Clients[c].Paxos), made
//     once, then remote.ServeClient at d.Clients[c].Serve, whose operation waits a random 0 to
//     StaggerMs, then proposes the input over that node and waits up to ProposeWaitMs for a learner's
//     report;
//   - acceptor i's machine, 0 <= i < len(d.Acceptors) (Acceptor): paxos acceptor i+1 at
//     d.Acceptors[i] (paxos.RunServer), forever;
//   - learner j's machine, 0 <= j < len(d.Learners) (Learner): paxos learner 2001+j at d.Learners[j]
//     (paxos.RunServer), which reports what it learns to every client's box, forever.
//
// The workload. Client c proposes once, the value "v<c+1>" (c+1 in decimal: different clients
// propose different values). A proposal whose call fails, or that learns nothing in time, has an
// unknown outcome (Out{Unknown: true}): it may have taken effect, may take effect later, or never.
//
// What porcupine is asked to accept. The model (Model) accepts a history only if its operations can
// be put in one order, consistent with real time (an operation that returned before another was
// called comes first), in which the first proposal to take effect decides the register's value and
// every answered proposal returns the decided value, and every proposal of unknown outcome takes
// effect once, at some point after its call, or never. So two answered proposals that return
// different values, or a proposal that returns a value nobody proposed, or one proposed only after
// it returned, are rejected.
//
// Faults (lost, late, cut connections, refused dials) come from the network; nothing here makes
// any. Time is not modeled in the theorem: the timeouts, sleeps and poll counts only shape the runs
// of the tests.
//
// (dsverify-lab's kit ran its clients on one client node with its own driver, recorder and
// write-once checker; here they are remote's, lintest's and porcupine's.)
package paxosnet

import (
	"math/rand"
	"time"

	"github.com/anishathalye/porcupine"
	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
	"github.com/xiang90/paxos"
)

// The workload's constants: at most Ops operations per client (a client proposes once), how long
// a proposal waits to learn its outcome, and the bound on a client's random wait before it
// proposes (so that some proposers find a value already accepted and must adopt it).
const (
	Ops           uint64 = 1
	ProposeWaitMs uint64 = 10000
	StaggerMs     uint64 = 1000
)

// AttemptMs bounds one call between the orchestrator and a client machine: a client's stagger
// and its proposal's wait, with time to spare.
const AttemptMs uint64 = 15000

// Out is a proposal's output: the decided value it learned, or Unknown (its outcome is unknown).
type Out struct {
	Unknown bool
	V       string
}

// State is the model's state: whether a value is known to be decided (Known, Val), and the
// proposals of unknown outcome (Pend; each may still take effect, once, or never). With Known it
// stands for the configurations (Val decided, some of Pend still pending); without, for nothing
// decided and all of Pend pending, or one x of Pend decided and some of the others pending.
type State struct {
	Known bool
	Val   string
	Pend  []string
}

// push is p with v added, in a new slice (states are never written).
func push(p []string, v string) []string {
	q := make([]string, len(p)+1)
	copy(q, p)
	q[len(p)] = v
	return q
}

// has reports whether v is in p.
func has(p []string, v string) bool {
	for i := 0; i < len(p); i++ {
		if p[i] == v {
			return true
		}
	}
	return false
}

// erase is p without its first v, in a new slice.
func erase(p []string, v string) []string {
	q := make([]string, 0, len(p))
	found := false
	for i := 0; i < len(p); i++ {
		if !found && p[i] == v {
			found = true
		} else {
			q = append(q, p[i])
		}
	}
	return q
}

// step is the model's step: a proposal of unknown outcome is pending; an answered proposal of in
// that learned v is one at a configuration where v is decided (already, or by in itself, or by a
// pending proposal of v taking effect first).
func step(s State, in string, o Out) (bool, State) {
	if o.Unknown {
		return true, State{Known: s.Known, Val: s.Val, Pend: push(s.Pend, in)}
	}
	if s.Known {
		if o.V == s.Val {
			return true, s
		}
		return false, s
	}
	if o.V == in {
		return true, State{Known: true, Val: in, Pend: s.Pend}
	}
	if has(s.Pend, o.V) {
		return true, State{Known: true, Val: o.V, Pend: erase(s.Pend, o.V)}
	}
	return false, s
}

// equal reports whether a and b are the same state (as values: the same pending list).
func equal(a State, b State) bool {
	if a.Known != b.Known || a.Val != b.Val || len(a.Pend) != len(b.Pend) {
		return false
	}
	for i := 0; i < len(a.Pend); i++ {
		if a.Pend[i] != b.Pend[i] {
			return false
		}
	}
	return true
}

// Model is the write-once register with pending proposals (linkv's pending-writes model of the
// register: every proposal is a write), as a porcupine model. Inputs are strings, outputs Outs.
func Model() porcupine.Model {
	return porcupine.Model{
		Init: func() any { return State{} },
		Step: func(state, input, output any) (bool, any) {
			ok, s := step(state.(State), input.(string), output.(Out))
			return ok, s
		},
		Equal: func(a, b any) bool { return equal(a.(State), b.(State)) },
	}
}

// Codec is the register's codec: an input as its bytes, an output as one byte (1: unknown) and
// the value's bytes.
func Codec() remote.Codec {
	return remote.Codec{
		EncIn: func(in any) []byte {
			return []byte(in.(string))
		},
		DecIn: func(b []byte) (any, bool) {
			return string(b), true
		},
		EncOut: func(out any) []byte {
			o := out.(Out)
			b := make([]byte, 1, 1+len(o.V))
			if o.Unknown {
				b[0] = 1
			}
			return append(b, []byte(o.V)...)
		},
		DecOut: func(b []byte) (any, bool) {
			if len(b) < 1 || b[0] > 1 {
				return nil, false
			}
			return Out{Unknown: b[0] == 1, V: string(b[1:])}, true
		},
		IsRead:    func(in any) bool { return false },
		Unknown:   func(in any) any { return Out{Unknown: true} },
		IsUnknown: func(out any) bool { return out.(Out).Unknown },
	}
}

// digit is n's last decimal digit.
func digit(n uint64) string {
	return string([]byte{byte('0' + n%10)})
}

// digits is n in decimal.
func digits(n uint64) string {
	if n < 10 {
		return digit(n)
	}
	return digits(n/10) + digit(n)
}

// Gen is client c's input: "v<c+1>", c+1 in decimal ("v1" .. "v4" for the first four clients, as
// before the deployment value), different for different clients.
func Gen(c int) any {
	return "v" + digits(uint64(c)+1)
}

// attempt is AttemptMs as a duration.
func attempt() time.Duration {
	return time.Duration(AttemptMs) * time.Millisecond
}

// serveAddrs is the clients' serve addresses, client c's at index c (remote.Check's).
func serveAddrs(d Deployment) []string {
	var as []string
	for _, c := range d.Clients {
		as = append(as, c.Serve)
	}
	return as
}

// Orch is the orchestrator machine's program: it returns at once if d is not well formed
// (WellFormed); otherwise it draws each client's number of operations, 1 to Ops, and checks the
// clients' proposals (remote.Check panics unless porcupine accepts the history).
func Orch(d Deployment) {
	if !WellFormed(d) {
		return
	}
	remote.Check(Model(), serveAddrs(d), Codec(), Gen, 1+rand.Intn(int(Ops)), attempt())
}

// Client is the program of the machine of d's client c (0 <= c < len(d.Clients)): it returns at
// once if d is not well formed (WellFormed) or c is not a client's index; otherwise it runs
// runClient.
func Client(d Deployment, c uint64) {
	if !WellFormed(d) || uint64(len(d.Clients)) <= c {
		return
	}
	runClient(d, c)
}

// runClient is client c's program in the well-formed deployment d: its own node of the paxos
// deployment, served at d.Clients[c].Serve; its operation waits a random 0 to StaggerMs, then
// proposes. The node is made once, before serving (remote.ServeClient's newClient may be called any
// number of times as far as its contract says, and a second node of client c would reuse its
// proposer's proposal numbers).
func runClient(d Deployment, c uint64) {
	cl := paxos.NewNetCluster(PaxosAddrs(d), c, uint64(len(d.Acceptors)), uint64(len(d.Learners)),
		uint64(len(d.Clients)))
	newClient := func(id int) any {
		return cl
	}
	op := func(sys any, in any) any {
		time.Sleep(time.Duration(rand.Intn(int(StaggerMs)+1)) * time.Millisecond)
		v, ok := sys.(*paxos.NetCluster).Propose(c, in.(string), ProposeWaitMs)
		if !ok {
			return Out{Unknown: true}
		}
		return Out{V: v}
	}
	remote.ServeClient(int(c), d.Clients[c].Serve, newClient, op, Codec(), attempt())
}

// Acceptor is the program of the machine of d's acceptor i (0 <= i < len(d.Acceptors)): it returns
// at once if d is not well formed (WellFormed) or i is not an acceptor's index; otherwise it runs
// paxos acceptor i+1 at d.Acceptors[i] (paxos.RunServer's node i+1) and never returns.
func Acceptor(d Deployment, i uint64) {
	if !WellFormed(d) || uint64(len(d.Acceptors)) <= i {
		return
	}
	paxos.RunServer(PaxosAddrs(d), 1+i, uint64(len(d.Acceptors)), uint64(len(d.Learners)),
		uint64(len(d.Clients)))
}

// Learner is the program of the machine of d's learner j (0 <= j < len(d.Learners)): it returns at
// once if d is not well formed (WellFormed) or j is not a learner's index; otherwise it runs paxos
// learner 2001+j at d.Learners[j] (paxos.RunServer's node nA+1+j) and never returns.
func Learner(d Deployment, j uint64) {
	if !WellFormed(d) || uint64(len(d.Learners)) <= j {
		return
	}
	paxos.RunServer(PaxosAddrs(d), uint64(len(d.Acceptors))+1+j, uint64(len(d.Acceptors)),
		uint64(len(d.Learners)), uint64(len(d.Clients)))
}
