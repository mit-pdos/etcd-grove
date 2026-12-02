// Package gryffnet is our driver of Gryff (dsverify-lab's gryff-bump-1 fork, notes/dsv-gryff.md,
// notes/gryff-plain-plan.md) as an instance of examples/lib/remote: Gryff (its replicas in proxy
// mode, registered with Gryff's master over net/rpc) over TCP (Go's net package), an int64
// register with compare-and-swap whose clients each run on a machine of their own, checked by
// porcupine on an orchestrator machine. Every machine's program is an entry point of this package
// applied to the deployment (Deployment, deployment.go), which it checks first (WellFormed),
// returning at once on a malformed one:
//
//   - the orchestrator (Orch(d)): remote.Check of the clients' operations, made at the clients'
//     own machines (d.Clients), 1 to K each (drawn at random), against the register with pending
//     operations (Model, model.go), run to completion; it panics unless porcupine accepts the
//     history;
//   - client c's machine (Client(d, c)): remote.ServeClient at d.Clients[c], whose operation is
//     client c's Read, Write or RMW (a compare-and-swap) sent to its replica, d.Replicas[c mod
//     len(d.Replicas)] (Op), as Gryff's own client sends it in proxy mode;
//   - the master's machine (Master(d)): Gryff's master for len(d.Replicas) replicas, listening at
//     d.Master's port;
//   - replica i's machine (Replica(d, i)): registers d.Replicas[i] with the master, then runs a Gryff
//     replica (its peers and clients at d.Replicas[i]'s port, net/rpc at RPCAddr's).
//
// What porcupine accepts (Model): the operations' history is that of one int64 register, from 0,
// with Read, Write(A) and CAS(A, B) (set B if the value is A; its reply does not say whether it
// swapped), in an order consistent with real time (an operation that returned before another was
// called comes first), in which every answered Read returns the value at its point; a Write or CAS
// whose outcome is unknown (its call failed, or got no reply) takes effect once, at some point
// after its call, or never; a Read of unknown outcome constrains nothing. Values are distinct per
// client and operation (Gen), so a Read of a value nobody wrote, of an overwritten value, or of 0
// after an answered write is rejected.
//
// (dsverify-lab's kit ran each client on a node of its own with its own driver, recorder and
// checker, the lab's Remote; here they are remote's, lintest's and porcupine's, and the model's
// pending operations are kept by the model itself.)
package gryffnet

import (
	"bufio"
	"encoding/binary"
	"math/rand"
	"net"
	"net/rpc"
	"strings"
	"sync"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
	"gryff/src/clientproto"
	"gryff/src/gryff"
	"gryff/src/gryffproto"
	"gryff/src/masterlib"
	"gryff/src/serverlib"
	"gryff/src/state"
)

// The configuration (the lab's kit.toml): K operations per client at most, the register's key,
// the replicas' timeouts, a client's dial limit, and the clients' start (every client waits
// StartMs for the replicas to register with the master and connect to each other; clients 2p and
// 2p+1 then start together, p * StaggerMs later).
const (
	K               uint64 = 4
	Key             uint64 = 0
	ShortcircuitMs  uint64 = 100
	FastOverwriteMs uint64 = 100
	ForceWriteMs    uint64 = 100
	DialMs          uint64 = 3000
	StartMs         uint64 = 4000
	StaggerMs       uint64 = 300
)

// CallMs bounds one call between the orchestrator and a client machine (the lab's CallMs): a
// client's start and its operation, with time to spare.
const CallMs uint64 = 20000

// val is the value of client c's j-th operation, distinct for every (c, j) and never 0 (the
// register's initial value).
func val(c uint64, j uint64) int64 {
	return int64(100*(c+1) + j)
}

// Gen is client c's j-th input: a write of its own value, a read, a compare-and-swap that expects
// the client's own write, a read (and so on, every four operations). Clients 2p and 2p+1 start
// together: of their two concurrent writes, the later one's client swaps. Every value is distinct
// and non-zero.
func Gen(c uint64, j uint64) In {
	if j%4 == 0 {
		return In{Op: OpWrite, A: val(c, j), B: 0}
	}
	if j%4 == 2 {
		return In{Op: OpCAS, A: val(c, j-2), B: val(c, j)}
	}
	return In{Op: OpRead, A: 0, B: 0}
}

// gens numbers each client's inputs (remote's gen takes only the client).
type gens struct {
	mu *sync.Mutex
	n  []uint64
}

// next is client c's next input (Gen(c, j) for its j-th call). A c outside the clients (remote's
// gen contract allows any non-negative id) gets Gen(c, 0).
func (g *gens) next(c int) any {
	j := uint64(0)
	g.mu.Lock()
	if 0 <= c && c < len(g.n) {
		j = g.n[c]
		g.n[c] = j + 1
	}
	g.mu.Unlock()
	return Gen(uint64(c), j)
}

// attempt is CallMs as a duration.
func attempt() time.Duration {
	return time.Duration(CallMs) * time.Millisecond
}

// Orch is the orchestrator's program on deployment d (nothing if d is not WellFormed): it draws
// each client's number of operations, 1 to K, and panics unless porcupine accepts the history of
// the clients' operations.
func Orch(d Deployment) {
	if !WellFormed(d) {
		return
	}
	g := &gens{mu: new(sync.Mutex), n: make([]uint64, len(d.Clients))}
	gen := func(c int) any {
		return g.next(c)
	}
	remote.Check(Model(), d.Clients, Codec(), gen, 1+rand.Intn(int(K)), attempt())
}

// client is client c's Gryff client: a connection to its replica, as Gryff's own client keeps one
// (clients.AbstractClient), opened at the client's first operation and after a failure, each time
// under a fresh Gryff client id (id), and the next request id (seq).
type client struct {
	conn net.Conn
	r    *bufio.Reader
	w    *bufio.Writer
	id   int32
	gen  uint64
	seq  int32
}

// Sys is client machine c's view of the deployment: the replicas' addresses, the number of
// clients, client c's
// Gryff client (used by its operations only, one at a time: remote.Serve serves one request at a
// time), and whether its first operation has waited for its start. mu guards the rest: remote's
// ServeClient takes the client's state only through a resource newClient can give any number of
// times (a lock), and serves one request at a time, so the lock is never contended.
type Sys struct {
	mu      *sync.Mutex
	c       uint64
	reps    []string
	nc      uint64
	cl      *client
	started bool
	ops     uint64
}

// newSys is client c's side of a deployment whose replicas are at reps and which has nc clients,
// with no connection yet.
func newSys(reps []string, nc uint64, c uint64) *Sys {
	return &Sys{mu: new(sync.Mutex), c: c, reps: reps, nc: nc, cl: &client{}, started: false}
}

// noDep is the dependency of an operation of a non-sequential client (Gryff's emptyDep: key -1,
// no value), as Gryff's linearizable clients send.
func noDep() gryffproto.Dep {
	return gryffproto.Dep{Key: -1, Vt: gryffproto.ValTag{V: 0, T: gryffproto.Tag{Ts: 0, Cid: 0, Rmwc: 0}}}
}

// connect opens client c's connection to its replica, c mod the number of replicas, and sends its
// Gryff client id (4 bytes, little-endian, as Gryff's client's connectToReplica), a fresh one:
// c + nc * (the number of c's earlier connections).
func (sys *Sys) connect() bool {
	cl := sys.cl
	c := sys.c
	conn, err := net.DialTimeout("tcp", sys.reps[c%uint64(len(sys.reps))], time.Duration(DialMs)*time.Millisecond)
	if err != nil {
		return false
	}
	cl.id = int32(c + sys.nc*cl.gen)
	cl.gen++
	cl.conn = conn
	cl.r = bufio.NewReader(conn)
	cl.w = bufio.NewWriter(conn)
	var b [4]byte
	binary.LittleEndian.PutUint32(b[:], uint32(cl.id))
	cl.w.Write(b[:])
	return true
}

// drop closes client c's connection; its next operation connects again, under a fresh id.
func (sys *Sys) drop() {
	cl := sys.cl
	cl.conn.Close()
	cl.conn = nil
}

// unknown is an operation's output when its outcome is unknown.
func unknown() any {
	return Out{Unknown: true}
}

// Op is client c's operation on the register (Gryff's key Key), as Gryff's client sends it to its
// replica in proxy mode (sendReadToNearest, sendWriteToNearest, sendRMWToNearest; the replica
// coordinates it): a Read, a Write or an RMW (a compare-and-swap) with a fresh request id, then
// the reply with that request id: a ReadReply's value, a WriteReply, an RMWReply. A reply with OK
// unset or an error is an unknown outcome: the connection is dropped (the client goes on under a
// fresh id). A reply to another request on the connection is skipped, as Gryff's client ignores a
// reply whose request it no longer waits for. Op waits for the reply without a deadline, as
// Gryff's client does: an operation never answered is the orchestrator's (its call gives up after
// CallMs: an unknown outcome; client machine c then serves no later request). (A read deadline
// would let a read time out in the middle of a reply and the next read go on: Gryff's Unmarshal
// ignores the errors of nested fields, and would decode bytes of the wrong field.) The first
// operation first waits for the client's start (Start).
func Op(s any, in any) any {
	sys := s.(*Sys)
	sys.mu.Lock()
	out := op(sys, in.(In))
	sys.mu.Unlock()
	return out
}

// op is Op under client c's lock. Client c answers at most K operations (the orchestrator's
// share of each client: remote.Check calls each client K times); any later one is unknown, so
// that no client sends Gryff more than K requests (the replicas' instance space is bounded by
// the requests of the run, decision D14 of the lab's proof).
func op(sys *Sys, x In) any {
	if sys.ops >= K {
		return unknown()
	}
	sys.ops++
	if !sys.started {
		sys.started = true
		time.Sleep(time.Duration(Start(sys.nc)) * time.Millisecond)
	}
	cl := sys.cl
	if cl.conn == nil && !sys.connect() {
		return unknown()
	}
	cl.seq++
	req := cl.seq
	w := cl.w
	k := state.Key(Key)
	if x.Op == OpWrite {
		w.WriteByte(clientproto.Gryff_WRITE)
		m := &gryffproto.Write{RequestId: req, ClientId: cl.id, K: k, V: state.Value(x.A), D: noDep()}
		m.Marshal(w)
	} else if x.Op == OpCAS {
		w.WriteByte(clientproto.Gryff_RMW)
		m := &gryffproto.RMW{RequestId: req, ClientId: cl.id, K: k, D: noDep(),
			OldValue: state.Value(x.A), NewValue: state.Value(x.B)}
		m.Marshal(w)
	} else {
		w.WriteByte(clientproto.Gryff_READ)
		m := &gryffproto.Read{RequestId: req, ClientId: cl.id, K: k, D: noDep()}
		m.Marshal(w)
	}
	if err := w.Flush(); err != nil {
		sys.drop()
		return unknown()
	}
	for {
		code, err := cl.r.ReadByte()
		if err != nil {
			sys.drop()
			return unknown()
		}
		if code == clientproto.Gryff_READ_REPLY {
			rep := new(gryffproto.ReadReply)
			if err := rep.Unmarshal(cl.r); err != nil {
				sys.drop()
				return unknown()
			}
			if rep.RequestId == req && rep.ClientId == cl.id && !isWrite(x) {
				if rep.OK != 1 {
					sys.drop()
					return unknown()
				}
				return Out{V: int64(rep.V)}
			}
		} else if code == clientproto.Gryff_WRITE_REPLY {
			rep := new(gryffproto.WriteReply)
			if err := rep.Unmarshal(cl.r); err != nil {
				sys.drop()
				return unknown()
			}
			if rep.RequestId == req && rep.ClientId == cl.id && x.Op == OpWrite {
				if rep.OK != 1 {
					sys.drop()
					return unknown()
				}
				return Out{}
			}
		} else if code == clientproto.Gryff_RMW_REPLY {
			rep := new(gryffproto.RMWReply)
			if err := rep.Unmarshal(cl.r); err != nil {
				sys.drop()
				return unknown()
			}
			if rep.RequestId == req && x.Op == OpCAS {
				if rep.OK != 1 {
					sys.drop()
					return unknown()
				}
				return Out{}
			}
		} else {
			// not a reply Gryff sends a client of its proxy: the stream cannot be read on
			sys.drop()
			return unknown()
		}
	}
}

// Start is a client's delay before its first operation (Op), in a deployment of nc clients:
// StartMs, for the replicas to register with the master and connect to each other (an operation
// before that is unknown), then a random 0 to (nc/2)*StaggerMs. Start matters only to tests (time
// is not modeled: the theorem allows any delay).
func Start(nc uint64) uint64 {
	return StartMs + uint64(rand.Intn(int((nc/2)*StaggerMs)+1))
}

// Client is client c's machine's program on deployment d (nothing if d is not WellFormed or c is
// not a client of d): its Gryff client, served at d.Clients[c]. The client is made once, before
// serving (remote.ServeClient's newClient may be called any number of times as far as its contract
// says, and a second client c would reuse its Gryff client ids).
func Client(d Deployment, c uint64) {
	if !WellFormed(d) || uint64(len(d.Clients)) <= c {
		return
	}
	sys := newSys(d.Replicas, uint64(len(d.Clients)), c)
	newClient := func(id int) any {
		return sys
	}
	remote.ServeClient(int(c), d.Clients[c], newClient, Op, Codec(), attempt())
}

// Master is the master's machine's program on deployment d (nothing if d is not WellFormed):
// master/main.go's, masterlib.NewMaster for len(d.Replicas) replicas listening at d.Master's port,
// then Serve. It never returns.
func Master(d Deployment) {
	if !WellFormed(d) {
		return
	}
	Register()
	hp := strings.Split(d.Master, ":")
	m := masterlib.NewMaster(len(d.Replicas), atoi(hp[1]))
	m.Serve()
}

// Replica is replica i's machine's program on deployment d (nothing if d is not WellFormed or i
// is not a replica of d): server/main.go's Gryff replica (flag -t) as Gryff's experiments run it
// in proxy mode. It registers d.Replicas[i]'s host and port with the master at d.Master
// (serverlib.RegisterWithMaster, which gives its replica id and the replicas' addresses), builds
// the replica (gryff.NewReplica: not thrifty, executing, replying after execution, no beacons, not
// durable, no statistics file, linearizable (not regular), proxy mode, conflicts possible, Gryff's
// message pattern (not epaxosMode), the EPaxos RMW handler, server/main.go's default timeouts, no
// broadcast optimization), which listens for its peers and clients at its port, registers it with
// net/rpc and serves net/rpc RPCOff above its port (serverlib.Serve, where the master dials it,
// RPCAddr); main.go's flags, profiling and signal handling are left out. It never returns (but if
// net/rpc refuses the replica).
func Replica(d Deployment, i uint64) {
	if !WellFormed(d) || uint64(len(d.Replicas)) <= i {
		return
	}
	Register()
	hp := strings.Split(d.Replicas[i], ":")
	port := atoi(hp[1])
	replicaId, nodeList := serverlib.RegisterWithMaster(hp[0], port, d.Master)
	rep := gryff.NewReplica(replicaId, nodeList, false, true, true, false, false, "", false, true,
		false, false, gryff.EPAXOS, int(ShortcircuitMs), int(FastOverwriteMs), int(ForceWriteMs), false)
	if err := rpc.Register(rep); err != nil {
		return
	}
	serverlib.Serve(port + int(RPCOff))
}

// atoi is the decimal number s (its digits; anything else counts as 0).
func atoi(s string) int {
	n := 0
	for i := 0; i < len(s); i++ {
		d := int(s[i]) - int('0')
		if d >= 0 && d <= 9 {
			n = n*10 + d
		}
	}
	return n
}
