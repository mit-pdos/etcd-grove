// Package epaxosnet is the driver of an EPaxos deployment over Go's net, an instance of
// examples/lib/remote: SwiftPaxos's EPaxos (dsverify-lab's epaxos-e1nogs-1 fork of
// imdea-software/swiftpaxos, commit 71d99d4) over TCP (Go's net, net/rpc and net/http), a
// key-value store with scans whose clients each run on a machine of their own, checked by
// porcupine on an orchestrator machine. Every machine's program is one of the entry points below
// applied to the deployment (Deployment, deployment.go), which each first checks (WellFormed) and
// returns at once if the check fails:
//
//   - the orchestrator (Orch(d)): remote.Check of the clients' operations, 1 to Ops each (drawn at
//     random), made at the clients' own machines, against the store with scans and pending writes
//     (Model, model.go: below);
//   - client c's machine (Client(d, c), c < len(d.Clients)): remote.ServeClient at d.Clients[c],
//     whose operation is one SwiftPaxos command on a connection of its own to the replica at
//     d.Replicas[c mod N] (Op), none before a start-up delay;
//   - the master's machine (Master(d)): SwiftPaxos's master for the N = len(d.Replicas) replicas
//     (master.Run: net/rpc over HTTP at d.Master's port, on every local address);
//   - replica i's machine (Replica(d, i), i < N): it registers d.Replicas[i] with the master over
//     net/rpc until the master has every replica, then runs epaxos.New with the id and node list the
//     master returns (F = (N-1)/2 failures) and serves its net/rpc methods over HTTP at
//     RPCAddr(d.Replicas[i]).
//
// What porcupine is asked to accept: an operation is a put of a value at a key, a get of a key,
// or a scan of keys K..K+N; the model accepts a history only if its operations can be put in one
// order, consistent with real time, in which every answered put sets its key, every answered get
// returns its key's value ("" if none) and every answered scan the values of its keys present,
// in key order, concatenated, and every put of unknown outcome takes effect once, at some point
// after its call, or never. An operation that fails or is never answered has an unknown outcome
// (Out{Unknown: true}); a get or scan of unknown outcome constrains nothing.
//
// (dsverify-lab's kit generated its configuration, Main and ClientNode with kitgen and checked
// the history with its own driver, recorder and checker; here they are remote's, lintest's and
// porcupine's, and the model is this package's.)
package epaxosnet

import (
	"bufio"
	"encoding/binary"
	"math/rand"
	"net"
	"net/http"
	"net/rpc"
	"time"

	"github.com/goose-lang/primitive"
	"github.com/imdea-software/swiftpaxos-epaxos/config"
	"github.com/imdea-software/swiftpaxos-epaxos/dlog"
	"github.com/imdea-software/swiftpaxos-epaxos/epaxos"
	"github.com/imdea-software/swiftpaxos-epaxos/master"
	"github.com/imdea-software/swiftpaxos-epaxos/replica/defs"
	"github.com/imdea-software/swiftpaxos-epaxos/state"
	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
)

// The workload and the timing: Ops operations at most per client, NKeys keys, a scan's range
// (ScanN: keys k..k+ScanN), the clients that read with a get (GetClients: those below it), how long a client waits before its first operation (StartMs: the
// replicas' start-up), and then up to N*StaggerMs more at random, a dial's limit, the replicas'
// wait between registrations, and one remote call's limit.
const (
	Ops        uint64 = 2
	NKeys      uint64 = 2
	ScanN      uint64 = 1
	GetClients uint64 = 5
	StartMs    uint64 = 20000
	StaggerMs  uint64 = 300
	DialMs     uint64 = 3000
	RegisterMs uint64 = 100
	AttemptMs  uint64 = 45000
)

func digit(n uint64) string {
	return string([]byte{byte('0' + n%10)})
}

// Gen is client c's next input, at random: a put of a random key with value "v<c%10><d>" (d a
// random digit: never empty, all of one length, so that a scan's concatenation is short to
// check), or a read of a random key: a get for clients below GetClients, a scan of ScanN+1 keys for
// the others (keys up to NKeys-1+ScanN: one never written). With more clients than replicas, a
// replica gets commands of both kinds (Op sends client c's to replica c mod len(d.Replicas)).
func Gen(c int) any {
	n := primitive.RandomUint64()
	k := (n / 2) % NKeys
	if n%2 == 0 {
		return In{Op: OpPut, K: k, N: 0, V: "v" + digit(uint64(c)) + digit(n/(2*NKeys))}
	}
	if uint64(c) < GetClients {
		return In{Op: OpGet, K: k, N: 0, V: ""}
	}
	return In{Op: OpScan, K: k, N: ScanN, V: ""}
}

// Op is client c's operation in on a connection of its own to the replica at reps[c mod
// len(reps)], as SwiftPaxos's client sends a command and reads its reply (client.SendProposal,
// GetReplyFrom): a PROPOSE byte and the marshaled defs.Propose (ClientId c) through a
// bufio.Writer, then a defs.ProposeReplyTS from a bufio.Reader, with no deadline (an operation
// never answered is the orchestrator's: its remote call gives up after AttemptMs, an unknown
// outcome). A put is a PUT command (client.SendWrite); a get a GET (SendRead), whose reply value
// is the key's value (empty: none); a scan of N from K a SCAN (SendScan: V is N as 8
// little-endian bytes), whose reply value is the values of the keys K..K+N present, in key order,
// concatenated (state.Command.Execute). An unknown outcome on any error or another reply.
func Op(reps []string, c uint64, x In) Out {
	conn, err := net.DialTimeout("tcp", reps[c%uint64(len(reps))], time.Duration(DialMs)*time.Millisecond)
	if err != nil {
		return Out{Unknown: true}
	}
	cmd := state.Command{Op: state.GET, K: state.Key(x.K), V: state.NIL()}
	if x.Op == OpPut {
		cmd = state.Command{Op: state.PUT, K: state.Key(x.K), V: state.Value([]byte(x.V))}
	} else if x.Op == OpScan {
		v := make([]byte, 8)
		binary.LittleEndian.PutUint64(v, x.N)
		cmd = state.Command{Op: state.SCAN, K: state.Key(x.K), V: state.Value(v)}
	}
	p := defs.Propose{CommandId: 0, ClientId: int32(c), Command: cmd, Timestamp: 0}
	w := bufio.NewWriter(conn)
	w.WriteByte(defs.PROPOSE)
	p.Marshal(w)
	if err := w.Flush(); err != nil {
		conn.Close()
		return Out{Unknown: true}
	}
	rep := &defs.ProposeReplyTS{}
	err2 := rep.Unmarshal(bufio.NewReader(conn))
	conn.Close()
	if err2 != nil || rep.OK != defs.TRUE || rep.CommandId != 0 {
		return Out{Unknown: true}
	}
	if x.Op == OpPut {
		return Out{V: ""}
	}
	return Out{V: string(rep.Value)}
}

// start is a client's delay before its first operation, drawn at each call: every client waits
// for the n replicas to register, connect and finish their start-up (StartMs), then a random 0 to
// n*StaggerMs (time is not modeled: the theorem allows any delay).
func start(n uint64) time.Duration {
	return time.Duration(StartMs+uint64(rand.Intn(int(n*StaggerMs)+1))) * time.Millisecond
}

// attempt is AttemptMs as a duration.
func attempt() time.Duration {
	return time.Duration(AttemptMs) * time.Millisecond
}

// Orch is the orchestrator's program: it draws each client's number of operations, 1 to Ops, and
// panics unless porcupine accepts the history of the clients' operations.
func Orch(d Deployment) {
	if !WellFormed(d) {
		return
	}
	remote.Check(Model(), d.Clients, Codec(), Gen, 1+rand.Intn(int(Ops)), attempt())
}

// Client is client c's machine's program: remote.ServeClient at d.Clients[c] whose system is the
// replicas' addresses and whose operation is Op, none before start. It never returns (but on a
// malformed deployment, an index that is no client's, or a failed Listen).
func Client(d Deployment, c uint64) {
	if !WellFormed(d) || uint64(len(d.Clients)) <= c {
		return
	}
	reps := d.Replicas
	newClient := func(id int) any {
		return reps
	}
	// The first operation waits until start after the machine's start (the op closure reads
	// t0 only: no state written between its calls, as its verification wants; notes/dsv-epaxos.md).
	t0 := time.Now()
	op := func(sys any, in any) any {
		if w := start(uint64(len(reps))) - time.Since(t0); w > 0 {
			time.Sleep(w)
		}
		return Op(sys.([]string), c, in.(In))
	}
	remote.ServeClient(int(c), d.Clients[c], newClient, op, Codec(), attempt())
}

// Master is the master's machine's program: SwiftPaxos's master for len(d.Replicas) replicas at
// d.Master's port. It never returns (but on a malformed deployment, or a failed rpc.Register or
// Listen).
func Master(d Deployment) {
	if !WellFormed(d) {
		return
	}
	Register()
	p := int(port(d.Master))
	m := master.New(len(d.Replicas), p, nodeConfig(1, p), &dlog.Logger{})
	m.Run()
}

// Replica is replica i's machine's program (the replica at d.Replicas[i]). It never returns (but
// on a malformed deployment, an index that is no replica's, or a failed rpc.Register or Listen).
// The logger is SwiftPaxos's non-verbose dlog.Logger (dlog.New(path, false) less the log file it
// never writes): no output, and its Fatal does not exit.
func Replica(d Deployment, i uint64) {
	if !WellFormed(d) || uint64(len(d.Replicas)) <= i {
		return
	}
	Register()
	n := len(d.Replicas)
	a := d.Replicas[i]
	ip := host(a)
	p := int(port(a))
	cfg := nodeConfig(i+2, p)
	replicaId, nodeList := register(ip, p, d.Master)
	rep := epaxos.New(cfg.Alias, replicaId, nodeList, true, false, false, 0, false,
		(n-1)/2, cfg, &dlog.Logger{})
	if err := rpc.Register(rep); err != nil {
		return
	}
	rpc.HandleHTTP()
	l, err := net.Listen("tcp", RPCAddr(a))
	if err != nil {
		return
	}
	http.Serve(l, nil)
}

// nodeConfig is node id's configuration as SwiftPaxos's config.Read gives it for a config file
// with no proxies and no leader (no quorum, latency or log file: defs.LatencyConf stays ""): the
// master is node 1, replica i node i+2.
func nodeConfig(id uint64, port int) *config.Config {
	return &config.Config{
		Protocol: "epaxos",
		Alias:    "n" + digit(id),
		Port:     port,
		Leader:   nil,
		Proxy:    &config.ProxyInfo{},
	}
}

// register is runReplica's registerWithMaster: it registers (ip, port) with the master at maddr
// until the master says it is ready, and returns the replica's id and the replicas' addresses.
// Unlike runReplica's, it dials again after a failed call (runReplica retries the same client,
// which fails forever once its connection broke) and waits RegisterMs between calls (runReplica
// 4 ns).
func register(ip string, port int, maddr string) (int, []string) {
	args := &defs.RegisterArgs{Addr: ip, Port: port}
	for {
		mcli, err := rpc.DialHTTP("tcp", maddr)
		if err == nil {
			for {
				var reply defs.RegisterReply
				if err := mcli.Call("Master.Register", args, &reply); err != nil {
					break
				}
				if reply.Ready {
					mcli.Close()
					return reply.ReplicaId, reply.NodeList
				}
				time.Sleep(time.Duration(RegisterMs) * time.Millisecond)
			}
			mcli.Close()
		}
		time.Sleep(time.Duration(RegisterMs) * time.Millisecond)
	}
}

// itoa is n in decimal.
func itoa(n uint64) []byte {
	if n == 0 {
		return []byte{'0'}
	}
	var b []byte
	for n > 0 {
		b = append([]byte{byte('0' + n%10)}, b...)
		n /= 10
	}
	return b
}
