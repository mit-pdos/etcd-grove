// Package vsrnet is a key-value store replicated by go-vsr (Viewstamped Replication) over TCP
// (Go's net package), whose clients each run on a machine of their own, checked by porcupine on
// an orchestrator machine (examples/lib/remote). A deployment d (Deployment, deployment.go: 1 to
// MaxServers servers and 1 to MaxClients clients, at the addresses d gives) has one machine per
// server and per client and the orchestrator's, each running one of three programs, which receive
// d and first check it (WellFormed), returning at once if it fails:
//
//   - the orchestrator (Orch): it chooses a configuration (choose: the replicas' heartbeat and
//     the clients' request timeouts, at random; the number of replicas N is len(d.Servers)) and
//     sends it to every client machine and every server (Configure), each until it acknowledges
//     it; then remote.Check of the clients' puts and gets, 1 to Ops each (a number
//     drawn at random), made at the clients' own machines, against the key-value map with pending
//     puts (Model): it panics unless porcupine accepts the history;
//   - client c's machine, 0 <= c < len(d.Clients) (Client): it waits for the configuration,
//     makes its go-vsr client (ID c+1, over a network.TCP of its own, with the configuration's
//     replicas as its members), then remote.ServeClient at d.Clients[c].Serve, whose operation is
//     one request through that client (Op);
//   - server i's machine, 0 <= i < len(d.Servers) (Server): it waits for the configuration, then
//     runs a go-vsr replica (members: every server's go-vsr address; its ID its address's position
//     among them as go-vsr sorts them, replicaID) serving the key-value store vsrkv. Every server
//     is a replica.
//
// The workload. Each client's operations are drawn at random (Gen): a put of a fresh-looking value
// ("v<c>-<r>", c the client, r below 1000) or a get, at one of NKeys keys. A put is the replicated
// operation "SET k v", a get "GET k" (also through the log: go-vsr has no other read path); vsrkv
// answers a SET with its value and a GET with the key's value ("" for none). An operation whose
// call fails, or that gets no reply within OpPolls polls, has an unknown outcome
// (Out{Unknown: true}): a put may have taken effect, may take effect later, or never; after it the
// client has a request pending, and go-vsr's client refuses every later request, so every later
// operation of that client is unknown too.
//
// What porcupine is asked to accept. The model (Model) accepts a history only if its operations
// can be put in one order, consistent with real time (an operation that returned before another
// was called comes first), in which every answered put sets its key to its value, every answered
// get returns its key's value at its point (nothing if none), and every put of unknown outcome
// takes effect once, at some point after its call, or never. So a get that returns a value no put
// of its key wrote, or a value overwritten before the get was called (a stale read), or nothing
// after an answered put of its key, is rejected. A get of unknown outcome constrains nothing.
//
// Faults (lost, late, cut connections, refused dials) come from the network; nothing here makes
// any. Time is not modeled in the theorem: the timeouts, sleeps and poll counts only shape the
// runs of the tests.
package vsrnet

import (
	"io"
	"log/slog"
	"math/rand"
	"net"
	"sort"
	"time"

	"github.com/anishathalye/porcupine"
	"github.com/goose-lang/primitive"
	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
	"github.com/tangledbytes/go-vsr/examples/vsrkv"
	// vsrwire's init sets events' frame decoder (decoding a frame into vsrwire.Frame), which
	// events' FromDecoder needs; nothing else links it.
	_ "github.com/tangledbytes/go-vsr/examples/vsrwire"
	"github.com/tangledbytes/go-vsr/pkg/client"
	"github.com/tangledbytes/go-vsr/pkg/ipv4port"
	"github.com/tangledbytes/go-vsr/pkg/network"
	"github.com/tangledbytes/go-vsr/pkg/replica"
	vsrtime "github.com/tangledbytes/go-vsr/pkg/time"
)

// The workload's and the timing's constants: Ops operations at most per client (Orch draws 1 to
// Ops), NKeys keys; a client's poll period PollMs and number of polls OpPolls per operation, a
// replica's event loop's pause LoopUs, a retry's wait RetryMs, a client's wait StartMs before its
// first operation (the replicas' start-up), plus StaggerMs per client.
const (
	Ops       uint64 = 8
	NKeys     uint64 = 2
	PollMs    uint64 = 5
	OpPolls   uint64 = 1600
	LoopUs    uint64 = 200
	RetryMs   uint64 = 100
	StartMs   uint64 = 3000
	StaggerMs uint64 = 300
)

// AttemptMs bounds one call between the orchestrator and a client machine: a first operation's
// start and its polls, with time to spare.
const AttemptMs uint64 = 15000

// confAck is a machine's answer to a configuration it accepted.
const confAck = 0x6b

// Conf is a configuration of the deployment: the number of replicas and the timeouts of go-vsr's
// replica.Config and client.Config, as positions in heartbeatMs's and requestMs's lists (a backup
// starts a view change after twice the heartbeat timeout without a message from the primary; the
// primary sends a Commit after a heartbeat timeout; a client broadcasts its pending request to
// every replica after its request timeout).
type Conf struct {
	N         uint64 // replicas: len(d.Servers) (f = (N-1)/2), one replica on each server
	Heartbeat uint64 // replica.Config's HeartbeatTimeout: heartbeatMs(Heartbeat) ms
	Request   uint64 // client.Config's RequestTimeout: requestMs(Request) ms
}

// NHeartbeats and NRequests are the number of heartbeat and request timeouts choose picks from.
const NHeartbeats = 8
const NRequests = 7

// heartbeatMs is the i-th heartbeat timeout, in ms (i < NHeartbeats): 1, 2, 3, 5, 10, 20, 100, 500.
// Time is not modeled, so in the theorem the values do not matter; in a test, timeouts of 10 ms
// or less make backups start view changes without any fault, and the longer ones run without them.
func heartbeatMs(i uint64) uint64 {
	return []uint64{1, 2, 3, 5, 10, 20, 100, 500}[i]
}

// requestMs is the i-th request timeout, in ms (i < NRequests): 10, 20, 50, 100, 200, 500, 1000.
func requestMs(i uint64) uint64 {
	return []uint64{10, 20, 50, 100, 200, 500, 1000}[i]
}

// choose picks a configuration for ns servers at random (in the theorem, any choice): ns
// replicas, and the timeouts.
func choose(ns uint64) Conf {
	return Conf{N: ns, Heartbeat: primitive.RandomUint64() % NHeartbeats,
		Request: primitive.RandomUint64() % NRequests}
}

// encode is c on the wire: three bytes, N, Heartbeat and Request.
func (c Conf) encode() []byte {
	return []byte{byte(c.N), byte(c.Heartbeat), byte(c.Request)}
}

// decode is the configuration b encodes, if b is one choose(ns) can pick.
func decode(b []byte, ns uint64) (Conf, bool) {
	c := Conf{N: uint64(b[0]), Heartbeat: uint64(b[1]), Request: uint64(b[2])}
	return c, c.N == ns && c.Heartbeat < NHeartbeats && c.Request < NRequests
}

// sendConf sends the configuration b to the machine at addr and waits for its acknowledgment;
// true if acknowledged.
func sendConf(addr string, b []byte) bool {
	c, err := net.Dial("tcp", addr)
	if err != nil {
		return false
	}
	ok := false
	if _, err := c.Write(b); err == nil {
		var a [1]byte
		if _, err := io.ReadFull(c, a[:]); err == nil && a[0] == confAck {
			ok = true
		}
	}
	c.Close()
	return ok
}

// Configure sends the configuration conf to every client machine and every server of d, each at
// its configuration address, until it acknowledges it.
func Configure(d Deployment, conf Conf) {
	for _, c := range d.Clients {
		for !sendConf(c.Conf, conf.encode()) {
			time.Sleep(time.Duration(RetryMs) * time.Millisecond)
		}
	}
	for _, s := range d.Servers {
		for !sendConf(s.Conf, conf.encode()) {
			time.Sleep(time.Duration(RetryMs) * time.Millisecond)
		}
	}
}

// awaitConf listens on addr (for a deployment of ns servers) (retrying a failed Listen) and answers every configuration it reads
// with an acknowledgment (the orchestrator sends again until it has one); the first is sent on
// ch. A connection that fails, or whose bytes are not a configuration, is closed without an
// answer.
func awaitConf(addr string, ns uint64, ch chan Conf) {
	l, err := net.Listen("tcp", addr)
	for err != nil {
		time.Sleep(time.Duration(RetryMs) * time.Millisecond)
		l, err = net.Listen("tcp", addr)
	}
	first := true
	for {
		c, err := l.Accept()
		if err != nil {
			continue
		}
		var b [3]byte
		if _, err := io.ReadFull(c, b[:]); err == nil {
			if conf, ok := decode(b[:], ns); ok {
				if first {
					ch <- conf
					first = false
				}
				c.Write([]byte{confAck})
			}
		}
		c.Close()
	}
}

// waitConf is the configuration a machine of a deployment of ns servers receives at its
// configuration address addr.
func waitConf(addr string, ns uint64) Conf {
	ch := make(chan Conf, 1)
	go awaitConf(addr, ns, ch)
	return <-ch
}

// replicas is the replicas' go-vsr addresses: every server's.
func replicas(d Deployment) []string {
	var ms []string
	for _, s := range d.Servers {
		ms = append(ms, s.VSR)
	}
	return ms
}

// replicaID is server i's go-vsr replica ID: the position of its go-vsr address among the members
// (replicas(d)) sorted as replica.New and client.New sort them (sort.Sort(ipv4port.ByLess)), which
// is what go-vsr's replica ID is ("the index of the replica in the ClusterMembers list"). In a
// well-formed deployment every member parses, and Less is a strict total order on distinct
// addresses, so every machine sorts the members into the same list, whatever their order in d.
func replicaID(d Deployment, i uint64) uint64 {
	ms := make([]ipv4port.IPv4Port, len(d.Servers))
	for j := 0; j < len(d.Servers); j++ {
		if err := ms[j].FromHostPort(d.Servers[j].VSR); err != nil {
			panic("vsrnet: replicaID: a member does not parse")
		}
	}
	sort.Sort(ipv4port.ByLess(ms))
	for j := 0; j < len(ms); j++ {
		if ms[j].String() == d.Servers[i].VSR {
			return uint64(j)
		}
	}
	panic("vsrnet: replicaID: not a member")
}

// logger is the logger every go-vsr client and replica gets: it writes nothing (go-vsr's
// cmd/example passes none, and a nil *slog.Logger panics at the first log call).
func logger() *slog.Logger {
	return slog.New(slog.DiscardHandler)
}

// Sys is a client machine's view of the deployment: its go-vsr client over a network.TCP of its
// own (it dials the replicas; it never listens), the client's index, the number of clients,
// whether it has made an operation yet, and whether one of its operations gave up while its
// request was still pending (go-vsr's client then refuses every later request).
type Sys struct {
	net     *network.TCP
	c       *client.Client
	id      uint64
	nc      uint64
	started bool
	gaveUp  bool
}

// mkClient is client c's go-vsr client, ID c+1, over a network.TCP at its go-vsr address
// d.Clients[c].VSR, with every server as its members.
func mkClient(d Deployment, conf Conf, c uint64) *Sys {
	RegisterJSON()
	tcp := network.NewTCP(d.Clients[c].VSR)
	vc, err := client.New(client.Config{
		ID:             c + 1,
		Members:        replicas(d),
		Network:        tcp,
		Time:           vsrtime.NewReal(),
		RequestTimeout: requestMs(conf.Request) * vsrtime.MILLISECOND,
		Logger:         logger(),
	})
	if err != nil {
		panic("vsrnet: client.New")
	}
	return &Sys{net: tcp, c: vc, id: c, nc: uint64(len(d.Clients))}
}

// In is an operation's input: a put of V at K, or a get of K.
type In struct {
	Put bool
	K   string
	V   string
}

// Out is an operation's output: for a get, whether K has a value and the value; Done for a put
// (so that a put's output and a get's "not found" differ: remote's codec must tell outputs apart);
// or Unknown (the operation's outcome is unknown).
type Out struct {
	Unknown bool
	Done    bool
	Found   bool
	V       string
}

// Op is client c's operation through its go-vsr client: Request("SET k v") for a put,
// Request("GET k") for a get, then the client's loop (the replies its network.TCP received
// submitted to it, Run, CheckResult) until a reply, or until OpPolls rounds (PollMs apart) have
// passed: an unknown outcome, after which the client has a request pending and every later
// operation of c is unknown too. A false Request means the request is pending but its send
// failed (go-vsr's Request): the loop goes on (go-vsr's client retries by broadcasting after its
// timeout). A get's reply is the key's value (empty: not found; Gen's values are never empty).
// The first operation waits a random 0 to StartMs + nc*StaggerMs before it starts (nc the deployment's
// number of clients).
func Op(s any, in any) any {
	x := s.(*Sys)
	if !x.started {
		x.started = true
		time.Sleep(time.Duration(rand.Intn(int(StartMs+x.nc*StaggerMs)+1)) * time.Millisecond)
	}
	if x.gaveUp {
		return Out{Unknown: true}
	}
	kv := in.(In)
	op := "GET " + kv.K
	if kv.Put {
		op = "SET " + kv.K + " " + kv.V
	}
	x.c.Request(op)
	for i := uint64(0); i < OpPolls; i++ {
		for {
			ev, ok := x.net.Recv()
			if !ok {
				break
			}
			x.c.Submit(ev)
		}
		x.c.Run()
		rep, ok := x.c.CheckResult()
		if ok {
			if kv.Put {
				return Out{Done: true}
			}
			if rep.Result == "" {
				return Out{}
			}
			return Out{Found: true, V: rep.Result}
		}
		time.Sleep(time.Duration(PollMs) * time.Millisecond)
	}
	x.gaveUp = true
	return Out{Unknown: true}
}

// Pair is a key and a value.
type Pair struct {
	K string
	V string
}

// State is the model's state: the map's value of each key that has one (Cur, one pair per key)
// and the puts of unknown outcome (Pend; each may still take effect, once, or never). It stands
// for the map Cur with any of Pend's puts still to take effect: every other configuration that
// the history allows (some of Pend's puts having taken effect and been overwritten) allows no
// more later outcomes than this one.
type State struct {
	Cur  []Pair
	Pend []Pair
}

// lookup is k's value in p, if it has one. (The helpers read each element into a local first:
// a whole element's load, which the proofs take from the read-only slice.)
func lookup(p []Pair, k string) (string, bool) {
	for i := 0; i < len(p); i++ {
		e := p[i]
		if e.K == k {
			return e.V, true
		}
	}
	return "", false
}

// set is p with k's value v, in a new slice (states are never written).
func set(p []Pair, k string, v string) []Pair {
	q := make([]Pair, 0, len(p)+1)
	found := false
	for i := 0; i < len(p); i++ {
		e := p[i]
		if e.K == k {
			q = append(q, Pair{K: k, V: v})
			found = true
		} else {
			q = append(q, e)
		}
	}
	if !found {
		q = append(q, Pair{K: k, V: v})
	}
	return q
}

// has reports whether x is in p.
func has(p []Pair, x Pair) bool {
	for i := 0; i < len(p); i++ {
		e := p[i]
		if e.K == x.K && e.V == x.V {
			return true
		}
	}
	return false
}

// erase is p without its first x, in a new slice.
func erase(p []Pair, x Pair) []Pair {
	q := make([]Pair, 0, len(p))
	found := false
	for i := 0; i < len(p); i++ {
		e := p[i]
		if !found && e.K == x.K && e.V == x.V {
			found = true
		} else {
			q = append(q, e)
		}
	}
	return q
}

// push is p with x added, in a new slice.
func push(p []Pair, x Pair) []Pair {
	q := make([]Pair, len(p)+1)
	copy(q, p)
	q[len(p)] = x
	return q
}

// step is the model's step: a put of unknown outcome is pending, a get of unknown outcome
// changes nothing; an answered put (Done) takes effect; an answered get of K finds K's value, or V if a
// pending put of V at K takes effect first (it leaves Pend), or nothing if K has no value.
func step(s State, in In, o Out) (bool, State) {
	if o.Unknown {
		if in.Put {
			return true, State{Cur: s.Cur, Pend: push(s.Pend, Pair{K: in.K, V: in.V})}
		}
		return true, s
	}
	if in.Put {
		if !o.Done {
			return false, s
		}
		return true, State{Cur: set(s.Cur, in.K, in.V), Pend: s.Pend}
	}
	if o.Done {
		return false, s
	}
	v, ok := lookup(s.Cur, in.K)
	if !o.Found {
		return !ok, s
	}
	if ok && v == o.V {
		return true, s
	}
	x := Pair{K: in.K, V: o.V}
	if has(s.Pend, x) {
		return true, State{Cur: set(s.Cur, in.K, o.V), Pend: erase(s.Pend, x)}
	}
	return false, s
}

// equalPairs reports whether a and b are the same list.
func equalPairs(a []Pair, b []Pair) bool {
	if len(a) != len(b) {
		return false
	}
	for i := 0; i < len(a); i++ {
		x := a[i]
		y := b[i]
		if x.K != y.K || x.V != y.V {
			return false
		}
	}
	return true
}

// Model's Equal says two states are equal only when nothing is pending: a state with pending puts
// stands for a set of configurations that the history determines and the state does not (it
// stands for that set up to configurations that allow no more outcomes), while a state with nothing
// pending stands for exactly one configuration (notes/dsv-vr.md, "the model's Equal").
//
// Model is the key-value map with pending puts (linkv's pending-writes model of the map: puts are
// its writes), as a porcupine model. Inputs are Ins, outputs Outs.
func Model() porcupine.Model {
	return porcupine.Model{
		Init: func() any { return State{} },
		Step: func(state, input, output any) (bool, any) {
			ok, s := step(state.(State), input.(In), output.(Out))
			return ok, s
		},
		Equal: func(a, b any) bool {
			x := a.(State)
			y := b.(State)
			return len(x.Pend) == 0 && len(y.Pend) == 0 && equalPairs(x.Cur, y.Cur)
		},
	}
}

// Codec is the map's codec: an input as one byte (1: put), K's length, K and V; an output as one
// byte (1: unknown), one byte (1: found) and V.
func Codec() remote.Codec {
	return remote.Codec{
		EncIn: func(in any) []byte {
			x := in.(In)
			b := make([]byte, 2, 2+len(x.K)+len(x.V))
			if x.Put {
				b[0] = 1
			}
			b[1] = byte(len(x.K))
			b = append(b, []byte(x.K)...)
			return append(b, []byte(x.V)...)
		},
		DecIn: func(b []byte) (any, bool) {
			if len(b) < 2 || b[0] > 1 || 2+uint64(b[1]) > uint64(len(b)) {
				return nil, false
			}
			k := 2 + uint64(b[1])
			return In{Put: b[0] == 1, K: string(b[2:k]), V: string(b[k:])}, true
		},
		EncOut: func(out any) []byte {
			o := out.(Out)
			b := make([]byte, 3, 3+len(o.V))
			if o.Unknown {
				b[0] = 1
			}
			if o.Done {
				b[1] = 1
			}
			if o.Found {
				b[2] = 1
			}
			return append(b, []byte(o.V)...)
		},
		DecOut: func(b []byte) (any, bool) {
			if len(b) < 3 || b[0] > 1 || b[1] > 1 || b[2] > 1 {
				return nil, false
			}
			return Out{Unknown: b[0] == 1, Done: b[1] == 1, Found: b[2] == 1, V: string(b[3:])}, true
		},
		IsRead:    func(in any) bool { return !in.(In).Put },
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

// Gen is client c's next input, at random (in the theorem, any choice): a put or a get of key
// "k<i>" (i < NKeys); a put's value is "v<c>-<r>" (c and r < 1000 in decimal), never empty and
// without spaces, and different for different clients.
func Gen(c int) any {
	r := primitive.RandomUint64()
	k := "k" + digit((r/2)%NKeys)
	if r%2 == 0 {
		return In{Put: true, K: k, V: "v" + digits(uint64(c)) + "-" + digits((r/(2*NKeys))%1000)}
	}
	return In{Put: false, K: k, V: ""}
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
// (WellFormed); otherwise it chooses and sends the configuration, then checks the clients'
// operations, 1 to Ops each (remote.Check panics unless porcupine accepts the history).
func Orch(d Deployment) {
	if !WellFormed(d) {
		return
	}
	Configure(d, choose(uint64(len(d.Servers))))
	remote.Check(Model(), serveAddrs(d), Codec(), Gen, 1+rand.Intn(int(Ops)), attempt())
}

// Client is the program of the machine of d's client c (0 <= c < len(d.Clients)): it returns at
// once if d is not well formed (WellFormed) or c is not a client's index; otherwise it runs
// client.
func Client(d Deployment, c uint64) {
	if !WellFormed(d) || uint64(len(d.Clients)) <= c {
		return
	}
	runClient(d, c)
}

// runClient is client c's program in the well-formed deployment d: it waits for the
// configuration, makes its go-vsr client (a second go-vsr client of ID c+1 would reuse its request
// numbers), and serves the orchestrator's calls at d.Clients[c].Serve with Op;
// remote.ServeClient calls newClient once, which hands it that client. It never returns.
func runClient(d Deployment, c uint64) {
	sys := mkClient(d, waitConf(d.Clients[c].Conf, uint64(len(d.Servers))), c)
	newClient := func(id int) any {
		return sys
	}
	remote.ServeClient(int(c), d.Clients[c].Serve, newClient, Op, Codec(), attempt())
}

// Server is the program of the machine of d's server i (0 <= i < len(d.Servers)): it returns at
// once if d is not well formed (WellFormed) or i is not a server's index; otherwise it waits for
// the configuration, then runs its replica. It never returns then.
func Server(d Deployment, i uint64) {
	if !WellFormed(d) || uint64(len(d.Servers)) <= i {
		return
	}
	conf := waitConf(d.Servers[i].Conf, uint64(len(d.Servers)))
	runReplica(d, conf, i)
	for {
		time.Sleep(10 * time.Second)
	}
}

// runReplica runs server i's replica of the configuration conf (its ID replicaID(d, i)) at server
// i's go-vsr address d.Servers[i].VSR, with the configuration's replicas as its members, serving the key-value store
// vsrkv (go-vsr's cmd/example server's event loop: the network's events submitted to the replica,
// the replica run, and a pause when nothing arrived).
func runReplica(d Deployment, conf Conf, i uint64) {
	RegisterJSON()
	tcp := network.NewTCP(d.Servers[i].VSR)
	store := vsrkv.New()
	r, err := replica.New(replica.Config{
		HeartbeatTimeout: heartbeatMs(conf.Heartbeat) * vsrtime.MILLISECOND,
		SrvHandler:       store.Handle,
		Network:          tcp,
		Time:             vsrtime.NewReal(),
		ID:               replicaID(d, i),
		Members:          replicas(d),
		Logger:           logger(),
	})
	if err != nil {
		return
	}
	go tcp.Run()
	for {
		ev, ok := tcp.Recv()
		if ok {
			r.Submit(ev)
		}
		r.Run()
		if !ok {
			time.Sleep(time.Duration(LoopUs) * time.Microsecond)
		}
	}
}
