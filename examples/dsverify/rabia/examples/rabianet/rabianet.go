// Package rabianet is Rabia's replicated key-value store (the dsverify-lab fork of Rabia's
// randomized consensus, notes/dsv-rabia.md) over TCP (Go's net package), whose clients each run
// on a machine of their own, checked by porcupine on an orchestrator machine
// (examples/lib/remote). A deployment d (Deployment, deployment.go: 1 to MaxServers servers and 1
// to MaxClients clients, at the addresses d gives) has one machine per server and per client and
// the orchestrator's, each running one of three programs, which receive d and first check it
// (WellFormed), returning at once if it fails:
//
//   - the orchestrator (Orch): it chooses a configuration (choose: the number of faulty servers
//     tolerated F, 0 <= 2F < N, and the proxies' batch size and batch timeout and the length of a
//     ledger slot's per-phase arrays, at random; the number of servers N is len(d.Servers)) and
//     sends it to every client machine and every server (Configure), each until it acknowledges
//     it; it waits a random 0 to StartMs; then remote.Check of the clients' puts and gets, 1 to K
//     each (a number drawn at random), made at the clients' own machines, against the key-value
//     map with pending puts (Model): it panics unless porcupine accepts the history;
//   - client c's machine, 0 <= c < len(d.Clients) (Client): it waits for the configuration,
//     configures Rabia, connects its Rabia client endpoint (client id c) to the proxy of server
//     c mod N, then remote.ServeClient at d.Clients[c].Serve, whose operation is one request on
//     that endpoint (Op);
//   - server i's machine, 0 <= i < len(d.Servers) (Server): it waits for the configuration,
//     configures Rabia, then runs Rabia server i (its proxy at d.Servers[i].Proxy, its network
//     layer at d.Servers[i].Net, the peers every server's network address) forever. Every server
//     runs a Rabia server.
//
// The workload. Client c's j-th operation (Gen) is a put (j even) of the value "v<c>-<j>" (c and
// j in decimal: distinct, never empty) or a get (j odd) of the key the put before it wrote, one
// of NKeys keys of KeyLen bytes. Both are client commands Rabia orders through its consensus
// ("0"+key+value, "1"+key) and its proxies execute on the in-memory store; a get is answered
// with the key's value ("" for none). An operation whose request gets no reply within OpMs, or
// past the client's sequence budget, has an unknown outcome (Out{Unknown: true}): a put may have
// taken effect, may take effect later, or never.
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
// any. Time is not modeled in the theorem: the timeouts and sleeps only shape the runs of the
// tests.
//
// (dsverify-lab's kit ran on its own Remote harness with the lab's recorder and key-value checker
// and its porcupine axiom; here they are remote's, lintest's and the verified porcupine. Its
// configuration hand-off and Rabia's code are the lab's.)
package rabianet

import (
	"io"
	"log"
	"math/rand"
	"net"
	"sync"
	"sync/atomic"
	"time"

	"github.com/anishathalye/porcupine"
	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
	"rabia/internal/config"
	"rabia/internal/message"
	"rabia/internal/tcp"
	"rabia/roles/server"
)

// The workload's and the timing's constants: K operations at most per client (Orch draws 1 to
// K), NKeys keys of KeyLen bytes, how long an operation waits for Rabia's reply (OpMs), how long a
// failed Listen or an unacknowledged configuration waits before it is tried again (RetryMs), how
// long the orchestrator waits at most after the configuration before the clients' first
// operations (StartMs: the servers connect to one another before their proxies accept clients).
const (
	K       uint64 = 8
	NKeys   uint64 = 2
	KeyLen  uint64 = 8
	OpMs    uint64 = 8000
	RetryMs uint64 = 100
	StartMs uint64 = 3000
)

// AttemptMs bounds one call between the orchestrator and a client machine: longer than an
// operation's wait (OpMs).
const AttemptMs uint64 = 12000

// ProjectFolder is Rabia's Conf.ProjectFolder (its logger's directory; the logger writes
// nothing at the level configure sets).
const ProjectFolder = "/tmp/rabia-net"

// confAck is a machine's answer to a configuration it accepted.
const confAck = 0x6b

// confLen is the length of a configuration on the wire (encode).
const confLen = 5

// Conf is a configuration of the deployment: Rabia's NServers and NFaulty, and the positions of
// its ProxyBatchSize, ProxyBatchTimeout and LenBlockArray in batchSize's, batchMs's and blocks's
// lists.
type Conf struct {
	N       uint64 // servers: len(d.Servers), Rabia server i on server i (Conf.NServers)
	F       uint64 // faulty servers tolerated: 0 <= F, 2F < N (Conf.NFaulty; Rabia's NFaulty < NServers/2)
	Batch   uint64 // a proxy's batch: up to batchSize(Batch) client requests (Conf.ProxyBatchSize)
	BatchMs uint64 // a proxy's batch timeout: batchMs(BatchMs) ms (Conf.ProxyBatchTimeout)
	Blocks  uint64 // a ledger slot's per-phase arrays: blocks(Blocks) phases (Conf.LenBlockArray)
}

// NBatches, NBatchMs and NBlocks are the number of batch sizes, batch timeouts and per-phase array
// lengths choose picks from.
const NBatches = 4
const NBatchMs = 5
const NBlocks = 4

// batchSize is the i-th proxy batch size (i < NBatches): 1, 2, 3, 10 client requests. A proxy
// sends a batch when it is full or when its batch timeout fires with requests pending.
func batchSize(i uint64) uint64 {
	return []uint64{1, 2, 3, 10}[i]
}

// batchMs is the i-th proxy batch timeout, in ms (i < NBatchMs): 1, 2, 5, 10, 50. Time is not
// modeled, so in the theorem the values do not matter; in a test, they decide which requests a
// batch holds.
func batchMs(i uint64) uint64 {
	return []uint64{1, 2, 5, 10, 50}[i]
}

// blocks is the i-th length of a ledger slot's per-phase arrays (i < NBlocks): 2, 3, 5 or 10 (the
// last is CalcConstants'). Phase 0 and the first coin phase need 2; a slot that runs more phases
// than the arrays hold uses entries past their end.
func blocks(i uint64) uint64 {
	return []uint64{2, 3, 5, 10}[i]
}

// choose picks a configuration for ns servers at random (math/rand: in the theorem, any
// choice): ns servers, F of them faulty for an F at random with 2F < ns, and the proxies' batch
// size and batch timeout and the phase arrays' length.
func choose(ns uint64) Conf {
	return Conf{N: ns, F: uint64(rand.Intn(int((ns-1)/2) + 1)), Batch: uint64(rand.Intn(NBatches)),
		BatchMs: uint64(rand.Intn(NBatchMs)), Blocks: uint64(rand.Intn(NBlocks))}
}

// encode is c on the wire: five bytes, N, F, Batch, BatchMs and Blocks.
func (c Conf) encode() []byte {
	return []byte{byte(c.N), byte(c.F), byte(c.Batch), byte(c.BatchMs), byte(c.Blocks)}
}

// decode is the configuration b (confLen bytes) encodes, if b is one choose(ns) can pick.
func decode(b []byte, ns uint64) (Conf, bool) {
	c := Conf{N: uint64(b[0]), F: uint64(b[1]), Batch: uint64(b[2]), BatchMs: uint64(b[3]), Blocks: uint64(b[4])}
	return c, c.N == ns && 2*c.F < c.N && c.Batch < NBatches && c.BatchMs < NBatchMs && c.Blocks < NBlocks
}

// String is c for the log: "servers N, f F, batch B, batch timeout T ms, phase arrays L".
func (c Conf) String() string {
	return "servers " + digits(c.N) + ", f " + digits(c.F) + ", batch " + digits(batchSize(c.Batch)) +
		", batch timeout " + digits(batchMs(c.BatchMs)) + " ms, phase arrays " + digits(blocks(c.Blocks))
}

// configure sets Rabia's global configuration Conf as main.go's Conf.LoadConfigs does from the
// environment (a server's or a client's variables), for a deployment of nc clients in
// configuration conf: conf.N servers, conf.F of them faulty, nc clients, a proxy batch of up to
// batchSize(conf.Batch) client requests of one command each, sent after batchMs(conf.BatchMs) ms,
// the in-memory store, peers at peers; then Rabia's own CalcConstants (the ledger's length
// LenLedger = 10000, channel and buffer sizes, 8-byte keys), the per-slot phase arrays'
// length blocks(conf.Blocks) in place of CalcConstants' 10, and loadRedisVars' StorageMode 0.
func configure(peers []string, conf Conf, nc uint64) {
	c := &config.Conf
	c.Role = "svr"
	c.LogLevel = "warn"
	c.ProjectFolder = ProjectFolder
	c.Peers = peers
	c.ClosedLoop = true
	c.NServers = int(conf.N)
	c.NFaulty = int(conf.F)
	c.NClients = int(nc)
	c.NConcurrency = 1
	c.ProxyBatchSize = int(batchSize(conf.Batch))
	c.ProxyBatchTimeout = time.Duration(batchMs(conf.BatchMs)) * time.Millisecond
	c.NetworkBatchSize = 0
	c.NetworkBatchTimeout = 0
	c.ClientBatchSize = 1
	c.ClientTimeout = 0
	c.ClientThinkTime = 0
	c.NClientRequests = int(K)
	c.CalcConstants()
	c.LenBlockArray = int(blocks(conf.Blocks))
	c.StorageMode = 0
}

// sendConf sends the configuration b to the machine at addr and waits for its acknowledgment; true
// if acknowledged.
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
	log.Println("rabianet: configuration: " + conf.String())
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

// awaitConf listens on addr (retrying a failed Listen) and answers every configuration for a
// deployment of ns servers it reads with an acknowledgment (the orchestrator sends again until it
// has one); the first is sent on ch. A connection that fails, or whose bytes are not such a
// configuration, is closed without an answer.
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
		var b [confLen]byte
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
// configuration address addr (awaitConf, which goes on answering).
func waitConf(addr string, ns uint64) Conf {
	ch := make(chan Conf, 1)
	go awaitConf(addr, ns, ch)
	return <-ch
}

// netAddrs is the servers' network addresses, server i's at index i (Rabia's Conf.Peers).
func netAddrs(d Deployment) []string {
	var as []string
	for _, s := range d.Servers {
		as = append(as, s.Net)
	}
	return as
}

// serveAddrs is the clients' serve addresses, client c's at index c (remote.Check's).
func serveAddrs(d Deployment) []string {
	var as []string
	for _, c := range d.Clients {
		as = append(as, c.Serve)
	}
	return as
}

// In is an operation of the key-value map: a put of V at K (Put), or a get of K.
type In struct {
	Put bool
	K   string
	V   string
}

// Out is an operation's output: a put's (Put), a get's (Found, and the value V if found), or
// Unknown (the operation's outcome is unknown).
type Out struct {
	Unknown bool
	Put     bool
	Found   bool
	V       string
}

// Entry is one key's state in the model: its value (Cur; "" if never written, as Gen's values
// are never empty) and the values of its puts of unknown outcome that have not been seen, each of
// which may still take effect, once, or never: those made since Cur was set (Pend: if one has
// taken effect, the key's value is no longer Cur) and those made before (Old: one may have taken
// effect before Cur was set, and been overwritten). The split makes the state stand for exactly
// the configurations the history allows (two histories with the same entries allow the same
// configurations), as Equal needs.
type Entry struct {
	K    string
	Cur  string
	Old  []string
	Pend []string
}

// State is the model's state: the keys' entries (a key with none: Cur "" and nothing pending).
// With distinct put values it stands for exactly the configurations the history allows.
type State struct {
	Es []Entry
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

// cat is a followed by b, in a new slice.
func cat(a []string, b []string) []string {
	q := make([]string, len(a)+len(b))
	copy(q, a)
	copy(q[len(a):], b)
	return q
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

// find is k's entry in s (an empty one if s has none).
func find(s State, k string) Entry {
	for i := 0; i < len(s.Es); i++ {
		if s.Es[i].K == k {
			return s.Es[i]
		}
	}
	return Entry{K: k}
}

// set is s with k's entry e, in a new slice.
func set(s State, e Entry) State {
	es := make([]Entry, 0, len(s.Es)+1)
	found := false
	for i := 0; i < len(s.Es); i++ {
		if s.Es[i].K == e.K {
			es = append(es, e)
			found = true
		} else {
			es = append(es, s.Es[i])
		}
	}
	if !found {
		es = append(es, e)
	}
	return State{Es: es}
}

// step is the model's step: a put of unknown outcome is pending; an answered put sets its key's
// value (the pending puts become old); an answered get of v is one at a configuration where v is
// the key's value (already, or by a pending put of v taking effect first: then the other pending
// puts become old); a get of unknown outcome changes nothing.
func step(s State, in In, o Out) (bool, State) {
	e := find(s, in.K)
	if o.Unknown {
		if in.Put {
			return true, set(s, Entry{K: in.K, Cur: e.Cur, Old: e.Old, Pend: push(e.Pend, in.V)})
		}
		return true, s
	}
	if in.Put {
		return o.Put, set(s, Entry{K: in.K, Cur: in.V, Old: cat(e.Old, e.Pend), Pend: nil})
	}
	if o.Put {
		return false, s
	}
	v := ""
	if o.Found {
		v = o.V
	}
	if v == e.Cur {
		return true, s
	}
	all := cat(e.Old, e.Pend)
	if v != "" && has(all, v) {
		return true, set(s, Entry{K: in.K, Cur: v, Old: erase(all, v), Pend: nil})
	}
	return false, s
}

// equalStrs reports whether a and b are the same list.
func equalStrs(a []string, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	for i := 0; i < len(a); i++ {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

// equal reports whether a and b are the same state (as values: the same entries in the same
// order).
func equal(a State, b State) bool {
	if len(a.Es) != len(b.Es) {
		return false
	}
	for i := 0; i < len(a.Es); i++ {
		if a.Es[i].K != b.Es[i].K || a.Es[i].Cur != b.Es[i].Cur || !equalStrs(a.Es[i].Old, b.Es[i].Old) ||
			!equalStrs(a.Es[i].Pend, b.Es[i].Pend) {
			return false
		}
	}
	return true
}

// Model is the key-value map with pending puts, as a porcupine model. Inputs are Ins, outputs
// Outs.
func Model() porcupine.Model {
	return porcupine.Model{
		Init: func() any { return State{} },
		Step: func(state, input, output any) (bool, any) {
			ok, s := step(state.(State), input.(In), output.(Out))
			return ok, s
		},
		Equal: func(a, b any) bool { return equal(a.(State), b.(State)) },
	}
}

// Codec is the map's codec: an input as a byte (1: a put), the key's length in 8 bytes, the key,
// the value; an output as a byte (0: a get not found, 1: found, 2: a put's, 3: unknown) and the
// value.
func Codec() remote.Codec {
	return remote.Codec{
		EncIn: func(in any) []byte {
			x := in.(In)
			b := make([]byte, 9, 9+len(x.K)+len(x.V))
			if x.Put {
				b[0] = 1
			}
			putU64(b[1:], uint64(len(x.K)))
			b = append(b, []byte(x.K)...)
			return append(b, []byte(x.V)...)
		},
		DecIn: func(b []byte) (any, bool) {
			if len(b) < 9 || b[0] > 1 {
				return nil, false
			}
			n := getU64(b[1:])
			if n > uint64(len(b)-9) {
				return nil, false
			}
			return In{Put: b[0] == 1, K: string(b[9 : 9+n]), V: string(b[9+n:])}, true
		},
		EncOut: func(out any) []byte {
			o := out.(Out)
			b := make([]byte, 1, 1+len(o.V))
			if o.Unknown {
				b[0] = 3
			} else if o.Put {
				b[0] = 2
			} else if o.Found {
				b[0] = 1
			}
			return append(b, []byte(o.V)...)
		},
		DecOut: func(b []byte) (any, bool) {
			if len(b) < 1 || b[0] > 3 {
				return nil, false
			}
			return Out{Unknown: b[0] == 3, Put: b[0] == 2, Found: b[0] == 1, V: string(b[1:])}, true
		},
		IsRead:    func(in any) bool { return !in.(In).Put },
		Unknown:   func(in any) any { return Out{Unknown: true} },
		IsUnknown: func(out any) bool { return out.(Out).Unknown },
	}
}

// putU64 writes x into b's first 8 bytes, little-endian.
func putU64(b []byte, x uint64) {
	for i := uint64(0); i < 8; i++ {
		b[i] = byte(x >> (8 * i))
	}
}

// getU64 is b's first 8 bytes, little-endian.
func getU64(b []byte) uint64 {
	x := uint64(0)
	for i := uint64(0); i < 8; i++ {
		x = x | (uint64(b[i]) << (8 * i))
	}
	return x
}

// mix is a fixed hash of client c's round r (multiply-xorshift, wrapping uint64 arithmetic): Gen's
// key for the round is mix(c, r) mod NKeys, so the rounds spread over the keys (TestGen checks it
// for the clients and rounds of a run) without a fixed per-client pattern of the keys' order and without state.
func mix(c uint64, r uint64) uint64 {
	x := c*0x9E3779B97F4A7C15 + r*0xBF58476D1CE4E5B9 + 1
	x ^= x >> 31
	x *= 0x94D049BB133111EB
	x ^= x >> 29
	return x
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

// Gen is client c's j-th input: a put (j even) and then a get (j odd) of the same key, round j/2's
// key "key0000<mix(c, j/2) mod NKeys>" (KeyLen, 8 bytes; the get reads the key its own put wrote,
// and every key is written and read by several clients); put values "v<c>-<j>" (c and j in
// decimal) are distinct and never empty.
func Gen(c uint64, j uint64) In {
	k := "key0000" + digit(mix(c, j/2)%NKeys)
	if j%2 == 0 {
		return In{Put: true, K: k, V: "v" + digits(c) + "-" + digits(j)}
	}
	return In{Put: false, K: k, V: ""}
}

// gens is remote's generator over Gen for nc clients: client c's next input (lintest's generator
// is given the client only; each client's count of the inputs it was given is its own atomic
// counter). A client index outside the deployment's (which remote.Check never passes) gets its
// first input.
func gens(nc uint64) func(int) any {
	next := make([]uint64, nc)
	return func(c int) any {
		if c < 0 || uint64(c) >= nc {
			return Gen(uint64(c), 0)
		}
		j := atomic.AddUint64(&next[c], 1) - 1
		return Gen(uint64(c), j)
	}
}

// attempt is AttemptMs as a duration.
func attempt() time.Duration {
	return time.Duration(AttemptMs) * time.Millisecond
}

// Orch is the orchestrator machine's program: it returns at once if d is not well formed
// (WellFormed); otherwise it chooses and sends the configuration (Configure), waits a random 0 to
// StartMs, draws each client's number of operations, 1 to K, and panics unless porcupine accepts
// the history of the clients' operations (remote.Check).
func Orch(d Deployment) {
	if !WellFormed(d) {
		return
	}
	Configure(d, choose(uint64(len(d.Servers))))
	time.Sleep(time.Duration(rand.Intn(int(StartMs)+1)) * time.Millisecond)
	remote.Check(Model(), serveAddrs(d), Codec(), gens(uint64(len(d.Clients))), 1+rand.Intn(int(K)), attempt())
}

// Sys is a client machine's view of the deployment: the configuration, its one Rabia client
// endpoint (internal/tcp's ClientTCP: one connection to its proxy, kept for all of the client's
// operations, as Rabia's client keeps it) and the sequence number of its next request, which mu
// guards (remote.Serve runs one operation at a time, but remote.ServeClient's contract lets its
// newClient hand the same system to any number of callers, so Op locks: notes/dsv-rabia.md).
type Sys struct {
	conf Conf
	t    *tcp.ClientTCP
	mu   *sync.Mutex
	next uint32
}

// mkClient is client c's side of the well-formed deployment d in the configuration conf: it
// configures Rabia's Conf from it (as the servers do) and connects client c, with Rabia client id
// c, to the proxy of server c mod N (Rabia's "modulo" distribution), through ClientTcpInit and
// Connect (which dials until it connects, sends the handshake and starts the endpoint's send and
// receive routines).
func mkClient(d Deployment, conf Conf, c uint64) *Sys {
	configure(netAddrs(d), conf, uint64(len(d.Clients)))
	t := tcp.ClientTcpInit(uint32(c), d.Servers[c%conf.N].Proxy)
	t.Connect()
	return &Sys{conf: conf, t: t, mu: new(sync.Mutex)}
}

// command is a client command as Rabia's carry it (Command.Commands; roles/client's
// sendOneRequest): the operation type ("0" a write, "1" a read), the key (KeyLen bytes: Gen's keys
// have that length) and a write's value.
func command(in In) string {
	if in.Put {
		return "0" + in.K + in.V
	}
	return "1" + in.K
}

// Op is client c's operation, run on client machine c with its endpoint (mkClient's Sys), one
// request as Rabia's closed-loop client sends it: a Command with the client's id, a fresh sequence
// number and one command ("0"+key+value for a put, "1"+key for a get) on the endpoint's send
// channel; then the client waits for the reply with that sequence number on the endpoint's
// receive channel (replies with another sequence number, to an earlier operation that gave up,
// are skipped), for at most OpMs: no reply in time is an unknown outcome, and the client goes on
// with a fresh sequence number. The reply's command is the proxy's execution result: "0"+key+"ok"
// for a put, "1"+key+value for a get (an empty value: not found; Gen's values are never empty).
func Op(x *Sys, c uint64, in In) Out {
	x.mu.Lock()
	out := op1(x, c, in)
	x.mu.Unlock()
	return out
}

// SeqBudget bounds a client's sequence numbers (Rabia's proxy numbers a client's requests by them,
// in increasing order): an operation past it answers unknown without sending anything. The
// orchestrator makes K operations per client; remote.ServeClient's contract allows any number.
const SeqBudget uint32 = 1 << 29

// op1 is Op's body, run with x.mu held.
func op1(x *Sys, c uint64, in In) Out {
	if x.next >= SeqBudget {
		return Out{Unknown: true}
	}
	seq := x.next
	x.next++
	x.t.SendChan <- message.Command{CliId: uint32(c), CliSeq: seq, Commands: []string{command(in)}}
	timeout := time.After(time.Duration(OpMs) * time.Millisecond)
	for {
		select {
		case rep := <-x.t.RecvChan:
			if rep.CliSeq != seq {
				continue
			}
			if len(rep.Commands) != 1 {
				panic("rabianet: a reply without one result")
			}
			r := rep.Commands[0]
			if in.Put {
				return Out{Put: true}
			}
			if uint64(len(r)) < 1+KeyLen {
				panic("rabianet: a get's result shorter than its key")
			}
			v := r[1+KeyLen:]
			return Out{Found: v != "", V: v}
		case <-timeout:
			return Out{Unknown: true}
		}
	}
}

// Client is the program of the machine of d's client c (0 <= c < len(d.Clients)): it returns at
// once if d is not well formed (WellFormed) or c is not a client's index; otherwise it runs
// client c (runClient).
func Client(d Deployment, c uint64) {
	if !WellFormed(d) || uint64(len(d.Clients)) <= c {
		return
	}
	runClient(d, c)
}

// runClient is client c's program in the well-formed deployment d: it waits for the configuration
// and makes its Rabia client endpoint, once before serving (remote.ServeClient's newClient may be
// called any number of times as far as its contract says, and a second endpoint of client id c
// would reuse its sequence numbers), then serves the orchestrator's calls at d.Clients[c].Serve
// with Op. It never returns.
func runClient(d Deployment, c uint64) {
	sys := mkClient(d, waitConf(d.Clients[c].Conf, uint64(len(d.Servers))), c)
	newClient := func(id int) any {
		return sys
	}
	op := func(s any, in any) any {
		return Op(s.(*Sys), c, in.(In))
	}
	remote.ServeClient(int(c), d.Clients[c].Serve, newClient, op, Codec(), attempt())
}

// Server is the program of the machine of d's server i (0 <= i < len(d.Servers)): it returns at
// once if d is not well formed (WellFormed) or i is not a server's index; otherwise it waits for
// the configuration, then runs Rabia server i (runServer: main.go's RunServer without the
// benchmark controller). It never returns then.
func Server(d Deployment, i uint64) {
	if !WellFormed(d) || uint64(len(d.Servers)) <= i {
		return
	}
	conf := waitConf(d.Servers[i].Conf, uint64(len(d.Servers)))
	runServer(d, conf, i)
	for {
		time.Sleep(10 * time.Second)
	}
}

// runServer runs Rabia server i of the well-formed deployment d in the configuration conf, its
// proxy at d.Servers[i].Proxy and its network layer at d.Servers[i].Net, the peers every server's
// network address: ServerInit, Prologue (the signal listener, the network layer's connections to
// every server, itself included, the proxy's accept routine, the terminal logger), then
// ServerMain (the proxy, network and consensus routines; it returns only when the server is told
// to exit, which nothing in the deployment does).
func runServer(d Deployment, conf Conf, i uint64) {
	configure(netAddrs(d), conf, uint64(len(d.Clients)))
	svr := server.ServerInit(uint32(i), d.Servers[i].Proxy, d.Servers[i].Net)
	svr.Prologue()
	svr.ServerMain()
}
