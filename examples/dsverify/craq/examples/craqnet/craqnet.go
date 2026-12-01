// Package craqnet is a key-value store replicated by go-craq's chain replication (CRAQ:
// despreston/go-craq, dsverify-lab's craq-bump-1 fork) over net/rpc over HTTP (go-craq's
// transport/netrpc, as its cmd/node and cmd/coordinator serve it), whose clients each run on a
// machine of their own, checked by porcupine on an orchestrator machine (examples/lib/remote). A
// deployment d (Deployment, deployment.go: the coordinator, 1 to MaxNodes chain nodes and at least
// one client, at the addresses d gives) has the coordinator's machine, one machine per chain node
// and per client, and the orchestrator's, each running one of four programs, which receive d and
// first check it (WellFormed), returning at once if it fails:
//
//   - the orchestrator (Orch): it chooses a configuration (choose: the chain's N nodes are every
//     chain machine, N = len(d.Nodes); at random, how many of them join only after the clients
//     have started, Late, 0 to 2 and fewer than N, and where the clients read) and one or two
//     removals (plan), and sends them to every client machine and every chain machine
//     (configure), each until it acknowledges it; then remote.Check of the clients' puts and
//     gets, 1 to K each (a number drawn at random), made at the clients' own machines, against
//     the key-value map with pending puts (Model): it panics unless porcupine accepts the history;
//   - client c's machine, 0 <= c < len(d.Clients) (Client): it waits for the configuration, then
//     remote.ServeClient at d.Clients[c].Serve, whose operation is a put through the
//     coordinator's Write or a get at a chain node's Read, each on a connection of its own (op);
//     the machine also asks the coordinator for the removals the orchestrator planned for it;
//   - the coordinator's machine (Coordinator): go-craq's coordinator (cmd/coordinator's main
//     without flags), serving net/rpc over HTTP at d.Coordinator;
//   - chain machine i's, 0 <= i < len(d.Nodes) (Node): it waits for the configuration, then runs
//     chain node i over the in-memory store (cmd/node's main without flags) at d.Nodes[i].RPC,
//     which announces itself to the coordinator (AddNode) after a delay (joinMs: the Late last
//     nodes only after the clients have started). Every chain machine runs a node.
//
// The removals: each asked for by a client machine once a random number of its client's
// operations have ended: the coordinator's RemoveNode of a random chain node, over net/rpc, as the
// coordinator's ping loop calls it when a ping fails. Where the clients read: each at a chain node
// of its own (client c at node c mod N, CRAQ's apportioned reads), or all at the chain's tail when
// the clients start (node N-1-Late, chain replication's reads).
//
// The workload. Each client's operations are drawn at random (Gen, gens): a put (one in two) or a
// get, of one of the keys "k0".."k<NKeys-1>"; client c's j-th operation, if a put, puts "v<c>-<j>",
// so that no two puts put the same value. A put
// whose call fails has an unknown outcome (Out{Unknown: true}): it may have taken effect, may take
// effect later, or never. A get that fails is retried by remote (a read); if no attempt answers,
// its outcome is unknown too, and constrains nothing.
//
// What porcupine is asked to accept. The model (Model) accepts a history only if its operations
// can be put in one order, consistent with real time (an operation that returned before another
// was called comes first), in which every answered put sets its key to its value, every answered
// get returns its key's value at its point (not found if none), and every put of unknown outcome
// takes effect once, at some point after its call, or never. So a get that returns a value no put
// of its key wrote, or a value overwritten before the get was called (a stale read), or nothing
// after an answered put of its key, is rejected.
//
// Faults (lost, late, cut connections, refused dials) come from the network; nothing here makes
// any. Time is not modeled in the theorem: the delays only shape the runs of the tests.
//
// (dsverify-lab's kit ran its own remote driver, recorder and key-value checker, with Gen's
// inputs a function of the client and the round; here they are remote's, lintest's and
// porcupine's, and remote's generator sees the client only, so Gen picks at random.)
package craqnet

import (
	"io"
	"log"
	"math/rand"
	"net"
	"net/http"
	"net/rpc"
	"sync"
	"sync/atomic"
	"time"

	"github.com/anishathalye/porcupine"
	"github.com/despreston/go-craq/coordinator"
	"github.com/despreston/go-craq/node"
	"github.com/despreston/go-craq/store/kv"
	"github.com/despreston/go-craq/transport/netrpc"
	"github.com/goose-lang/primitive"
	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
)

// The configuration: K operations at most per client (Orch draws 1 to K), the chain machines'
// join delays (JoinMs apart, the late ones LateMs apart after StartMs), the keys NKeys, the wait
// before a retry RetryMs, an idle machine's sleep IdleMs.
const (
	K       uint64 = 6
	JoinMs  uint64 = 300
	LateMs  uint64 = 300
	StartMs uint64 = 2000
	NKeys   uint64 = 2
	RetryMs uint64 = 100
	IdleMs  uint64 = 10000
)

// AttemptMs bounds one call between the orchestrator and a client machine.
const AttemptMs uint64 = 5000

// confAck is a machine's answer to a configuration it accepted.
const confAck = 0x6b

// ConfLen is a configuration message's length in bytes (Conf.encode).
const ConfLen = 8

// MaxRemovals is the most removals plan picks, and the most a message carries.
const MaxRemovals = 2

// MaxLate is the most chain nodes that join late.
const MaxLate = 2

// Conf is a configuration of the deployment.
type Conf struct {
	N        uint64 // chain nodes: every chain machine, len(d.Nodes)
	Late     uint64 // of them, the last Late (0 to MaxLate, fewer than N) join after the clients have started
	ReadTail uint64 // 1: every get reads at node N-1-Late (the tail when the clients start); 0: client c's at node c mod N
}

// removal is a planned removal: once After of client Client's operations have ended, client
// machine Client asks the coordinator to remove chain node Node (an index into d.Nodes).
type removal struct {
	Client uint64
	Node   uint64
	After  uint64
}

// rnd is a number below n, at random (in the theorem, any).
func rnd(n uint64) uint64 {
	return primitive.RandomUint64() % n
}

// choose picks a configuration of n chain nodes (1 <= n <= MaxNodes) at random.
func choose(n uint64) Conf {
	lates := uint64(MaxLate + 1)
	if n < lates {
		lates = n
	}
	return Conf{N: n, Late: rnd(lates), ReadTail: rnd(2)}
}

// plan picks one or two removals at random, for nc clients (nc >= 1): each asked for by a random
// client machine, of a random chain node of conf (one that has not joined yet, or was removed
// already, is unknown to the coordinator, which refuses it), once 1 to K-1 of that client's
// operations have ended.
func plan(conf Conf, nc uint64) []removal {
	var rs []removal
	n := 1 + rnd(MaxRemovals)
	for i := uint64(0); i < n; i++ {
		rs = append(rs, removal{Client: rnd(nc), Node: rnd(conf.N), After: 1 + rnd(K-1)})
	}
	return rs
}

// mine is the removals of rs that client c asks for, in rs's order.
func mine(rs []removal, c uint64) []removal {
	var m []removal
	for _, r := range rs {
		if r.Client == c {
			m = append(m, r)
		}
	}
	return m
}

// encode is c with the removals rs (at most MaxRemovals, all of one client) on the wire: ConfLen
// bytes, N, Late, ReadTail, the number of removals, then each removal's Node and After (zero
// bytes for the ones missing).
func (c Conf) encode(rs []removal) []byte {
	b := make([]byte, ConfLen)
	b[0] = byte(c.N)
	b[1] = byte(c.Late)
	b[2] = byte(c.ReadTail)
	b[3] = byte(len(rs))
	for i, r := range rs {
		b[4+2*i] = byte(r.Node)
		b[5+2*i] = byte(r.After)
	}
	return b
}

// decode is the configuration and the removals b encodes, if b is a message configure can send
// in a deployment of n chain nodes (the removals' Client, which is not on the wire, is 0: a client
// machine's are its own).
func decode(b []byte, n uint64) (Conf, []removal, bool) {
	conf := Conf{N: uint64(b[0]), Late: uint64(b[1]), ReadTail: uint64(b[2])}
	if conf.N != n || conf.Late > MaxLate || conf.Late >= conf.N || conf.ReadTail > 1 || uint64(b[3]) > MaxRemovals {
		return conf, nil, false
	}
	var rs []removal
	for i := uint64(0); i < uint64(b[3]); i++ {
		r := removal{Client: 0, Node: uint64(b[4+2*i]), After: uint64(b[5+2*i])}
		if r.Node >= conf.N || r.After < 1 || r.After >= K {
			return conf, nil, false
		}
		rs = append(rs, r)
	}
	return conf, rs, true
}

// String is c for the log.
func (c Conf) String() string {
	reads := "apportioned reads"
	if c.ReadTail == 1 {
		reads = "reads at node " + digits(c.N-1-c.Late)
	}
	return "chain of " + digits(c.N) + ", " + digits(c.Late) + " joining late, " + reads
}

// configure sends the configuration conf to every client machine of d, each with the removals of
// rs it asks for, and to every chain machine, each until it acknowledges it.
func configure(d Deployment, conf Conf, rs []removal) {
	log.Println("craqnet: configuration: " + conf.String() + ", " + digits(uint64(len(rs))) + " removals")
	for c := 0; c < len(d.Clients); c++ {
		for !sendConf(d.Clients[c].Conf, conf.encode(mine(rs, uint64(c)))) {
			time.Sleep(time.Duration(RetryMs) * time.Millisecond)
		}
	}
	for i := 0; i < len(d.Nodes); i++ {
		for !sendConf(d.Nodes[i].Conf, conf.encode(nil)) {
			time.Sleep(time.Duration(RetryMs) * time.Millisecond)
		}
	}
}

// sendConf sends the configuration message b to the machine at addr and waits for its
// acknowledgment; true if acknowledged.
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

// msg is a configuration message as a machine decoded it.
type msg struct {
	conf Conf
	rs   []removal
}

// awaitConf listens on addr (retrying a failed Listen) and answers every configuration message
// for n chain nodes it reads with an acknowledgment (the orchestrator sends again until it has
// one); the first is sent on ch. A connection that fails, or whose bytes are not such a
// configuration message, is closed without an answer.
func awaitConf(addr string, n uint64, ch chan msg) {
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
		var b [ConfLen]byte
		if _, err := io.ReadFull(c, b[:]); err == nil {
			if conf, rs, ok := decode(b[:], n); ok {
				if first {
					ch <- msg{conf: conf, rs: rs}
					first = false
				}
				c.Write([]byte{confAck})
			}
		}
		c.Close()
	}
}

// In is an operation's input: a put of V at K, or a get of K.
type In struct {
	Put bool
	K   string
	V   string
}

// Out is an operation's output: unknown (a put or get whose outcome is unknown), or a put's
// success, or a get's answer (Found, and the value V if found).
type Out struct {
	Unknown bool
	Found   bool
	V       string
}

// pend is a put whose outcome is unknown: it may take effect at any later point, or never.
type pend struct {
	K string
	V string
}

// State is the model's state: the map (a key it lacks is not found) and the puts pending.
type State struct {
	M    map[string]string
	Pend []pend
}

// copyMap is a fresh map with m's contents.
func copyMap(m map[string]string) map[string]string {
	c := make(map[string]string)
	for k, v := range m {
		c[k] = v
	}
	return c
}

// set is s with k mapped to v (a fresh map).
func set(m map[string]string, k string, v string) map[string]string {
	c := copyMap(m)
	c[k] = v
	return c
}

// pushPend is p with (k, v) appended (a fresh slice).
func pushPend(p []pend, k string, v string) []pend {
	q := make([]pend, len(p)+1)
	copy(q, p)
	q[len(p)] = pend{K: k, V: v}
	return q
}

// findPend is the index of a put of v at k pending in p, and whether there is one.
func findPend(p []pend, k string, v string) (int, bool) {
	for i := 0; i < len(p); i++ {
		if p[i].K == k && p[i].V == v {
			return i, true
		}
	}
	return 0, false
}

// erasePend is p without its element i (a fresh slice).
func erasePend(p []pend, i int) []pend {
	q := make([]pend, 0, len(p))
	for j := 0; j < len(p); j++ {
		if j != i {
			q = append(q, p[j])
		}
	}
	return q
}

// step is the model's step from s on input in with output o: an unknown put becomes pending, an
// unknown get changes nothing; a put sets its key; a get answers its key's value, or the value of
// a put pending at its key, which takes effect then.
func step(s State, in In, o Out) (bool, State) {
	if o.Unknown {
		if in.Put {
			return true, State{M: s.M, Pend: pushPend(s.Pend, in.K, in.V)}
		}
		return true, s
	}
	if in.Put {
		if o.Found || o.V != "" {
			return false, s
		}
		return true, State{M: set(s.M, in.K, in.V), Pend: s.Pend}
	}
	v, found := s.M[in.K]
	if !o.Found {
		if o.V != "" {
			return false, s
		}
		return !found, s
	}
	if found && v == o.V {
		return true, s
	}
	if i, ok := findPend(s.Pend, in.K, o.V); ok {
		return true, State{M: set(s.M, in.K, o.V), Pend: erasePend(s.Pend, i)}
	}
	return false, s
}

// Model is the key-value map with pending puts, as a porcupine model. Its Equal is always false
// (porcupine then never merges two states it reached; only slower): a state does not determine the
// configurations it stands for (a pending put may have taken effect before a later put of its key
// overwrote it, or not, depending on the order of the history), so equal states need not be the
// same model state (notes/dsv-craq.md, P2).
func Model() porcupine.Model {
	return porcupine.Model{
		Init: func() any { return State{M: make(map[string]string)} },
		Step: func(state, input, output any) (bool, any) {
			ok, s := step(state.(State), input.(In), output.(Out))
			return ok, s
		},
		Equal: func(a, b any) bool { return false },
	}
}

// encStr appends s to b, its length (one byte) first; s is shorter than 256 bytes.
func encStr(b []byte, s string) []byte {
	b = append(b, byte(len(s)))
	return append(b, []byte(s)...)
}

// decStr is the string encStr put at b's start and the rest of b, if b starts with one.
func decStr(b []byte) (string, []byte, bool) {
	if len(b) < 1 || uint64(len(b)) < 1+uint64(b[0]) {
		return "", nil, false
	}
	n := uint64(b[0])
	return string(b[1 : 1+n]), b[1+n:], true
}

// flag is 1 for true, 0 for false.
func flag(x bool) byte {
	if x {
		return 1
	}
	return 0
}

// Codec is the model's inputs and outputs on the wire between the orchestrator and the client
// machines: an input is the put flag, then K and V; an output the unknown and found flags, then V.
func Codec() remote.Codec {
	return remote.Codec{
		EncIn: func(in any) []byte {
			x := in.(In)
			return encStr(encStr([]byte{flag(x.Put)}, x.K), x.V)
		},
		DecIn: func(b []byte) (any, bool) {
			if len(b) < 1 || b[0] > 1 {
				return nil, false
			}
			k, r, ok := decStr(b[1:])
			if !ok {
				return nil, false
			}
			v, r2, ok2 := decStr(r)
			if !ok2 || len(r2) != 0 {
				return nil, false
			}
			return In{Put: b[0] == 1, K: k, V: v}, true
		},
		EncOut: func(out any) []byte {
			o := out.(Out)
			return encStr([]byte{flag(o.Unknown), flag(o.Found)}, o.V)
		},
		DecOut: func(b []byte) (any, bool) {
			if len(b) < 2 || b[0] > 1 || b[1] > 1 {
				return nil, false
			}
			v, r, ok := decStr(b[2:])
			if !ok || len(r) != 0 {
				return nil, false
			}
			return Out{Unknown: b[0] == 1, Found: b[1] == 1, V: v}, true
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

// Gen is client c's j-th input, at random (in the theorem, any choice): a put (one in two) or a
// get, of one of the keys "k0".."k<NKeys-1>"; a put's value is "v<c>-<j>" (c and j in decimal), so
// that no two operations put the same value.
func Gen(c uint64, j uint64) In {
	n := primitive.RandomUint64()
	k := "k" + digit((n/2)%NKeys)
	if n%2 == 0 {
		return In{Put: true, K: k, V: "v" + digits(c) + "-" + digits(j)}
	}
	return In{Put: false, K: k, V: ""}
}

// gens is remote's generator over Gen for nc clients: client c's next input (remote's generator is
// given the client only; each client's count of the inputs it was given is its own atomic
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

// serveAddrs is the client machines' serve addresses of d, in d's order (remote.Check's).
func serveAddrs(d Deployment) []string {
	var as []string
	for _, c := range d.Clients {
		as = append(as, c.Serve)
	}
	return as
}

// Orch is the orchestrator machine's program in the deployment d: if d is well formed, it chooses
// the configuration and the removals, sends them, waits StartMs for the chain to form, then checks
// the clients' operations, a random 1 to K each (remote.Check panics if porcupine rejects the
// history). The wait matters only to tests (time is not modeled: the theorem allows any delay).
func Orch(d Deployment) {
	if !WellFormed(d) {
		return
	}
	conf := choose(uint64(len(d.Nodes)))
	configure(d, conf, plan(conf, uint64(len(d.Clients))))
	time.Sleep(time.Duration(StartMs) * time.Millisecond)
	remote.Check(Model(), serveAddrs(d), Codec(), gens(uint64(len(d.Clients))), 1+rand.Intn(int(K)), attempt())
}

// Sys is a client machine's view of the deployment: the deployment, the configuration, and the
// number of its client's operations that have ended.
type Sys struct {
	d     Deployment
	conf  Conf
	mu    sync.Mutex
	ended uint64
}

// newSys is client machine c's side of the deployment d: it waits for the configuration,
// registers the net/rpc codec (the model's; nothing in the real build) and starts the removals
// this machine asks for.
func newSys(d Deployment, c uint64) *Sys {
	ch := make(chan msg, 1)
	go awaitConf(d.Clients[c].Conf, uint64(len(d.Nodes)), ch)
	m := <-ch
	Register()
	s := &Sys{d: d, conf: m.conf}
	go s.remove(m.rs)
	return s
}

// end counts an operation that ended (returned or not).
func (s *Sys) end() {
	s.mu.Lock()
	s.ended++
	s.mu.Unlock()
}

// remove makes the removals rs: once each one's number of this client's operations have ended,
// it asks the coordinator to remove the chain node, as the coordinator's ping loop does when a
// ping fails (CoordinatorClient.RemoveNode over net/rpc, on a connection of its own); a failed
// call is not retried.
func (s *Sys) remove(rs []removal) {
	for _, r := range rs {
		for {
			s.mu.Lock()
			e := s.ended
			s.mu.Unlock()
			if e >= r.After {
				break
			}
			time.Sleep(time.Duration(RetryMs) * time.Millisecond)
		}
		log.Println("craqnet: removing node " + digits(r.Node))
		cc := netrpc.NewCoordinatorClient()
		if err := cc.Connect(s.d.Coordinator); err == nil {
			cc.RemoveNode(s.d.Nodes[r.Node].RPC)
			cc.Close()
		}
	}
}

// errNotFound is go-craq's Node.Read error for a key its store does not have.
const errNotFound = "key doesn't exist"

// readAt is the chain node client c's gets read at.
func (s *Sys) readAt(c uint64) uint64 {
	if s.conf.ReadTail == 1 {
		return s.conf.N - 1 - s.conf.Late
	}
	return c % s.conf.N
}

// op is client c's operation, on a connection of its own: a put is the coordinator's Write, a
// get is a chain node's Read (readAt). Out{Unknown: true} on any error but a get's errNotFound.
func op(s *Sys, c uint64, x In) Out {
	if x.Put {
		cc := netrpc.NewCoordinatorClient()
		if err := cc.Connect(s.d.Coordinator); err != nil {
			return Out{Unknown: true}
		}
		err := cc.Write(x.K, []byte(x.V))
		cc.Close()
		if err != nil {
			return Out{Unknown: true}
		}
		return Out{}
	}
	nc := netrpc.NewNodeClient()
	if err := nc.Connect(s.d.Nodes[s.readAt(c)].RPC); err != nil {
		return Out{Unknown: true}
	}
	_, v, err := nc.Read(x.K)
	nc.Close()
	if err != nil {
		if se, ok := err.(rpc.ServerError); ok && string(se) == errNotFound {
			return Out{}
		}
		return Out{Unknown: true}
	}
	return Out{Found: true, V: string(v)}
}

// Client is client machine c's program in the deployment d: if d is well formed and has a client
// c, remote.ServeClient at d.Clients[c].Serve with its view of the deployment (newSys, made
// before: it waits for the configuration once, which remote's newClient may not need) and op. It
// then never returns.
func Client(d Deployment, c uint64) {
	if !WellFormed(d) || uint64(len(d.Clients)) <= c {
		return
	}
	s := newSys(d, c)
	newClient := func(id int) any {
		return s
	}
	opc := func(sys any, in any) any {
		s := sys.(*Sys)
		o := op(s, c, in.(In))
		s.end()
		return o
	}
	remote.ServeClient(int(c), d.Clients[c].Serve, newClient, opc, Codec(), attempt())
}

// joinMs is chain node i's delay, after the configuration arrived, before it announces itself to
// the coordinator (Node.Start's AddNode): JoinMs apart in index order, and the last conf.Late
// nodes only after the clients have started (StartMs, then LateMs apart), each plus a random 0 to
// JoinMs (so two neighbours may join in either order; time is not modeled).
func joinMs(i uint64, conf Conf) uint64 {
	j := uint64(rand.Intn(int(JoinMs) + 1))
	early := conf.N - conf.Late
	if i < early {
		return (i+1)*JoinMs + j
	}
	return StartMs + (i-early+1)*LateMs + j
}

// Coordinator is the coordinator machine's program in the deployment d (cmd/coordinator's main
// without flags): if d is well formed, go-craq's coordinator, its net/rpc server over HTTP at
// d.Coordinator and its ping loop. It returns only if the server cannot listen.
func Coordinator(d Deployment) {
	if !WellFormed(d) {
		return
	}
	Register()
	c := coordinator.New(netrpc.NewNodeClient)
	cb := netrpc.CoordinatorBinding{Svc: c}
	if err := rpc.RegisterName("RPC", &cb); err != nil {
		return
	}
	rpc.HandleHTTP()
	go c.Start()
	http.ListenAndServe(d.Coordinator, nil)
}

// Node is chain machine i's program in the deployment d: if d is well formed and has a chain node
// i, it waits for the configuration, then runs chain node i (runNode); it then never returns.
func Node(d Deployment, i uint64) {
	if !WellFormed(d) || uint64(len(d.Nodes)) <= i {
		return
	}
	Register()
	ch := make(chan msg, 1)
	go awaitConf(d.Nodes[i].Conf, uint64(len(d.Nodes)), ch)
	m := <-ch
	runNode(d, i, m.conf)
	for {
		time.Sleep(time.Duration(IdleMs) * time.Millisecond)
	}
}

// runNode runs chain node i of d (cmd/node's main without flags and logging, over the in-memory
// store): its net/rpc server at d.Nodes[i].RPC, and its announcement to the coordinator joinMs
// after the configuration arrived. It returns only if the server cannot listen.
func runNode(d Deployment, i uint64, conf Conf) {
	addr := d.Nodes[i].RPC
	n := node.New(node.Opts{
		Address:           addr,
		CdrAddress:        d.Coordinator,
		PubAddress:        addr,
		Store:             kv.New(),
		Transport:         netrpc.NewNodeClient,
		CoordinatorClient: netrpc.NewCoordinatorClient(),
	})
	nb := netrpc.NodeBinding{Svc: n}
	if err := rpc.RegisterName("RPC", &nb); err != nil {
		return
	}
	rpc.HandleHTTP()
	go func() {
		time.Sleep(time.Duration(joinMs(i, conf)) * time.Millisecond)
		n.Start()
	}()
	http.ListenAndServe(addr, nil)
}
