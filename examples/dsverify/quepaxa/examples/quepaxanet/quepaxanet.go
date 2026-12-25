// Package quepaxanet is a key-value store replicated by QuePaxa (dsverify-lab's quepaxa-bump-1 fork,
// notes/dsv-quepaxa.md) over TCP (Go's net package, and gRPC between the replicas' proposers and
// recorders), whose clients each run on a machine of their own, checked by porcupine on an
// orchestrator machine (examples/lib/remote). A deployment d (Deployment, deployment.go: MinServers
// (1) to MaxServers servers, at least one client, len(d.Servers) * len(d.Clients) * K below MaxSlots, at
// the addresses d gives) has one machine per server and per client and the orchestrator's, each
// running one of three programs, which receive d and first check it (WellFormed), returning at once
// if it fails:
//
//   - the orchestrator (Orch): it chooses a configuration at random (choose: the number of
//     replicas N is len(d.Servers); server mode 0 or 1, a pipeline of 1 to 5 slots, epochs of 1 to
//     5 slots, a leader timeout of 5 to 40 ms) and sends it to every client machine and every
//     server (Configure), each until it acknowledges it; then remote.Check of the clients'
//     operations, 1 to K each (a number drawn at random), made at the clients' own machines,
//     against the key-value map with pending puts (Model, model.go): it panics unless porcupine
//     accepts the history;
//   - client c's machine, 0 <= c < len(d.Clients) (Client): it waits for the configuration and
//     makes its QuePaxa client (name ClientName+c: it listens at d.Clients[c].Client for the
//     replicas' connections back and connects to every replica's proxy), then remote.ServeClient
//     at d.Clients[c].Serve, whose operation is Op over that client (at most K requests: later
//     operations are unknown);
//   - server i's machine, 0 <= i < len(d.Servers) (Server): it waits for the configuration, then
//     runs QuePaxa replica i+1 (its proxy, its recorder served over gRPC, its proposers), as
//     replica/main.go runs it. Every server is a replica. Before anything else it returns if its
//     environment names an HTTP proxy (proxyEnvSet): grpc-go would send the replica's dials to the
//     proxy. The other two programs make no gRPC connection and do not look.
//
// The workload. Client c's j-th operation (Gen) is a put (j even) and then a get (j odd) of the
// same key, one of NKeys keys of KeyLen bytes; a put's value "v<c>-<j>" names its client, so two
// puts never write the same value. An operation that gets no answer in time has an unknown outcome
// (Out{Unknown: true}): a put may have taken effect, may take effect later, or never (the model's
// pending put); a get changes nothing.
//
// What porcupine is asked to accept. The model (Model) accepts a history only if its operations
// can be put in one order, consistent with real time (an operation that returned before another
// was called comes first), in which every answered put sets its key to its value, every answered
// get returns its key's value at its point (nothing if none), and every put of unknown outcome
// takes effect once, at some point after its call, or never. A get of unknown outcome constrains
// nothing.
//
// Faults (lost, late, cut connections, refused dials) come from the network; nothing here makes
// any. Time is not modeled in the theorem: the timeouts, sleeps and waits only shape the runs of
// the tests.
package quepaxanet

import (
	"bufio"
	"encoding/binary"
	"io"
	"log"
	"math/rand"
	"net"
	"os"
	"strings"
	"sync"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
	"raxos/configuration"
	"raxos/proto/client"
	raxos "raxos/replica/src"
)

// The constants: K operations at most per client, NKeys keys of KeyLen bytes (values of ValLen
// bytes in QuePaxa's flags), the first client's QuePaxa name ClientName, QuePaxa's constant flags
// (BatchSize, BatchTimeUs, LeaderMode, TimeEpochMs), an operation's wait for its answer OpMs,
// Listen's and Dial's retry RetryMs, the orchestrator's wait for the deployment's start StartMs,
// and, per client, the bound on a client's random wait before its first operation, StaggerMs.
const (
	K           uint64 = 20
	NKeys       uint64 = 2
	KeyLen      uint64 = 8
	ValLen      uint64 = 8
	ClientName  uint64 = 21
	BatchSize   uint64 = 50
	BatchTimeUs uint64 = 0
	LeaderMode  uint64 = 2
	TimeEpochMs uint64 = 500
	OpMs        uint64 = 2000
	RetryMs     uint64 = 100
	StartMs     uint64 = 3000
	StaggerMs   uint64 = 1000
)

// attemptMs bounds one call between the orchestrator and a client machine of a deployment of nc
// clients: a client's stagger and an operation's wait, with time to spare.
func attemptMs(nc uint64) uint64 {
	return OpMs + nc*StaggerMs + 2000
}

// confAck is a node's answer to a configuration it accepted.
const confAck = 0x6b

// confLen is the length of a configuration on the wire (encode).
const confLen = 5

// Conf is a configuration of the deployment: the number of replicas (N: every server, so
// len(d.Servers)) and the values of replica/main.go's flags that vary (the others are the constants above:
// leader mode 2, batch size, batch time, benchmark mode 0, key length).
type Conf struct {
	N          uint64 // replicas: len(d.Servers)
	ServerMode uint64 // main.go's -serverMode: 0 or 1
	Pipeline   uint64 // main.go's -pipelineLength: 1..5
	Epoch      uint64 // main.go's -epochSize: 1..5
	TimeoutUs  uint64 // main.go's -leaderTimeout: 5000, 10000, ..., 40000
}

// choose picks a configuration of ns replicas at random (math/rand: in the theorem, any choice).
func choose(ns uint64) Conf {
	return Conf{N: ns, ServerMode: uint64(rand.Intn(2)), Pipeline: 1 + uint64(rand.Intn(5)),
		Epoch: 1 + uint64(rand.Intn(5)), TimeoutUs: 5000 + 5000*uint64(rand.Intn(8))}
}

// encode is c on the wire: five bytes, N, ServerMode, Pipeline, Epoch, TimeoutUs/5000.
func (c Conf) encode() []byte {
	return []byte{byte(c.N), byte(c.ServerMode), byte(c.Pipeline), byte(c.Epoch), byte(c.TimeoutUs / 5000)}
}

// decode is the configuration b (confLen bytes) encodes, if b is one choose(ns) can pick.
func decode(b []byte, ns uint64) (Conf, bool) {
	c := Conf{N: uint64(b[0]), ServerMode: uint64(b[1]), Pipeline: uint64(b[2]), Epoch: uint64(b[3]),
		TimeoutUs: 5000 * uint64(b[4])}
	ok := c.N == ns && c.ServerMode <= 1 && 1 <= c.Pipeline && c.Pipeline <= 5 &&
		1 <= c.Epoch && c.Epoch <= 5 && 5000 <= c.TimeoutUs && c.TimeoutUs <= 40000
	return c, ok
}

// String is c for the log: "replicas N, server mode S, pipeline P, epochs of E, leader timeout T us".
func (c Conf) String() string {
	return "replicas " + digits(c.N) + ", server mode " + digits(c.ServerMode) + ", pipeline " +
		digits(c.Pipeline) + ", epochs of " + digits(c.Epoch) + ", leader timeout " + digits(c.TimeoutUs) + " us"
}

// LogPath is QuePaxa's logFilePath, where its status operations write logs (no operation of the
// driver's reaches them).
const LogPath = "/tmp/quepaxa-net/"

// NotFound is a get's result for a key never put (QuePaxa's resident store answers "1"+key+"nil").
const NotFound = "nil"

// clientBatchRpc is QuePaxa's code for a ClientBatch on a proxy connection (the proxy's and the
// benchmark client's clientBatchRpc).
const clientBatchRpc = 1

// Configure sends the configuration conf to every client machine and every server of d, at their
// configuration addresses, each until it acknowledges it.
func Configure(d Deployment, conf Conf) {
	log.Println("quepaxanet: configuration: " + conf.String())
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

// sendConf sends the configuration b to the node at addr and waits for its acknowledgment; true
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

// replica is a client machine's connection to one replica's proxy: a TCP connection that starts
// with the client's handshake (its name, as QuePaxa's client sends it), then carries ClientBatch
// messages (a code byte and the batch's length-prefixed protobuf encoding, QuePaxa's
// clientwrapper.go). The proxy answers over a connection of its own, which it dials back to the
// client machine's listener when it accepts this one.
type replica struct {
	mu   sync.Mutex
	name uint64 // the client's QuePaxa name, for the handshake
	addr string
	c    net.Conn // nil: not connected
	w    *bufio.Writer
}

// Sys is a client machine's view of the deployment: client c as one QuePaxa client (name
// ClientName+c) connected to every replica's proxy, matching answers to its requests by batch id,
// and the sequence number of its next request (both under mu); nc is the deployment's number of
// clients (Op's stagger).
type Sys struct {
	conf     Conf
	c        uint64
	nc       uint64
	name     uint64 // ClientName + c
	checks   bool
	mu       sync.Mutex
	waiting  map[string]chan *client.ClientBatch // batch id -> the waiting operation's channel
	answered map[string]bool                     // checks only: "replica/batch id" answered
	replicas []*replica
	next     uint64
}

// newClient is client c's machine's QuePaxa client in d: it waits for the configuration on
// d.Clients[c].Conf, registers the protobuf model's codec, listens at d.Clients[c].Client for the
// replicas' connections back to the client (QuePaxa's client listens on its configured address;
// each proxy dials it when the client connects), and connects to every replica's proxy (retrying
// until each accepts, as QuePaxa's client connects to every replica before it sends). With checks
// (the stress test only), a replica that answers a request twice panics (it executed the request
// twice).
func newClient(d Deployment, c uint64, checks bool) *Sys {
	me := d.Clients[c]
	ch := make(chan Conf, 1)
	go awaitConf(me.Conf, uint64(len(d.Servers)), ch)
	conf := <-ch
	registerProto()
	s := &Sys{conf: conf, c: c, nc: uint64(len(d.Clients)), name: ClientName + c, checks: checks,
		waiting: make(map[string]chan *client.ClientBatch), answered: make(map[string]bool)}
	for _, sv := range d.Servers {
		s.replicas = append(s.replicas, &replica{name: s.name, addr: sv.Proxy})
	}
	// Listen may fail (the address may be in use for a while): retry, as the replicas must
	l, err := net.Listen("tcp", me.Client)
	for err != nil {
		time.Sleep(time.Duration(RetryMs) * time.Millisecond)
		l, err = net.Listen("tcp", me.Client)
	}
	go s.accept(l)
	for _, r := range s.replicas {
		for !r.tryConnect() {
			time.Sleep(time.Duration(RetryMs) * time.Millisecond)
		}
	}
	return s
}

// tryConnect connects to the replica's proxy if not connected; true if connected.
func (r *replica) tryConnect() bool {
	r.mu.Lock()
	ok := r.c != nil || r.connect()
	r.mu.Unlock()
	return ok
}

// connect dials the replica's proxy and sends the handshake (the client's name in the first two
// of four bytes, little-endian, as QuePaxa's client sends it); true if connected. r.mu is held.
func (r *replica) connect() bool {
	c, err := net.Dial("tcp", r.addr)
	if err != nil {
		return false
	}
	var hs [4]byte
	binary.LittleEndian.PutUint16(hs[:], uint16(r.name))
	if _, err := c.Write(hs[:]); err != nil {
		c.Close()
		return false
	}
	r.c = c
	r.w = bufio.NewWriter(c)
	return true
}

// drop closes the connection (the next send reconnects). r.mu is held and r.c is not nil.
func (r *replica) drop() {
	r.c.Close()
	r.c = nil
	r.w = nil
}

// send writes batch b to the replica's proxy (connecting first if not connected); on an error the
// connection is dropped and b is not sent to this replica.
func (r *replica) send(b *client.ClientBatch) {
	r.mu.Lock()
	if r.c != nil || r.connect() {
		if r.w.WriteByte(clientBatchRpc) != nil || b.Marshal(r.w) != nil || r.w.Flush() != nil {
			r.drop()
		}
	}
	r.mu.Unlock()
}

// reset drops the connection to the replica's proxy, whose connection back to the client has
// ended: the next send reconnects, and the proxy, accepting, dials back again.
func (r *replica) reset() {
	r.mu.Lock()
	if r.c != nil {
		r.drop()
	}
	r.mu.Unlock()
}

// accept takes the replicas' connections back to the client.
func (s *Sys) accept(l net.Listener) {
	for {
		c, err := l.Accept()
		if err == nil {
			go s.receive(c)
		}
	}
}

// receive reads one replica's connection back to the client: the proxy's handshake (its name),
// then ClientBatch messages, the answers to requests, each delivered to the operation waiting for
// its batch id. When the connection ends, the client's connection to that replica is reset.
func (s *Sys) receive(c net.Conn) {
	rd := bufio.NewReader(c)
	var hs [4]byte
	if _, err := io.ReadFull(rd, hs[:]); err != nil {
		c.Close()
		return
	}
	from := uint64(binary.LittleEndian.Uint16(hs[:]))
	for {
		code, err := rd.ReadByte()
		if err != nil || code != clientBatchRpc {
			break
		}
		b := &client.ClientBatch{}
		if b.Unmarshal(rd) != nil {
			break
		}
		s.deliver(from, b)
	}
	c.Close()
	if 1 <= from && from <= uint64(len(s.replicas)) {
		s.replicas[from-1].reset()
	}
}

// deliver gives replica from's answer b to the operation waiting for its batch id, if any (the
// first answer counts; a later one, from another replica, or one to an operation that gave up, is
// dropped).
func (s *Sys) deliver(from uint64, b *client.ClientBatch) {
	s.mu.Lock()
	if s.checks {
		k := digits(from) + "/" + b.Id
		if s.answered[k] {
			panic("quepaxanet: replica " + digits(from) + " answered request " + b.Id +
				" twice (it executed the request twice)")
		}
		s.answered[k] = true
	}
	ch, ok := s.waiting[b.Id]
	if ok {
		delete(s.waiting, b.Id)
		ch <- b
	}
	s.mu.Unlock()
}

// command is a request's command as QuePaxa's resident store reads it (replica/src/kvStore.go):
// the type ("0" a write, "1" a read), the key (KeyLen bytes: the inputs' keys have that length)
// and a write's value.
func command(in In) string {
	if in.Put {
		return "0" + in.K + in.V
	}
	return "1" + in.K
}

// Op is client c's operation, run on client machine c with its QuePaxa client (newClient's Sys),
// one request as QuePaxa's benchmark client sends one: before the client's first request it waits
// a random 0 to nc*StaggerMs (nc the deployment's clients; time is not modeled: the theorem allows
// any delay); a ClientBatch from the client (its name the sender)
// with one command and a fresh batch id ("<name>.<seq>": distinct across the clients, whose names
// are) sent to every replica's proxy; then the first answer with that id, for at most OpMs: no
// answer in time is an unknown outcome (Out{Unknown: true}). An answer's command is the store's
// result: "0"+key+"ok" for a put, "1"+key+value for a get ("1"+key+"nil": not found; Gen's values
// are never "nil").
//
// The sequence number is taken under s.mu, and a client sends at most K requests: remote may run
// Op more than K times on a client machine (remote.Do retries a read, and a retried call may
// overlap the one it retries), and the replicas' slots are bounded by the workload's requests
// (one ticket per replica, client and request: MaxSlots, deployment.go). An operation past the budget has an unknown outcome
// without sending anything.
func Op(s *Sys, in In) Out {
	s.mu.Lock()
	seq := s.next
	if seq < K {
		s.next = seq + 1
	}
	s.mu.Unlock()
	if seq >= K {
		return Out{Unknown: true}
	}
	if seq == 0 {
		time.Sleep(time.Duration(rand.Intn(int(s.nc*StaggerMs)+1)) * time.Millisecond)
	}
	id := digits(s.name) + "." + digits(seq)
	ch := make(chan *client.ClientBatch, 1)
	s.mu.Lock()
	s.waiting[id] = ch
	s.mu.Unlock()
	b := &client.ClientBatch{Sender: int64(s.name), Id: id,
		Messages: []*client.ClientBatch_SingleMessage{{Message: command(in)}}}
	for _, r := range s.replicas {
		r.send(b)
	}
	select {
	case rep := <-ch:
		return result(s.checks, in, rep)
	case <-time.After(time.Duration(OpMs) * time.Millisecond):
		s.mu.Lock()
		delete(s.waiting, id)
		s.mu.Unlock()
		return Out{Unknown: true}
	}
}

// result is the operation's output from the answer rep. With checks (the stress test only), the
// answer must be to a command of the request's type and key.
func result(checks bool, in In, rep *client.ClientBatch) Out {
	if len(rep.Messages) != 1 {
		panic("quepaxanet: an answer without one result")
	}
	r := rep.Messages[0].Message
	if uint64(len(r)) < 1+KeyLen {
		panic("quepaxanet: a result shorter than its key")
	}
	if checks && r[:1+KeyLen] != command(in)[:1+KeyLen] {
		panic("quepaxanet: an answer to another command")
	}
	if in.Put {
		return Out{}
	}
	v := r[1+KeyLen:]
	if v == NotFound {
		return Out{}
	}
	return Out{Found: true, V: v}
}

// mix is a fixed hash of client c's round r (multiply-xorshift, wrapping uint64 arithmetic): Gen's
// key for the round is mix(c, r) mod NKeys, so the rounds spread over the keys without a fixed
// per-client pattern of the keys' order and without state.
func mix(c uint64, r uint64) uint64 {
	x := c*0x9E3779B97F4A7C15 + r*0xBF58476D1CE4E5B9 + 1
	x ^= x >> 31
	x *= 0x94D049BB133111EB
	x ^= x >> 29
	return x
}

// Gen is client c's j-th input: a put (j even) and then a get (j odd) of the same key, round j/2's
// key "key0000<mix(c, j/2) mod NKeys>" (KeyLen, 8 bytes; the get reads the key its own put wrote,
// and every key is written and read by several clients); put values "v<c>-<j>" (c and j in
// decimal) are distinct, never empty and never "nil".
func Gen(c uint64, j uint64) In {
	k := "key0000" + digit(mix(c, j/2)%NKeys)
	if j%2 == 0 {
		return In{Put: true, K: k, V: "v" + digits(c) + "-" + digits(j)}
	}
	return In{Put: false, K: k, V: ""}
}

// Gens is remote's generator over Gen: client c's i-th call gives Gen(c, i). remote's generator
// may be called for any c >= 0, concurrently (its spec is lintest's genSpec), so the counters are
// taken under a lock, client c's at index c mod nc (nc >= 1, the deployment's clients).
func Gens(nc uint64) func(int) any {
	var mu sync.Mutex
	next := make([]uint64, nc)
	return func(c int) any {
		mu.Lock()
		i := uint64(c) % nc
		j := next[i]
		next[i] = j + 1
		mu.Unlock()
		return Gen(uint64(c), j)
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

// config is QuePaxa's configuration (configuration.yml's) of the deployment d: replica i+1 (name
// "i+1") at server i's proxy's host with its proxy's and its recorder's ports, and client c (name
// ClientName+c) at client c's QuePaxa address. Unlike configuration.NewInstanceConfig, no
// replica's or client's own IP is replaced by 0.0.0.0 (every node dials its peers' configured
// addresses, itself included; QuePaxa listens on 0.0.0.0 anyway).
func config(d Deployment) *configuration.InstanceConfig {
	cfg := &configuration.InstanceConfig{}
	for i, sv := range d.Servers {
		p := strings.Split(sv.Proxy, ":")
		q := strings.Split(sv.Recorder, ":")
		cfg.Peers = append(cfg.Peers, configuration.ReplicaInstance{Name: digits(uint64(i) + 1), IP: p[0],
			PROXYPORT: p[1], RECORDERPORT: q[1]})
	}
	for c, cl := range d.Clients {
		p := strings.Split(cl.Client, ":")
		cfg.Clients = append(cfg.Clients, configuration.ClientInstance{Name: digits(ClientName + uint64(c)),
			IP: p[0], CLIENTPORT: p[1]})
	}
	return cfg
}

// awaitConf listens on addr (retrying a failed Listen) and answers every configuration of ns
// replicas it reads with an acknowledgment (the orchestrator sends again until it has one); the
// first is sent on ch. A connection that fails, or whose bytes are not such a configuration, is
// closed without an answer.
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

// runReplica runs server i of d as QuePaxa replica i+1 in the configuration conf, with main.go's
// flags as the configuration's and the constants above (batch size, batch time, leader timeout,
// pipeline length, leader mode with its epoch size, server mode, benchmark mode 0 (the resident
// store), key length, no request propagation time, no simulated asynchrony, debugging off), and
// its proposers started as the benchmark client's bootstrap status request (ClientStatus
// operation 1) starts them: Server.StartProposers.
func runReplica(d Deployment, conf Conf, i uint64) {
	registerProto()
	s := raxos.New(config(d), int64(i+1), LogPath, int64(BatchSize),
		int64(conf.TimeoutUs), int64(conf.Pipeline), false, 0, int(LeaderMode), int(conf.ServerMode),
		int64(BatchTimeUs), int(conf.Epoch), 0, int(KeyLen), int(ValLen), 0, false, 0, int(TimeEpochMs))
	s.NetworkInit()
	s.StartProposers()
	s.Run()
}

// registerProto: the real google.golang.org/protobuf needs no codec (the lab's protobuf model took
// the kit's generated codec here, proto.SetCodec; notes/dsv-quepaxa.md, "What is missing").
func registerProto() {}

// attempt is attemptMs(nc) as a duration.
func attempt(nc uint64) time.Duration {
	return time.Duration(attemptMs(nc)) * time.Millisecond
}

// serveAddrs is the client machines' serve addresses, client c's at index c.
func serveAddrs(d Deployment) []string {
	var as []string
	for _, c := range d.Clients {
		as = append(as, c.Serve)
	}
	return as
}

// Orch is the orchestrator machine's program: it returns at once if d is not well formed
// (WellFormed); otherwise it chooses and sends the configuration (Configure), waits StartMs for
// the machines to connect (time is not modeled), then checks the clients' operations, 1 to K each
// (remote.Check panics unless porcupine accepts the history).
func Orch(d Deployment) {
	if !WellFormed(d) {
		return
	}
	nc := uint64(len(d.Clients))
	Configure(d, choose(uint64(len(d.Servers))))
	time.Sleep(time.Duration(StartMs) * time.Millisecond)
	remote.Check(Model(), serveAddrs(d), Codec(), Gens(nc), 1+rand.Intn(int(K)), attempt(nc))
}

// runClient is client c's machine of d: its QuePaxa client, made once, before serving
// (remote.ServeClient's newClient is a persistent triple with precondition True, and a second
// QuePaxa client of client c would listen at the same address again), then remote.ServeClient at
// d.Clients[c].Serve. With checks (the stress test only), see newClient.
func runClient(d Deployment, c uint64, checks bool) {
	s := newClient(d, c, checks)
	newClient := func(id int) any {
		return s
	}
	op := func(sys any, in any) any {
		return Op(sys.(*Sys), in.(In))
	}
	me := d.Clients[c]
	remote.ServeClient(int(c), me.Serve, newClient, op, Codec(), attempt(uint64(len(d.Clients))))
}

// Client is the program of the machine of d's client c (0 <= c < len(d.Clients)): it returns at
// once if d is not well formed (WellFormed) or c is not a client's index; otherwise it runs the
// client machine (runClient), which never returns.
func Client(d Deployment, c uint64) {
	if !WellFormed(d) || uint64(len(d.Clients)) <= c {
		return
	}
	runClient(d, c, false)
}

// proxyEnvSet says whether the environment names an HTTP proxy: HTTP_PROXY, http_proxy, HTTPS_PROXY
// or https_proxy nonempty (examples/etcd/dist/server's proxyEnvSet, copied: it is not exported, and
// is in a module this one does not require). grpc-go asks net/http's ProxyFromEnvironment for the
// proxy of an https URL, so it reads the last two; NO_PROXY only ever turns a proxy off.
func proxyEnvSet() bool {
	return os.Getenv("HTTP_PROXY") != "" || os.Getenv("http_proxy") != "" ||
		os.Getenv("HTTPS_PROXY") != "" || os.Getenv("https_proxy") != ""
}

// Server is the program of the machine of d's server i (0 <= i < len(d.Servers)): it returns at
// once if the environment names a proxy (proxyEnvSet), d is not well formed (WellFormed) or i is not
// a server's index; otherwise it waits for the configuration, then runs QuePaxa replica i+1
// (runReplica). It never returns then.
func Server(d Deployment, i uint64) {
	// No proxy: QuePaxa dials the other replicas' recorders with grpc.Dial and no WithNoProxy
	// (replica/src/server.go), and behind a proxy those connections would go to the proxy, starting
	// with a CONNECT. Nothing in the process sets these variables.
	if proxyEnvSet() {
		return
	}
	if !WellFormed(d) || uint64(len(d.Servers)) <= i {
		return
	}
	me := d.Servers[i]
	ch := make(chan Conf, 1)
	go awaitConf(me.Conf, uint64(len(d.Servers)), ch)
	conf := <-ch
	runReplica(d, conf, i)
	for {
		time.Sleep(10 * time.Second)
	}
}
