// Package hraftnet is hraft's driver (notes/dsv-hraft.md), an instance of examples/lib/remote:
// hashicorp/raft's servers over net/rpc (the transport of package rpctransport), each with a
// state machine that keeps a list of appended elements and an API service, clients each on a
// machine of its own, and an orchestrator that changes the cluster's membership and checks the
// clients' history with porcupine. A deployment d (Deployment, deployment.go: 1 to MaxServers
// servers and 1 to MaxClients clients, at the addresses d gives) has one machine per server and
// per client and the orchestrator's, each running one of three programs, which receive d and
// first check it (WellFormed), returning at once if it fails:
//
//   - the orchestrator (Orch): picks the first configuration's size n0 (1 to the number of
//     servers, as voters) at random and sends it to the servers (configure); starts the admin
//     goroutine, which forever asks a random server (or the leader a random server names) for a
//     random membership change of a random server (AddVoter, AddNonvoter, DemoteVoter,
//     RemoveServer), a leadership transfer or a snapshot; then remote.Check of the clients'
//     operations against the list of appends with pending appends (Model);
//   - client c's machine, 0 <= c < len(d.Clients) (Client): remote.ServeClient whose operation is
//     a write through the log (Apply), or a read in one of three ways: through the log, after a
//     Barrier, or with VerifyLeader after a barrier of the server's term (op), each tried at the
//     servers in turn until one takes it;
//   - server i's machine, 0 <= i < len(d.Servers), raft server ID i+1 (Server, server.go): raft
//     over this driver's net/rpc transport (package rpctransport), bootstrapped with servers 1..n0 as
//     voters if its ID is at most n0 (the others start empty, non-members until a leader adds
//     them), with the list as its state machine and its API (package service).
//
// A write (an append of a fresh element) whose outcome is unknown (appended but its future failed, or no answer) is answered
// Out{Unknown: true}: it may have taken effect, may take effect later, or never. A read that no
// server answers is unknown too, and constrains nothing. Faults (lost, late, cut connections)
// come from the network; nothing here makes any.
package hraftnet

import (
	"io"
	"net"
	"sync/atomic"
	"time"

	"github.com/anishathalye/porcupine"
	"github.com/goose-lang/primitive"
	"github.com/hashicorp/raft/examples/hraftnet/rpctransport"
	"github.com/hashicorp/raft/examples/hraftnet/service"
	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
)

// rnd is a number below n, at random (in the theorem, any).
func rnd(n uint64) uint64 {
	return primitive.RandomUint64() % n
}

// --- the configuration: the first configuration's size n0

// confAck is a server's answer to a configuration it accepted.
const confAck = 0x6b

// chooseN0 is the first configuration's number of voters, for n servers (n > 0): 1 to n, at random.
func chooseN0(n uint64) uint64 {
	return 1 + rnd(n)
}

// configure sends n0 to every server machine of d, each until it acknowledges it.
func configure(d Deployment, n0 uint64) {
	for _, s := range d.Servers {
		for !sendConf(s.Conf, n0) {
			time.Sleep(time.Duration(RetryMs) * time.Millisecond)
		}
	}
}

// sendConf sends n0 (one byte) to the machine at addr and waits for its acknowledgment; true if
// acknowledged.
func sendConf(addr string, n0 uint64) bool {
	c, err := net.Dial("tcp", addr)
	if err != nil {
		return false
	}
	ok := false
	if _, err := c.Write([]byte{byte(n0)}); err == nil {
		var a [1]byte
		if _, err := io.ReadFull(c, a[:]); err == nil && a[0] == confAck {
			ok = true
		}
	}
	c.Close()
	return ok
}

// awaitConf listens on addr (retrying a failed Listen) and answers every configuration it reads
// (a size from 1 to n, the number of servers) with an acknowledgment (the orchestrator sends again until it has one);
// the first is sent on ch. A connection that fails, or whose byte is not a size, is closed
// without an answer.
func awaitConf(addr string, n uint64, ch chan uint64) {
	l := listen(addr)
	first := true
	for {
		c, err := l.Accept()
		if err != nil {
			continue
		}
		var b [1]byte
		if _, err := io.ReadFull(c, b[:]); err == nil {
			n0 := uint64(b[0])
			if 1 <= n0 && n0 <= n {
				if first {
					ch <- n0
					first = false
				}
				c.Write([]byte{confAck})
			}
		}
		c.Close()
	}
}

// --- the model: a list of appends, with pending appends

// In is an operation's input: an append of the element V (Put; an 8-byte id, newGen's), or a read
// of the whole list in one of the ways (Way: WayLog, WayBarrier, WayVerify).
type In struct {
	Put bool
	Way uint64
	V   string
}

// WayLog is a read through the log (a get command).
const WayLog uint64 = 0

// ElemLen is an element's length: an append's element is 8 bytes (opID's layout).
const ElemLen = 8

// Out is an operation's output: unknown, or an append's success, or a read's answer (Found, and
// the list V: its elements concatenated, in the order they were applied).
type Out struct {
	Unknown bool
	Found   bool
	V       string
}

// pend is an append whose outcome is unknown: its element, and the length of the list of the
// appends known to precede it when it became pending (it took effect after those, if at all).
type pend struct {
	V  string
	At int
}

// State is the model's state: the list (the elements of the appends that took effect, in order),
// and the appends pending.
type State struct {
	Log  []string
	Pend []pend
}

// pushLog is l with v appended (a fresh slice).
func pushLog(l []string, v string) []string {
	q := make([]string, len(l)+1)
	copy(q, l)
	q[len(l)] = v
	return q
}

// pushPend is p with x appended (a fresh slice).
func pushPend(p []pend, x pend) []pend {
	q := make([]pend, len(p)+1)
	copy(q, p)
	q[len(p)] = x
	return q
}

// findPend is the index of an append of v pending in p that may take effect after the list's
// first k elements (its At is at most k), and whether there is one.
func findPend(p []pend, v string, k int) (int, bool) {
	for i := 0; i < len(p); i++ {
		if p[i].V == v && p[i].At <= k {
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

// split8 is v cut into its 8-byte elements, if its length is a multiple of 8.
func split8(v string) ([]string, bool) {
	if len(v)%ElemLen != 0 {
		return nil, false
	}
	var r []string
	for k := 0; k < len(v); k += ElemLen {
		r = append(r, v[k:k+ElemLen])
	}
	return r, true
}

// match says whether the list r a read answered is s.Log with some of the pending appends
// inserted, each at most once and each after the first At elements of s.Log; and the state after
// the read: the list r, the appends still pending (each now after all of r). It matches r's
// elements in order, each with the next element of s.Log if equal, else with a pending append of
// that element that may come there (greedy: taking the next element of s.Log first is never
// worse, and a pending append that may come at one place may come at any later one).
func match(s State, r []string) (bool, State) {
	k := 0
	p := s.Pend
	for j := 0; j < len(r); j++ {
		if k < len(s.Log) && r[j] == s.Log[k] {
			k++
		} else {
			i, ok := findPend(p, r[j], k)
			if !ok {
				return false, s
			}
			p = erasePend(p, i)
		}
	}
	if k != len(s.Log) {
		return false, s
	}
	q := make([]pend, len(p))
	for i := 0; i < len(p); i++ {
		q[i] = pend{V: p[i].V, At: len(r)}
	}
	return true, State{Log: r, Pend: q}
}

// step is the model's step from s on input in with output o: an unknown append becomes pending
// (after the list as it is), an unknown read changes nothing; an append adds its element at the
// list's end; a read answers the list, with any of the pending appends that took effect by then
// in it, each once, in some order consistent with when it was made (match).
func step(s State, in In, o Out) (bool, State) {
	if o.Unknown {
		if in.Put {
			return true, State{Log: s.Log, Pend: pushPend(s.Pend, pend{V: in.V, At: len(s.Log)})}
		}
		return true, s
	}
	if in.Put {
		if o.Found || o.V != "" {
			return false, s
		}
		return true, State{Log: pushLog(s.Log, in.V), Pend: s.Pend}
	}
	r, ok := split8(o.V)
	if !o.Found || !ok {
		return false, s
	}
	return match(s, r)
}

// equal says whether a and b are the same state: the same list and the same pending appends (each
// element and At), in the same order.
func equal(a, b State) bool {
	if len(a.Log) != len(b.Log) || len(a.Pend) != len(b.Pend) {
		return false
	}
	for i := 0; i < len(a.Log); i++ {
		if a.Log[i] != b.Log[i] {
			return false
		}
	}
	for i := 0; i < len(a.Pend); i++ {
		if a.Pend[i].V != b.Pend[i].V || a.Pend[i].At != b.Pend[i].At {
			return false
		}
	}
	return true
}

// Model is the list of appends with pending appends, as a porcupine model: every append takes
// effect at most once, at the list's end, between its call and its return (one of unknown outcome:
// at any time after its call, or never), and a read returns the whole list. Its Equal is exact: a
// state determines the executions it stands for (the list, and the appends still pending with
// where they may go; a pending append's input is its element's), so two equal states are the same
// model state, and porcupine merges them.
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

// encLStr appends s to b, its length (8 bytes, little-endian) first.
func encLStr(b []byte, s string) []byte {
	n := uint64(len(s))
	for i := uint64(0); i < 8; i++ {
		b = append(b, byte(n>>(8*i)))
	}
	return append(b, []byte(s)...)
}

// decLStr is the string encLStr put at b's start and the rest of b, if b starts with one.
func decLStr(b []byte) (string, []byte, bool) {
	if len(b) < 8 {
		return "", nil, false
	}
	n := uint64(0)
	for i := uint64(0); i < 8; i++ {
		n = n | uint64(b[i])<<(8*i)
	}
	if uint64(len(b))-8 < n {
		return "", nil, false
	}
	return string(b[8 : 8+n]), b[8+n:], true
}

// flag is 1 for true, 0 for false.
func flag(x bool) byte {
	if x {
		return 1
	}
	return 0
}

// Codec is the model's inputs and outputs on the wire between the orchestrator and the client
// machines: an input is the put flag, the way, then V (its length in a byte); an output the unknown
// and found flags, then V (its length in 8 bytes: a read's list may be long). An append's input is
// decoded only with an 8-byte element and way 0 (newGen makes no other).
func Codec() remote.Codec {
	return remote.Codec{
		EncIn: func(in any) []byte {
			x := in.(In)
			return encStr([]byte{flag(x.Put), byte(x.Way)}, x.V)
		},
		DecIn: func(b []byte) (any, bool) {
			if len(b) < 2 || b[0] > 1 || b[1] > 2 {
				return nil, false
			}
			v, r, ok := decStr(b[2:])
			if !ok || len(r) != 0 {
				return nil, false
			}
			if b[0] == 1 && (len(v) != ElemLen || b[1] != 0) {
				return nil, false
			}
			return In{Put: b[0] == 1, Way: uint64(b[1]), V: v}, true
		},
		EncOut: func(out any) []byte {
			o := out.(Out)
			return encLStr([]byte{flag(o.Unknown), flag(o.Found)}, o.V)
		},
		DecOut: func(b []byte) (any, bool) {
			if len(b) < 2 || b[0] > 1 || b[1] > 1 {
				return nil, false
			}
			v, r, ok := decLStr(b[2:])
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

// newGen is a generator of nc clients' inputs (nc > 0): client c's next input, at random, is an
// append (one in two) of a fresh element, opID(c, k) for client c's k-th append (k counted from 1,
// by an atomic counter of the client's: the elements of distinct appends differ, so an element
// that occurs twice in a list was applied twice), or a read in a random way. (A client index past
// nc, which remote.Check never passes, shares the counter of c mod nc.)
func newGen(nc uint64) func(int) any {
	ctr := make([]*atomic.Uint64, nc)
	for i := uint64(0); i < nc; i++ {
		ctr[i] = new(atomic.Uint64)
	}
	return func(c int) any {
		n := primitive.RandomUint64()
		if n%2 == 0 {
			k := ctr[uint64(c)%nc].Add(1)
			return In{Put: true, Way: 0, V: string(opID(uint64(c), k))}
		}
		return In{Put: false, Way: (n / 2) % 3, V: ""}
	}
}

// attempt is AttemptMs as a duration.
func attempt() time.Duration {
	return time.Duration(AttemptMs) * time.Millisecond
}

// --- the orchestrator

// Orch is the orchestrator machine's program: it returns at once if d is not well formed
// (WellFormed); otherwise it picks n0 and sends it, starts the admin, then checks the clients'
// operations, a random 1 to MaxOps each (remote.Check panics if porcupine rejects the history).
func Orch(d Deployment) {
	if !WellFormed(d) {
		return
	}
	configure(d, chooseN0(uint64(len(d.Servers))))
	Register()
	go admin(d)
	remoteCheck(d, chooseOps())
}

// chooseOps is the number of operations each client makes: 1 to MaxOps, at random (as n0 and
// raft's options are: the theorem covers every number drawn).
func chooseOps() uint64 {
	return 1 + rnd(MaxOps)
}

// remoteCheck checks d's clients' operations, ops each: remote.Check panics if porcupine rejects
// the history (it runs to completion, with no timeout).
func remoteCheck(d Deployment, ops uint64) {
	remote.Check(Model(), d.Clients, Codec(), newGen(uint64(len(d.Clients))), int(ops), attempt())
}

// The admin's requests (API methods), by kind.
func adminMethods() []string {
	return []string{"API.AddVoter", "API.AddNonvoter", "API.DemoteVoter", "API.RemoveServer",
		"API.LeadershipTransfer", "API.Snapshot"}
}

// admin forever asks a server, AdminMs apart at most, for one of: AddVoter, AddNonvoter,
// DemoteVoter or RemoveServer of a random server s (any of them: a non-member, a non-voter, a
// voter, the server asked itself; raft makes one change at a time, and a server that does not lead
// refuses); a leadership transfer (to the server raft picks, or to s); a snapshot. The server
// asked is a random one, or (one time in two) the leader a random one names (adminTarget). A
// removed server keeps running and may be added again. Every request waits for its answer
// (APITimeoutMs at most); its outcome does not matter.
func admin(d Deployment) {
	conns := serverConns(d)
	n := uint64(len(conns))
	ms := adminMethods()
	for {
		time.Sleep(time.Duration(rnd(AdminMs)) * time.Millisecond)
		j := adminTarget(conns)
		k := rnd(uint64(len(ms)))
		s := 1 + rnd(n)
		args := &service.AdminArgs{ID: string(serverID(s)), Addr: string(serverAddr(s))}
		if k == 4 && rnd(2) == 0 {
			args = &service.AdminArgs{ID: "", Addr: ""}
		}
		conns[j-1].Call(ms[k], args, new(service.AdminReply), apiTimeout())
	}
}

// adminTarget is the server the admin asks: a random server j, or, one time in two, the leader j
// names (its Status), if it names one of the servers (conns: one per server, index id-1).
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

// --- the clients

// serverConns is a connection to every server's API in d (index id-1).
func serverConns(d Deployment) []*rpctransport.Conn {
	var cs []*rpctransport.Conn
	for _, s := range d.Servers {
		cs = append(cs, rpctransport.NewConn(s.RPC))
	}
	return cs
}

// apiTimeout is how long a call to a server's API waits for its answer.
func apiTimeout() time.Duration {
	return time.Duration(APITimeoutMs) * time.Millisecond
}

// Sys is a client machine's view of the deployment: its connections to the servers, the server
// it tries first, and its operations' count (an operation's id is the client's and the count's).
type Sys struct {
	c     uint64
	conns []*rpctransport.Conn
	j     uint64
	seq   uint64
}

// opID is the 8-byte id of client c's operation seq: c in the top byte, seq below.
func opID(c uint64, seq uint64) []byte {
	x := c<<56 | seq%(1<<56)
	b := make([]byte, 8)
	for i := uint64(0); i < 8; i++ {
		b[i] = byte(x >> (56 - 8*i))
	}
	return b
}

// command is the log command of client c's operation seq on input x (package service's format):
// a put with its value, or a get.
func command(c uint64, seq uint64, x In) []byte {
	if x.Put {
		return append(append([]byte{service.CmdPut}, opID(c, seq)...), []byte(x.V)...)
	}
	return append([]byte{service.CmdGet}, opID(c, seq)...)
}

// try is one attempt of operation x at server j: its output, and whether it is final (else the
// attempt had no effect, and the operation is tried at the next server). A write or a log read
// is an Apply: final when done (the FSM's answer) or unknown; a read outside the log is final
// when answered; a call that was sent but got no answer is final and unknown.
func (s *Sys) try(j uint64, cmd []byte, x In) (Out, bool) {
	if x.Put || x.Way == WayLog {
		reply := new(service.ApplyReply)
		res := s.conns[j-1].Call("API.Apply", &service.ApplyArgs{Data: cmd}, reply, apiTimeout())
		if res == rpctransport.CallNotSent {
			return Out{}, false
		}
		if res == rpctransport.CallFailed {
			return Out{Unknown: true}, true
		}
		if reply.Status == service.StatusNoEffect {
			return Out{}, false
		}
		if reply.Status != service.StatusDone {
			return Out{Unknown: true}, true
		}
		if x.Put {
			return Out{}, true
		}
		return Out{Found: reply.Found, V: reply.V}, true
	}
	reply := new(service.ReadReply)
	res := s.conns[j-1].Call("API.Read", &service.ReadArgs{Way: x.Way}, reply, apiTimeout())
	if res == rpctransport.CallNotSent {
		return Out{}, false
	}
	if res == rpctransport.CallFailed {
		return Out{Unknown: true}, true
	}
	if !reply.Ok {
		return Out{}, false
	}
	return Out{Found: reply.Found, V: reply.V}, true
}

// op is the client's operation x: tried at the servers in turn, starting at the one that took the
// last operation, at most Tries times, RetryMs apart; unknown if no server took it.
func (s *Sys) op(x In) Out {
	s.seq++
	cmd := command(s.c, s.seq, x)
	for t := uint64(0); t < Tries; t++ {
		o, final := s.try(s.j, cmd, x)
		if final {
			return o
		}
		s.j = 1 + s.j%uint64(len(s.conns))
		time.Sleep(time.Duration(RetryMs) * time.Millisecond)
	}
	return Out{Unknown: true}
}

// Client is the program of the machine of d's client c (0 <= c < len(d.Clients)): it returns at
// once if d is not well formed (WellFormed) or c is not a client's index; otherwise it runs client.
func Client(d Deployment, c uint64) {
	if !WellFormed(d) || uint64(len(d.Clients)) <= c {
		return
	}
	client(d, c)
}

// client is client c's program in the well-formed deployment d: remote.ServeClient at its address,
// whose client is a fresh Sys (its first server at random) and whose operation is op. It never
// returns.
func client(d Deployment, c uint64) {
	Register()
	newClient := func(id int) any {
		return &Sys{c: c, conns: serverConns(d), j: 1 + rnd(uint64(len(d.Servers)))}
	}
	opc := func(sys any, in any) any {
		return sys.(*Sys).op(in.(In))
	}
	remote.ServeClient(int(c), d.Clients[c], newClient, opc, Codec(), attempt())
}
