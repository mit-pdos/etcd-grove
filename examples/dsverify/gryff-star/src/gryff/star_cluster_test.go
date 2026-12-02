package gryff

// An in-memory cluster of Gryff replicas running the EPaxos read-modify-write handler (the
// deployment's: not thrifty, executing, replying after execution, no broadcast optimization), for
// deterministic recovery scenarios at N = 4 and N = 5. The replicas are built without NewReplica
// (no network, no run loop goroutine, no executor goroutine); each replica's writer to peer q
// writes into a byte stream, and the test delivers what it chooses, in the order it chooses, as
// the replica's own code does: the receiver decodes the stream by its RPC table (genericsmr's
// replicaListener), puts the message on the handler's channel, and runs one iteration of the
// handler's run loop (EPaxosRMWHandler.Loop), whose type assertion and handler then run. Each link
// is FIFO (TCP); a held link is a slow or partitioned one. A panic in a replica's run loop kills
// that replica (as it kills the server process); the test records it.
//
// The package's message buffers (pa, ea, ec, ecs) and the executor's stack
// are package variables: one per process in a deployment, shared here, so the cluster swaps each
// replica's copy in around every step it runs on that replica.
//
// From issues/gryff-epaxos-trypreaccept-crash/cluster_test.go (where it runs against the fork and
// upstream by go test -overlay), the harness of the gryff-star tests
// (notes/epaxos-optimized-quorum-plan.md §7.4, §13).

import (
	"bufio"
	"bytes"
	"fmt"
	"os"
	"reflect"
	"runtime/debug"
	"sort"
	"strings"
	"sync"
	"testing"

	"gryff/src/epaxosproto"
	"gryff/src/fastrpc"
	"gryff/src/genericsmr"
	"gryff/src/genericsmrproto"
	"gryff/src/gryffcommon"
	"gryff/src/gryffproto"
	"gryff/src/state"
)

// testThrifty: the replicas' thrifty flag (GRYFF_THRIFTY=1: the NSDI'20 experiments' setting,
// `server_thrifty: true`, with EPaxos's optimized fast quorum F + (F+1)/2; default off, gryffnet.go's).
var testThrifty = os.Getenv("GRYFF_THRIFTY") != ""

// testRowSize: the length of each row of InstanceSpace (NewEPaxosRMWHandler allocates 2^21).
const testRowSize = 64

type tmsg struct {
	from, to int32
	code     uint8
	msg      fastrpc.Serializable
}

func (m *tmsg) kind() string {
	s := fmt.Sprintf("%T", m.msg)
	return s[strings.LastIndex(s, ".")+1:]
}

func field(x interface{}, name string) (int32, bool) {
	v := reflect.ValueOf(x).Elem().FieldByName(name)
	if !v.IsValid() || v.Kind() != reflect.Int32 {
		return 0, false
	}
	return int32(v.Int()), true
}

// inst returns the instance the message is about (PreAcceptOK: the receiver's own row).
func (m *tmsg) inst() (int32, int32) {
	i, ok := field(m.msg, "Instance")
	if !ok {
		return -1, -1
	}
	if q, ok := field(m.msg, "Replica"); ok {
		return q, i
	}
	return m.to, i
}

func (m *tmsg) String() string {
	q, i := m.inst()
	return fmt.Sprintf("%s %d->%d (%d.%d)", m.kind(), m.from, m.to, q, i)
}

type regEntry struct {
	obj fastrpc.Serializable
	ch  chan fastrpc.Serializable
}

// globals: one replica's copy of the package variables a handler or the executor uses.
type globals struct {
	pa    gryffproto.PreAccept
	ea    gryffproto.EAccept
	ec    gryffproto.ECommit
	ecs   epaxosproto.CommitShort
	stack []*Instance
}

type event struct {
	k    state.Key
	v    state.Value
	t    gryffproto.Tag
	q, i int32 // the instance (not compared)
}

type tcluster struct {
	t       testing.TB
	n       int
	e       []*EPaxosRMWHandler
	table   []map[uint8]regEntry
	g       []*globals
	stream  [][]*bytes.Buffer // stream[i][q]: bytes replica i sent to q, not yet decoded
	queue   [][][]*tmsg       // queue[i][q]: decoded messages from i to q, oldest first
	held    [][]bool          // held[i][q]: the link is slow (nothing is delivered on it)
	dead    []bool
	panics  []string
	replies []*bytes.Buffer // one client reply stream per proposal
	props   []state.Command
	execs   [][]event // execs[i]: the overwrites replica i's executor applied, in order
	// minBase[v]: for the RMW proposed with new value v, the carstamp its committed base must reach
	// (plan §9.1's (B), in review h132's form: for every majority M, the base is at least the
	// smallest of M's stores at the invocation; noteInvocation)
	minBase map[state.Value]gryffproto.Tag
	log     []string
	verbose bool
	trace   bool // log every change of an instance's copy
}

func (c *tcluster) snapshot(i int32) map[[2]int32]string {
	m := make(map[[2]int32]string)
	for q := 0; q < c.n; q++ {
		for k := 0; k < testRowSize; k++ {
			if in := c.e[i].InstanceSpace[q][k]; in != nil {
				m[[2]int32{int32(q), int32(k)}] = instString(in)
			}
		}
	}
	return m
}

// newTestReplica builds replica id of n as NewReplica(..., thrifty=testThrifty, exec=true, dreply=true,
// ..., proxy=true, noConflicts=false, ..., EPAXOS, ..., broadcastOptimizationEnabled=false) does
// (gryffnet.go's configuration), less the network, the run loop and the executor goroutine, with
// rows of testRowSize instances. The RPC registrations are NewEPaxosRMWHandler's, in its order.
func newTestReplica(id, n int, out []*bytes.Buffer) (*EPaxosRMWHandler, map[uint8]regEntry) {
	addrs := make([]string, n)
	for i := range addrs {
		addrs[i] = fmt.Sprintf("r%d", i)
	}
	gr := genericsmr.NewReplicaDurable(id, addrs, testThrifty, true, true, false, "", false)
	for q := 0; q < n; q++ {
		if q != id {
			gr.PeerWriters[q] = bufio.NewWriter(out[q])
			gr.Alive[q] = true
		}
	}
	r := &Replica{Replica: gr, proxy: true, mtx: new(sync.Mutex), forceWriteChan: make(chan bool, 1)}
	r.parti = gryffcommon.NewGryffParticipant(r.Id, r, false)
	const cb = 1000
	e := &EPaxosRMWHandler{
		R:                     r,
		prepareChan:           make(chan fastrpc.Serializable, cb),
		preAcceptChan:         make(chan fastrpc.Serializable, cb),
		acceptChan:            make(chan fastrpc.Serializable, cb),
		commitChan:            make(chan fastrpc.Serializable, cb),
		commitShortChan:       make(chan fastrpc.Serializable, cb),
		prepareReplyChan:      make(chan fastrpc.Serializable, cb),
		preAcceptReplyChan:    make(chan fastrpc.Serializable, cb),
		acceptReplyChan:       make(chan fastrpc.Serializable, cb),
		validateChan:          make(chan fastrpc.Serializable, cb),
		validateOKChan:        make(chan fastrpc.Serializable, cb),
		waitingChan:           make(chan fastrpc.Serializable, cb),
		executedChan:          make(chan fastrpc.Serializable, cb),
		InstanceSpace:         make([][]*Instance, n),
		crtInstance:           make([]int32, n),
		CommittedUpTo:         [DS]int32{-1, -1, -1, -1, -1},
		ExecedUpTo:            make([]int32, n),
		conflicts1:            make([]map[state.Key]map[state.Operation]int32, n),
		maxSeqPerKey1:         make(map[state.Key]map[state.Operation]int32),
		conflicts:             make([]map[state.Key]int32, n),
		maxSeqPerKey:          make(map[state.Key]int32),
		latestCPInstance:      -1,
		instancesToRecover:    make(chan *instanceId, cb),
		PrevValTag:            make(map[state.Key]gryffproto.ValTag),
		executeOverwriteChan:  make(chan *ExecuteOverwrite, cb),
	}
	for i := 0; i < n; i++ {
		e.InstanceSpace[i] = make([]*Instance, testRowSize)
		e.crtInstance[i] = 0
		e.ExecedUpTo[i] = -1
		e.conflicts1[i] = make(map[state.Key]map[state.Operation]int32)
		e.conflicts[i] = make(map[state.Key]int32)
	}
	// (bf_PT, which NewEPaxosRMWHandler also sets, sizes Bloom filters no handler builds)
	e.exec = &Exec{e}
	e.configureQuorums() // as NewEPaxosRMWHandler
	cpMarker = make([]state.Command, 0)
	table := make(map[uint8]regEntry)
	reg := func(obj fastrpc.Serializable, ch chan fastrpc.Serializable) uint8 {
		code := e.R.RegisterRPC(obj, ch)
		table[code] = regEntry{obj, ch}
		return code
	}
	// NewEPaxosRMWHandler's registrations, verbatim but for reg
	e.prepareRPC = reg(new(epaxosproto.Prepare), e.prepareChan)
	e.prepareReplyRPC = reg(new(gryffproto.PrepareReply), e.prepareReplyChan)
	e.preAcceptRPC = reg(new(gryffproto.PreAccept), e.preAcceptChan)
	e.preAcceptReplyRPC = reg(new(gryffproto.PreAcceptReply), e.preAcceptReplyChan)
	e.acceptRPC = reg(new(gryffproto.EAccept), e.acceptChan)
	e.acceptReplyRPC = reg(new(epaxosproto.AcceptReply), e.acceptReplyChan)
	e.commitRPC = reg(new(gryffproto.ECommit), e.commitChan)
	e.commitShortRPC = reg(new(epaxosproto.CommitShort), e.commitShortChan)
	e.validateRPC = reg(new(gryffproto.Validate), e.validateChan)
	e.validateOKRPC = reg(new(gryffproto.ValidateOK), e.validateOKChan)
	e.waitingRPC = reg(new(gryffproto.Waiting), e.waitingChan)
	e.executedRPC = reg(new(gryffproto.Executed), e.executedChan)
	r.rmwHandler = e
	return e, table
}

func newCluster(t testing.TB, n int) *tcluster {
	c := &tcluster{t: t, n: n}
	c.stream = make([][]*bytes.Buffer, n)
	c.queue = make([][][]*tmsg, n)
	c.held = make([][]bool, n)
	for i := 0; i < n; i++ {
		c.stream[i] = make([]*bytes.Buffer, n)
		c.queue[i] = make([][]*tmsg, n)
		c.held[i] = make([]bool, n)
		for q := 0; q < n; q++ {
			c.stream[i][q] = new(bytes.Buffer)
		}
	}
	for i := 0; i < n; i++ {
		e, tab := newTestReplica(i, n, c.stream[i])
		c.e = append(c.e, e)
		c.table = append(c.table, tab)
		c.g = append(c.g, &globals{stack: make([]*Instance, 0, 100)})
	}
	c.dead = make([]bool, n)
	c.execs = make([][]event, n)
	c.minBase = make(map[state.Value]gryffproto.Tag)
	return c
}

// noteInvocation records, for an RMW about to be proposed with new value v on key k, the
// carstamp its base must reach: the (floor(n/2)+1)-th largest of the replicas' stores of k (dead
// ones included), the largest x with every majority holding a store at least x.
func (c *tcluster) noteInvocation(k state.Key, v state.Value) {
	var tags []gryffproto.Tag
	for i := 0; i < c.n; i++ {
		tags = append(tags, *c.e[i].R.GetStoreMetadata(k).Tag)
	}
	sort.Slice(tags, func(a, b int) bool { return tags[a].GreaterThan(tags[b]) })
	c.minBase[v] = tags[c.n/2]
}

// baseError: an RMW committed with a base older than a write that completed (at a majority)
// before it was invoked (plan §9.1's (B)), or "".
func (c *tcluster) baseError() string {
	for q := int32(0); q < int32(c.n); q++ {
		for k := int32(0); k < testRowSize; k++ {
			for i := 0; i < c.n; i++ {
				in := c.e[i].InstanceSpace[q][k]
				if !committed(in) || len(in.Cmds) == 0 {
					continue
				}
				if req, ok := c.minBase[in.Cmds[0].V]; ok && req.GreaterThan(in.Base.T) {
					return fmt.Sprintf("base: instance %d.%d committed at replica %d as %s, below %v, a store of every majority when it was invoked",
						q, k, i, instString(in), req)
				}
			}
		}
	}
	return ""
}

func (c *tcluster) logf(format string, args ...interface{}) {
	s := fmt.Sprintf(format, args...)
	c.log = append(c.log, s)
	if c.verbose {
		c.t.Log(s)
	}
}

func (c *tcluster) enter(i int32) {
	g := c.g[i]
	pa, ea, ec, ecs, stack = g.pa, g.ea, g.ec, g.ecs, g.stack
}

func (c *tcluster) leave(i int32) {
	g := c.g[i]
	g.pa, g.ea, g.ec, g.ecs, g.stack = pa, ea, ec, ecs, stack
}

// onReplica runs f as a step of replica i (its package variables in place); a panic kills it.
func (c *tcluster) onReplica(i int32, what string, f func()) {
	if c.dead[i] {
		return
	}
	var before map[[2]int32]string
	if c.trace {
		before = c.snapshot(i)
	}
	c.enter(i)
	defer func() {
		c.leave(i)
		if c.trace {
			after := c.snapshot(i)
			for k, v := range after {
				if before[k] != v {
					c.logf("    replica %d: %d.%d %s", i, k[0], k[1], v)
				}
			}
		}
		if p := recover(); p != nil {
			c.dead[i] = true
			msg := fmt.Sprintf("replica %d panicked in %s: %v (at %s)", i, what, p, panicSite())
			c.panics = append(c.panics, msg)
			c.logf("%s", msg)
		}
		c.collect()
	}()
	f()
}

// collect decodes, for every link, the complete messages its stream holds, as the receiver's
// replicaListener does (by the receiver's RPC table; an unknown code is skipped, as there).
func (c *tcluster) collect() {
	for i := 0; i < c.n; i++ {
		for q := 0; q < c.n; q++ {
			buf := c.stream[i][q]
			if c.dead[q] {
				buf.Reset()
				c.queue[i][q] = nil
				continue
			}
			for buf.Len() > 0 {
				rd := bytes.NewReader(buf.Bytes())
				code, _ := rd.ReadByte()
				ent, ok := c.table[q][code]
				if !ok {
					c.logf("link %d->%d: unknown message code %d (skipped, as replicaListener does)", i, q, code)
					buf.Next(1)
					continue
				}
				m := ent.obj.New()
				var err error
				var perr interface{}
				func() {
					defer func() { perr = recover() }()
					err = m.Unmarshal(rd)
				}()
				if perr != nil {
					// the receiver's listener goroutine panics: the process dies
					c.dead[q] = true
					msg := fmt.Sprintf("replica %d panicked decoding a message from %d (code %d): %v", q, i, code, perr)
					c.panics = append(c.panics, msg)
					c.logf("%s", msg)
					buf.Reset()
					break
				}
				if err != nil {
					break // incomplete: the receiver waits for more bytes
				}
				buf.Next(buf.Len() - rd.Len())
				c.queue[i][q] = append(c.queue[i][q], &tmsg{int32(i), int32(q), code, m})
			}
		}
	}
}

// deliver hands the head of link from->to to its receiver: onto the handler's channel the RPC
// table names, then one iteration of the run loop.
func (c *tcluster) deliverHead(from, to int) {
	m := c.queue[from][to][0]
	c.queue[from][to] = c.queue[from][to][1:]
	if c.dead[to] {
		return
	}
	c.logf("deliver %v", m)
	c.table[to][m.code].ch <- m.msg
	c.onReplica(int32(to), "Loop("+m.String()+")", func() { c.e[to].Loop(nil) })
}

type filter func(*tmsg) bool

func kind(k string) filter { return func(m *tmsg) bool { return m.kind() == k } }
func from(i int32) filter  { return func(m *tmsg) bool { return m.from == i } }
func to(i int32) filter    { return func(m *tmsg) bool { return m.to == i } }
func fromAny(is ...int32) filter {
	return func(m *tmsg) bool {
		for _, i := range is {
			if m.from == i {
				return true
			}
		}
		return false
	}
}
func toAny(is ...int32) filter {
	return func(m *tmsg) bool {
		for _, i := range is {
			if m.to == i {
				return true
			}
		}
		return false
	}
}
func among(is ...int32) filter { return all(fromAny(is...), toAny(is...)) }
func not(f filter) filter      { return func(m *tmsg) bool { return !f(m) } }
func instOf(q, i int32) filter {
	return func(m *tmsg) bool { a, b := m.inst(); return a == q && b == i }
}
func all(fs ...filter) filter {
	return func(m *tmsg) bool {
		for _, f := range fs {
			if !f(m) {
				return false
			}
		}
		return true
	}
}

// step delivers one link head matching the filters (links in order), and reports whether it did.
func (c *tcluster) step(fs ...filter) bool {
	c.collect()
	f := all(fs...)
	for i := 0; i < c.n; i++ {
		for q := 0; q < c.n; q++ {
			if len(c.queue[i][q]) > 0 && !c.held[i][q] && f(c.queue[i][q][0]) {
				c.deliverHead(i, q)
				return true
			}
		}
	}
	return false
}

// settle delivers link heads matching the filters (and those they cause) until none is left.
func (c *tcluster) settle(fs ...filter) int {
	k := 0
	for c.step(fs...) {
		k++
		if k > 100000 {
			c.t.Fatalf("settle: no end")
		}
	}
	return k
}

// drop loses the queued messages matching the filters (the link's connection broke).
func (c *tcluster) drop(fs ...filter) int {
	c.collect()
	f := all(fs...)
	k := 0
	for i := 0; i < c.n; i++ {
		for q := 0; q < c.n; q++ {
			var rest []*tmsg
			for _, m := range c.queue[i][q] {
				if f(m) {
					k++
				} else {
					rest = append(rest, m)
				}
			}
			c.queue[i][q] = rest
		}
	}
	return k
}

func (c *tcluster) count(fs ...filter) int {
	c.collect()
	f := all(fs...)
	k := 0
	for i := 0; i < c.n; i++ {
		for q := 0; q < c.n; q++ {
			for _, m := range c.queue[i][q] {
				if f(m) {
					k++
				}
			}
		}
	}
	return k
}

// isolate holds every link to and from replica i (a slow or partitioned replica); heal releases.
func (c *tcluster) isolate(i int32) {
	for q := 0; q < c.n; q++ {
		c.held[i][q], c.held[q][i] = true, true
	}
}

func (c *tcluster) heal() {
	for i := 0; i < c.n; i++ {
		for q := 0; q < c.n; q++ {
			c.held[i][q] = false
		}
	}
}

func cas(k int64, old, v int64) state.Command {
	return state.Command{Op: state.CAS, K: state.Key(k), V: state.Value(v), OldValue: state.Value(old)}
}

// propose has replica i's run loop take one client RMW (HandleRMW, with the client's writer).
func (c *tcluster) propose(i int32, cmd state.Command) {
	buf := new(bytes.Buffer)
	c.replies = append(c.replies, buf)
	c.props = append(c.props, cmd)
	p := &genericsmr.Propose{
		Propose: &genericsmrproto.Propose{CommandId: int32(len(c.replies) - 1), Command: cmd},
		Reply:   bufio.NewWriter(buf),
	}
	c.logf("propose %v at %d", cmd, i)
	c.onReplica(i, "handlePropose", func() {
		c.e[i].R.mtx.Lock()
		defer c.e[i].R.mtx.Unlock()
		c.e[i].handlePropose(p)
	})
}

// recover has replica i's run loop start the recovery of instance q.k (what its executor asks for,
// through instancesToRecover, after the commit grace period).
func (c *tcluster) recover(i, q, k int32) {
	c.logf("recover %d.%d at %d", q, k, i)
	c.e[i].instancesToRecover <- &instanceId{q, k}
	c.onReplica(i, fmt.Sprintf("startRecoveryForInstance(%d.%d)", q, k), func() { c.e[i].Loop(nil) })
}

func (c *tcluster) inst(i, q, k int32) *Instance { return c.e[i].InstanceSpace[q][k] }

func committed(in *Instance) bool {
	return in != nil && (in.Status == epaxosproto.COMMITTED || in.Status == epaxosproto.EXECUTED)
}

func sameCmds(a, b []state.Command) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

func instString(in *Instance) string {
	return fmt.Sprintf("{cmds %v seq %d deps %v base %v status %d ballot %d}", in.Cmds, in.Seq, in.Deps, in.Base, in.Status, in.ballot)
}

// agreementError: the first instance two replicas committed with different values (command,
// seq, deps, base), or "".
func (c *tcluster) agreementError() string {
	for q := int32(0); q < int32(c.n); q++ {
		for k := int32(0); k < testRowSize; k++ {
			var first *Instance
			fi := -1
			for i := 0; i < c.n; i++ {
				in := c.e[i].InstanceSpace[q][k]
				if !committed(in) {
					continue
				}
				if first == nil {
					first, fi = in, i
					continue
				}
				d1, d2 := first.Deps, in.Deps
				for x := c.n; x < DS; x++ {
					d1[x], d2[x] = 0, 0
				}
				if !sameCmds(first.Cmds, in.Cmds) || first.Seq != in.Seq || d1 != d2 || first.Base != in.Base {
					return fmt.Sprintf("instance %d.%d: replica %d committed %s, replica %d committed %s",
						q, k, fi, instString(first), i, instString(in))
				}
			}
		}
	}
	return ""
}

// depsError: two interfering committed instances neither of which has the other in its deps.
func (c *tcluster) depsError() string {
	type ci struct {
		q, k int32
		in   *Instance
	}
	var cs []ci
	for q := int32(0); q < int32(c.n); q++ {
		for k := int32(0); k < testRowSize; k++ {
			for i := 0; i < c.n; i++ {
				if in := c.e[i].InstanceSpace[q][k]; committed(in) {
					cs = append(cs, ci{q, k, in})
					break
				}
			}
		}
	}
	for x := range cs {
		for y := x + 1; y < len(cs); y++ {
			a, b := cs[x], cs[y]
			if !state.ConflictBatch(a.in.Cmds, b.in.Cmds) {
				continue
			}
			if a.in.Deps[b.q] >= b.k || b.in.Deps[a.q] >= a.k {
				continue
			}
			return fmt.Sprintf("interfering committed instances %d.%d %s and %d.%d %s: neither is in the other's deps",
				a.q, a.k, instString(a.in), b.q, b.k, instString(b.in))
		}
	}
	return ""
}

// ready: instance q.k is committed with its command, and so is every instance its execution
// waits for (the executor would not block on it).
func (c *tcluster) ready(i int32, q, k int32, seen map[[2]int32]bool) bool {
	if seen[[2]int32{q, k}] {
		return true
	}
	seen[[2]int32{q, k}] = true
	e := c.e[i]
	in := e.InstanceSpace[q][k]
	if !committed(in) || in.Cmds == nil {
		return false
	}
	if in.Status == epaxosproto.EXECUTED {
		return true
	}
	for p := int32(0); p < int32(c.n); p++ {
		for j := e.ExecedUpTo[p] + 1; j <= in.Deps[p]; j++ {
			if j >= testRowSize || !c.ready(i, p, j, seen) {
				return false
			}
		}
	}
	return true
}

// execute runs replica i's executor over its committed instances (one scan of executeCommands at
// a time, over the instances whose execution does not block), then its run loop on the overwrites
// the executor queued (executeOverwrite: the store, and Executed to the instance's leader).
func (c *tcluster) execute(i int32) {
	e := c.e[i]
	for progress := true; progress && !c.dead[i]; {
		progress = false
		c.onReplica(i, "executor", func() {
			e.R.mtx.Lock()
			defer e.R.mtx.Unlock()
			for q := int32(0); q < int32(c.n); q++ {
				for k := e.ExecedUpTo[q] + 1; k < e.crtInstance[q]; k++ {
					in := e.InstanceSpace[q][k]
					if in != nil && in.Status == epaxosproto.EXECUTED {
						if k == e.ExecedUpTo[q]+1 {
							e.ExecedUpTo[q] = k
						}
						continue
					}
					if !c.ready(i, q, k, map[[2]int32]bool{}) {
						break
					}
					if e.exec.executeCommand(q, k) {
						progress = true
						if k == e.ExecedUpTo[q]+1 {
							e.ExecedUpTo[q] = k
						}
					}
				}
			}
		})
		var eos []*ExecuteOverwrite
		for len(e.executeOverwriteChan) > 0 {
			eos = append(eos, <-e.executeOverwriteChan)
		}
		for _, eo := range eos {
			c.execs[i] = append(c.execs[i], event{eo.K, eo.V, *eo.T, eo.Leader, eo.Slot})
			e.executeOverwriteChan <- eo
			c.onReplica(i, "Loop(executeOverwrite)", func() { e.Loop(nil) })
		}
	}
}

// execError: two replicas whose executors applied different overwrites (one sequence must be a
// prefix of the other, per key).
func (c *tcluster) execError() string {
	perKey := func(es []event) map[state.Key][]event {
		m := make(map[state.Key][]event)
		for _, x := range es {
			m[x.k] = append(m[x.k], x)
		}
		return m
	}
	for i := 0; i < c.n; i++ {
		for j := i + 1; j < c.n; j++ {
			a, b := perKey(c.execs[i]), perKey(c.execs[j])
			for k, as := range a {
				bs := b[k]
				l := len(as)
				if len(bs) < l {
					l = len(bs)
				}
				for x := 0; x < l; x++ {
					if as[x].v != bs[x].v || as[x].t != bs[x].t {
						return fmt.Sprintf("key %d: replica %d executed %v, replica %d executed %v", k, i, as, j, bs)
					}
				}
			}
		}
	}
	return ""
}

// knownUncommitted: the instances replica i knows of (below crtInstance) that it has not committed.
func (c *tcluster) knownUncommitted(i int32) [][2]int32 {
	var out [][2]int32
	e := c.e[i]
	for q := int32(0); q < int32(c.n); q++ {
		for k := int32(0); k < e.crtInstance[q] && k < testRowSize; k++ {
			if !committed(e.InstanceSpace[q][k]) {
				out = append(out, [2]int32{q, k})
			}
		}
	}
	return out
}

// check fails the test on a panic, a disagreement, a dependency violation or divergent execution.
func (c *tcluster) check() {
	c.t.Helper()
	if len(c.panics) > 0 {
		c.t.Fatalf("%s\nschedule:\n  %s", c.panics[0], strings.Join(c.log, "\n  "))
	}
	for _, f := range []func() string{c.agreementError, c.depsError, c.execError, c.baseError} {
		if s := f(); s != "" {
			c.t.Fatalf("%s\nschedule:\n  %s", s, strings.Join(c.log, "\n  "))
		}
	}
}

func (c *tcluster) summary() string {
	var b strings.Builder
	for i := 0; i < c.n; i++ {
		fmt.Fprintf(&b, "replica %d (dead %v):", i, c.dead[i])
		var ks []string
		for q := 0; q < c.n; q++ {
			for k := 0; k < testRowSize; k++ {
				if in := c.e[i].InstanceSpace[q][k]; in != nil {
					ks = append(ks, fmt.Sprintf(" %d.%d%s", q, k, instString(in)))
				}
			}
		}
		sort.Strings(ks)
		b.WriteString(strings.Join(ks, ""))
		b.WriteString("\n")
	}
	return b.String()
}

// panicSite: the innermost frame of the handler's code in the panicking goroutine's stack.
func panicSite() string {
	lines := strings.Split(string(debug.Stack()), "\n")
	for k, l := range lines {
		if strings.Contains(l, "/src/gryff/") && !strings.Contains(l, "_test.go") && k > 0 {
			f := strings.TrimSpace(lines[k-1])
			if j := strings.Index(f, "("); j >= 0 {
				f = f[:j]
			}
			l = strings.TrimSpace(l)
			if j := strings.LastIndex(l, "/"); j >= 0 {
				l = l[j+1:]
			}
			if j := strings.Index(l, " "); j >= 0 {
				l = l[:j]
			}
			return f + " " + l
		}
	}
	return "?"
}
