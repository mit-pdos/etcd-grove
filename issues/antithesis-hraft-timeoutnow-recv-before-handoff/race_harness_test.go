package main

// A three-node cluster of the server's raft, built as main() builds it (the
// tracer, the traced stores, transport and state machine of wrap.go, raft
// with the patches the image applies), in one process, with a network the
// test controls. Nothing of wrap.go, fsm.go or main.go is changed or
// replaced: the test only chooses what the network does and, through the
// transport's Consumer channel, when raft's main loop takes a request the
// traced transport has handed it.
//
// The nodes' reports are recorded in the order their sinks emit them (each
// node's tracekit.Sink calls its log function under its lock, before it
// would send the datagram), with the fields the collector adds (node, boot,
// seq, k), so the recorded file is the stream.ndjson the driver's collector
// would write for the run.

import (
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/hashicorp/go-hclog"
	"github.com/hashicorp/raft"
	raftboltdb "github.com/hashicorp/raft-boltdb/v2"

	"tracekit"
)

// ---- the stream, as the collector writes it.

type recorder struct {
	mu    sync.Mutex
	lines [][]byte
}

func (rc *recorder) logFor(node string) func(msg string, kv ...any) {
	boot := strconv.FormatInt(time.Now().UnixNano(), 10)
	var seq uint64
	return func(msg string, kv ...any) {
		// Called with the node's Sink lock held, as tracekit.Sink.emit does
		// before sending: the same fields, encoded the same way.
		ev := map[string]any{"e": msg}
		for i := 0; i+1 < len(kv); i += 2 {
			ev[fmt.Sprint(kv[i])] = kv[i+1]
		}
		seq++
		rc.mu.Lock()
		defer rc.mu.Unlock()
		ev["boot"], ev["seq"], ev["node"], ev["k"] = boot, seq, node, len(rc.lines)+1
		b, err := json.Marshal(ev)
		if err != nil {
			panic(err)
		}
		rc.lines = append(rc.lines, b)
	}
}

func (rc *recorder) len() int {
	rc.mu.Lock()
	defer rc.mu.Unlock()
	return len(rc.lines)
}

func (rc *recorder) write(path string, n int) error {
	rc.mu.Lock()
	defer rc.mu.Unlock()
	if n > len(rc.lines) {
		n = len(rc.lines)
	}
	var sb strings.Builder
	for _, l := range rc.lines[:n] {
		sb.Write(l)
		sb.WriteByte('\n')
	}
	return os.WriteFile(path, []byte(sb.String()), 0o644)
}

func (rc *recorder) find(pred func(ev map[string]any) bool) int {
	rc.mu.Lock()
	defer rc.mu.Unlock()
	for i, l := range rc.lines {
		var ev map[string]any
		_ = json.Unmarshal(l, &ev)
		if pred(ev) {
			return i + 1
		}
	}
	return 0
}

// ---- the network: TCP on loopback, with links the test can cut, and a
// TimeoutNow request the test can keep in flight.

type network struct {
	mu      sync.Mutex
	addrs   map[string]string // id -> address
	ids     map[string]string // address -> id
	cut     map[[2]string]bool
	noDial  map[[2]string]bool
	conns   map[[2]string][]*linkConn
	holdTN  map[[2]string]bool // hold the next TimeoutNow request on this link
	held    chan struct{}      // closed when one is held
	release chan struct{}      // close to deliver it
}

func newNetwork() *network {
	return &network{addrs: map[string]string{}, ids: map[string]string{}, cut: map[[2]string]bool{}, noDial: map[[2]string]bool{},
		conns: map[[2]string][]*linkConn{}, holdTN: map[[2]string]bool{},
		held: make(chan struct{}), release: make(chan struct{})}
}

// isolate cuts every link to and from id. A request already held in the
// network is not lost: it is delivered when released.
func (nw *network) isolate(id string) {
	nw.mu.Lock()
	var toClose []*linkConn
	for a := range nw.addrs {
		if a == id {
			continue
		}
		for _, l := range [][2]string{{id, a}, {a, id}} {
			nw.cut[l] = true
			toClose = append(toClose, nw.conns[l]...)
			nw.conns[l] = nil
		}
	}
	nw.mu.Unlock()
	for _, c := range toClose {
		c.Close()
	}
}

func (nw *network) isCut(from, to string) bool {
	nw.mu.Lock()
	defer nw.mu.Unlock()
	return nw.cut[[2]string{from, to}] || nw.cut[[2]string{to, from}] || nw.noDial[[2]string{from, to}]
}

// cutDials makes from's connections to to fail (its requests to to and
// their replies), and leaves to's connections to from alone.
func (nw *network) cutDials(from, to string) {
	nw.mu.Lock()
	nw.noDial[[2]string{from, to}] = true
	cs := nw.conns[[2]string{from, to}]
	nw.conns[[2]string{from, to}] = nil
	nw.mu.Unlock()
	for _, c := range cs {
		c.Close()
	}
}

type layer struct {
	nw   *network
	self string
	ln   net.Listener
}

func (l *layer) Accept() (net.Conn, error) { return l.ln.Accept() }
func (l *layer) Close() error              { return l.ln.Close() }
func (l *layer) Addr() net.Addr            { return l.ln.Addr() }

func (l *layer) Dial(addr raft.ServerAddress, timeout time.Duration) (net.Conn, error) {
	to := l.nw.ids[string(addr)]
	if l.nw.isCut(l.self, to) {
		return nil, errors.New("test network: link cut")
	}
	c, err := net.DialTimeout("tcp", string(addr), timeout)
	if err != nil {
		return nil, err
	}
	lc := &linkConn{Conn: c, nw: l.nw, from: l.self, to: to}
	l.nw.mu.Lock()
	k := [2]string{l.self, to}
	l.nw.conns[k] = append(l.nw.conns[k], lc)
	l.nw.mu.Unlock()
	return lc, nil
}

// linkConn is the dialing side of a connection.
type linkConn struct {
	net.Conn
	nw       *network
	from, to string
	mu       sync.Mutex
	pending  bool // a held request not yet written
	closing  bool
}

func (c *linkConn) Write(b []byte) (int, error) {
	if c.nw.isCut(c.from, c.to) {
		return 0, errors.New("test network: link cut")
	}
	// NetworkTransport writes a request as its type byte and its encoding,
	// in one flush.
	if len(b) > 0 && b[0] == 3 /* rpcTimeoutNow */ {
		c.nw.mu.Lock()
		hold := c.nw.holdTN[[2]string{c.from, c.to}]
		delete(c.nw.holdTN, [2]string{c.from, c.to})
		c.nw.mu.Unlock()
		if hold {
			buf := append([]byte(nil), b...)
			c.mu.Lock()
			c.pending = true
			c.mu.Unlock()
			close(c.nw.held)
			go func() {
				<-c.nw.release
				// The bytes left the sender long ago (its Write returned);
				// its deadline no longer applies to them.
				_ = c.Conn.SetWriteDeadline(time.Time{})
				if _, err := c.Conn.Write(buf); err != nil {
					panic(fmt.Sprintf("test network: delivering the held request: %v", err))
				}
				c.mu.Lock()
				c.pending = false
				closing := c.closing
				c.mu.Unlock()
				if closing {
					time.Sleep(time.Second)
					c.Conn.Close()
				}
			}()
			return len(b), nil
		}
	}
	return c.Conn.Write(b)
}

func (c *linkConn) Read(b []byte) (int, error) {
	if c.nw.isCut(c.from, c.to) {
		return 0, errors.New("test network: link cut")
	}
	return c.Conn.Read(b)
}

func (c *linkConn) Close() error {
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.pending {
		// In flight: the bytes still reach the peer.
		c.closing = true
		return nil
	}
	return c.Conn.Close()
}

// ---- the hand-off to raft's main loop.

// heldTransport is the server's traced transport with the channel raft's
// main loop reads requests from interposed: requests pass through in order,
// and one TimeoutNow request can be kept from raft until the test releases
// it. Raft's main loop taking it later is the same, for every report the
// tracer makes, as the main loop taking other cases of its select first:
// the traced transport has reported the request and set it in flight
// either way, and reports nothing more until raft answers it.
type heldTransport struct {
	*tracedTransport
	ch      chan raft.RPC
	hold    atomic.Bool
	held    chan struct{}
	release chan struct{}
}

func newHeldTransport(tt *tracedTransport) *heldTransport {
	h := &heldTransport{tracedTransport: tt, ch: make(chan raft.RPC), held: make(chan struct{}), release: make(chan struct{})}
	go func() {
		for rpc := range tt.consumer {
			if _, ok := rpc.Command.(*raft.TimeoutNowRequest); ok && h.hold.CompareAndSwap(true, false) {
				close(h.held)
				<-h.release
			}
			h.ch <- rpc
		}
	}()
	return h
}

func (h *heldTransport) Consumer() <-chan raft.RPC { return h.ch }

// ---- a node, built as main() builds it.

type node struct {
	id    string
	r     *raft.Raft
	tr    *tracer
	trans *heldTransport
	store *raftboltdb.BoltStore
}

type cluster struct {
	t     *testing.T
	nw    *network
	rec   *recorder
	nodes map[string]*node
	ids   []string
}

func newCluster(t *testing.T, dir string) *cluster {
	ids := []string{"raft1", "raft2", "raft3"}
	c := &cluster{t: t, nw: newNetwork(), rec: &recorder{}, nodes: map[string]*node{}, ids: ids}
	lns := map[string]net.Listener{}
	for _, id := range ids {
		ln, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		lns[id] = ln
		c.nw.addrs[id] = ln.Addr().String()
		c.nw.ids[ln.Addr().String()] = id
	}
	var peers []string
	for _, id := range ids {
		peers = append(peers, id+"="+c.nw.addrs[id])
	}
	logf, err := os.Create(filepath.Join(dir, "raft.log"))
	if d := os.Getenv("RACE_OUT"); d != "" {
		logf, err = os.Create(filepath.Join(d, t.Name()+".raft.log"))
	}
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { logf.Close() })
	for _, id := range ids {
		c.nodes[id] = c.start(id, lns[id], strings.Join(peers, ","), filepath.Join(dir, id), logf)
	}
	return c
}

// start is main() from its tracer to its bootstrap (main.go 126-221), with
// the configuration's defaults (no environment overrides) and the test's
// stream layer in place of the TCP one.
func (c *cluster) start(id string, ln net.Listener, peers, dataDir string, logw io.Writer) *node {
	t := c.t
	if err := os.MkdirAll(dataDir, 0o755); err != nil {
		t.Fatal(err)
	}
	logger := hclog.New(&hclog.LoggerOptions{Name: "raft-" + id, Level: hclog.Info, Output: logw})
	tr := &tracer{addrs: map[string]string{}}
	for _, p := range strings.Split(peers, ",") {
		if kv := strings.SplitN(p, "=", 2); len(kv) == 2 {
			tr.addrs[kv[1]] = kv[0]
		}
	}
	tr.sink = tracekit.New(c.rec.logFor(id))

	conf := raft.DefaultConfig()
	conf.LocalID = raft.ServerID(id)
	conf.Logger = logger
	conf.HeartbeatTimeout = 2 * time.Second
	conf.ElectionTimeout = 2 * time.Second
	conf.LeaderLeaseTimeout = time.Second
	conf.CommitTimeout = 500 * time.Millisecond
	conf.SnapshotInterval = 1000 * time.Hour
	conf.SnapshotThreshold = 1 << 40
	conf.TrailingLogs = 1 << 40
	conf.MaxAppendEntries = 4
	conf.PreVoteDisabled = false

	store, err := raftboltdb.NewBoltStore(filepath.Join(dataDir, "raft.db"))
	if err != nil {
		t.Fatal(err)
	}
	snaps, err := raft.NewFileSnapshotStoreWithLogger(dataDir, 3, logger)
	if err != nil {
		t.Fatal(err)
	}
	netTrans := raft.NewNetworkTransportWithConfig(&raft.NetworkTransportConfig{
		Stream:          &layer{nw: c.nw, self: id, ln: ln},
		MaxPool:         3,
		Timeout:         800 * time.Millisecond,
		Logger:          logger,
		MaxRPCsInFlight: raft.DefaultMaxRPCsInFlight,
	})
	trans := newHeldTransport(newTracedTransport(netTrans, tr, true))

	tr.boot(store, store, snaps)
	fsm := &sumFSM{node: id}
	atomic.StoreInt64(&tr.builder, goid())
	r, err := raft.NewRaft(conf, tracedFSM{fsm, tr}, tracedLogs{store, tr}, tracedStable{store, tr}, tracedSnaps{snaps, tr}, trans)
	if err != nil {
		t.Fatal(err)
	}
	tr.attach(r)

	existing, err := raft.HasExistingState(store, store, snaps)
	if err != nil {
		t.Fatal(err)
	}
	if !existing {
		var cfg raft.Configuration
		for _, p := range strings.Split(peers, ",") {
			kv := strings.SplitN(p, "=", 2)
			cfg.Servers = append(cfg.Servers, raft.Server{Suffrage: raft.Voter, ID: raft.ServerID(kv[0]), Address: raft.ServerAddress(kv[1])})
		}
		if err := r.BootstrapCluster(cfg).Error(); err != nil && !errors.Is(err, raft.ErrCantBootstrap) {
			t.Fatal(err)
		}
	}
	return &node{id: id, r: r, tr: tr, trans: trans, store: store}
}

func (c *cluster) shutdown() {
	for _, n := range c.nodes {
		_ = n.r.Shutdown().Error()
		_ = n.store.Close()
	}
}

func waitFor(t *testing.T, what string, d time.Duration, cond func() bool) {
	t.Helper()
	deadline := time.Now().Add(d)
	for !cond() {
		if time.Now().After(deadline) {
			t.Fatalf("timed out waiting for %s", what)
		}
		time.Sleep(5 * time.Millisecond)
	}
}

// settled waits for a leader whose log every node has, committed.
func (c *cluster) settled(d time.Duration) *node {
	var lead *node
	waitFor(c.t, "a leader with its log on every node", d, func() bool {
		lead = nil
		for _, n := range c.nodes {
			if n.r.State() == raft.Leader {
				lead = n
			}
		}
		if lead == nil {
			return false
		}
		last := lead.r.LastIndex()
		for _, n := range c.nodes {
			if n.r.LastIndex() != last || n.r.CommitIndex() != last || n.r.AppliedIndex() != last {
				return false
			}
		}
		return true
	})
	return lead
}
