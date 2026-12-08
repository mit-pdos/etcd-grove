// Deterministic test for state-machine safety across a deposed leader's InstallSnapshot. A leader L of term T steps
// down while its replication goroutine for a follower F is asleep in its failure backoff (replicateTo waits on
// time.After and shutdownCh only, not stopCh). Meanwhile L follows the leader X of a newer term T0, applies entries
// committed in T0 and takes a snapshot of them. The goroutine wakes, misses its follower's previous entry in the
// compacted log and sends the snapshot by sendLatestSnapshot, as a request of term T (no check of the server's current
// term there, unlike replicateTo's before AppendEntries). F, still in term T, holds the snapshot's last entry, keeps
// its log and sets lastApplied = lastSnapshot = (s, st). An AppendEntries of term T that L sent before (built while
// L led T, carrying L's uncommitted term-T entries) is delivered late: F truncates its log below s and stores them.
// F's last entry is still (s, st) through lastSnapshot (getLastEntry), so X's AppendEntries with previous entry s
// matches and F stores X's entries past a hole. F then leads; a server that joins later catches up from F's log
// store and applies L's never-committed commands where every other server applied different ones.
//
// Only the exported API is used: raft.InmemStores, examples/snapstore (wrapped to see Open), examples/inproc
// (partitions) wrapped in a raft.Transport that loses or captures chosen AppendEntries requests and offers no
// pipeline, ReloadConfig, Snapshot, LeadershipTransferToServer, AddNonvoter, and a user FSM whose state is the list
// of (index, command) pairs it applied. Every server's applies and restores are also recorded outside the FSM.
//
// Configuration (all servers): MaxAppendEntries 3, TrailingLogs 64 (L lowers its own to 0 by ReloadConfig before its
// snapshot), snapshots only when the test calls Snapshot(), timeouts 100 ms, pre-vote on.
//
// Scenario (servers 1..5 voters, server 6 = G joins at the end; p = 3: configuration, X's no-op, c0; s = p+9):
//  1. X, the first server elected, leads T1; every voter holds 1..p, committed.
//  2. {X, F}, everyone else alone: X appends c1..c9 at p+1..s (term T1); they reach F only (never committed in T1).
//  3. {H, I, L} | {X} | {F}, then the link L-F opens: L is elected in T among the three (their logs end at p); F
//     adopts T from L's heartbeats. The network loses every AppendEntries with entries from L (only heartbeats get
//     through, so L keeps its lease but commits nothing); L appends l1, l2 (p+1 = L's no-op, p+2, p+3). The first
//     request to F carrying p+1..p+3 (previous entry p) is captured: it reaches F only in step 7. L's replication
//     goroutine for F fails K = 10 times (backoff 10 ms · 2^(k-2)) and sleeps 2.56 s.
//  4. {X, H, I} | {L, F}: L loses its lease and steps down (term T). X (the only one whose pre-vote can win) leads T0
//     and commits its no-op at s+1 with H and I, which commits c1..c9.
//  5. X-L open; the network loses X's AppendEntries to L that carry entries past s. L adopts T0, replaces its
//     suffix by c1..c9, commits min(X's commit, s) = s and applies up to s. L lowers TrailingLogs to 0 and takes a
//     snapshot (s, T1); its log store is emptied.
//  6. L's goroutine wakes (still in term T's replicateTo), misses entry p and sends its snapshot (s, T1) to F as an
//     InstallSnapshot of term T. F (term T, log ends with (s, T1)) installs it, keeps its log.
//  7. The captured request {T, prev p, [L's no-op, l1, l2]} is delivered: F deletes p+1..s, stores L's entries; its
//     lastLog is (p+3, T), its lastSnapshot (s, T1).
//  8. Heal. X's AppendEntries with previous entry s matches F's snapshot; F stores s+1.. past the hole p+4..s.
//  9. X transfers leadership to F. F adds G as a nonvoter: G catches up from F's log store, batches of 3 from index 1:
//     [c0's prefix], then [L's no-op, l1, l2] with F's commit index, then (at the hole) F's snapshot. G applies l1 and
//     l2 at p+2, p+3, where every other server applied c2, c3.
//
// The test fails (t.Errorf) if two servers applied different commands at one index; it fails with t.Fatal if a
// scheduled step does not happen. With sendLatestSnapshot's term check (the fix) step 6 sends nothing: the test
// observes the goroutine open the snapshot and then send nothing, logs it, and runs the rest of the schedule (F is then
// repaired by X as usual) and finds no violation.
package deposedleadersnapshottest

import (
	"encoding/json"
	"fmt"
	"io"
	"sort"
	"strconv"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/hashicorp/raft"
	"hraftissue/inproc"
	"hraftissue/snapstore"
)

const (
	nVoters          = 5
	nNet             = 6 // server 6 (G) joins at the end
	gID              = 6
	maxAppendEntries = 3
	trailingLogs     = 64
	nC               = 9  // X's commands c1..c9, committed in T0
	k                = 10 // L's failed AppendEntries to F before its long backoff (10 ms * 2^(k-2) = 2.56 s)
)

// --- the FSM: the list of (index, command) pairs applied; Restore replaces it

type entry struct {
	Index uint64
	Cmd   string
}

type event struct {
	server  int
	index   uint64
	cmd     string
	restore bool
}

type recorder struct {
	mu     sync.Mutex
	events []event
}

func (r *recorder) add(e event) {
	r.mu.Lock()
	r.events = append(r.events, e)
	r.mu.Unlock()
}

func (r *recorder) all() []event {
	r.mu.Lock()
	defer r.mu.Unlock()
	return append([]event(nil), r.events...)
}

type listFSM struct {
	id  int
	rec *recorder
	mu  sync.Mutex
	got []entry
}

func (f *listFSM) Apply(l *raft.Log) interface{} {
	f.mu.Lock()
	f.got = append(f.got, entry{l.Index, string(l.Data)})
	f.mu.Unlock()
	f.rec.add(event{server: f.id, index: l.Index, cmd: string(l.Data)})
	return nil
}

func (f *listFSM) Snapshot() (raft.FSMSnapshot, error) {
	f.mu.Lock()
	defer f.mu.Unlock()
	return listSnap(append([]entry(nil), f.got...)), nil
}

func (f *listFSM) Restore(rc io.ReadCloser) error {
	defer rc.Close()
	b, err := inproc.ReadAll(rc)
	if err != nil {
		return err
	}
	var got []entry
	if err := json.Unmarshal(b, &got); err != nil {
		return err
	}
	f.mu.Lock()
	f.got = got
	f.mu.Unlock()
	for _, e := range got {
		f.rec.add(event{server: f.id, index: e.Index, cmd: e.Cmd, restore: true})
	}
	return nil
}

type listSnap []entry

func (s listSnap) Persist(sink raft.SnapshotSink) error {
	b, err := json.Marshal([]entry(s))
	if err != nil {
		sink.Cancel()
		return err
	}
	if _, err := sink.Write(b); err != nil {
		sink.Cancel()
		return err
	}
	return sink.Close()
}

func (listSnap) Release() {}

// --- the snapshot store: snapstore, counting Open (sendLatestSnapshot opens the snapshot it sends)

type watchedStore struct {
	*snapstore.Store
	opens atomic.Int32
}

func (s *watchedStore) Open(id string) (*raft.SnapshotMeta, io.ReadCloser, error) {
	s.opens.Add(1)
	return s.Store.Open(id)
}

// --- the network: partitions over inproc's cuts

type links struct {
	nw  *inproc.Net
	cut [nNet + 1][nNet + 1]bool
}

func (l *links) set(a, b int, on bool) {
	if l.cut[a][b] != on {
		l.cut[a][b] = on
		l.nw.Cut(a, b, on)
	}
}

func (l *links) open2(a, b int) {
	l.set(a, b, false)
	l.set(b, a, false)
}

// partition: cut every link (both directions) between servers in different groups, open the others
func (l *links) partition(group [nNet + 1]int) {
	for a := 1; a <= nNet; a++ {
		for b := 1; b <= nNet; b++ {
			if a != b {
				l.set(a, b, group[a] != group[b])
			}
		}
	}
}

// filterTransport: inproc's transport, which loses the AppendEntries requests its filter selects (a message lost by
// the network: the call fails as on a cut link), records the InstallSnapshot requests it sends, and offers no
// pipeline (raft then replicates with AppendEntries calls only, all of which pass the filter)
type filterTransport struct {
	*inproc.Transport
	mu     sync.Mutex
	filter func(target int, req *raft.AppendEntriesRequest) bool
	snaps  []snapSent
}

type snapSent struct {
	target int
	req    raft.InstallSnapshotRequest
	at     time.Time
}

func (t *filterTransport) setFilter(f func(target int, req *raft.AppendEntriesRequest) bool) {
	t.mu.Lock()
	t.filter = f
	t.mu.Unlock()
}

func (t *filterTransport) sent() []snapSent {
	t.mu.Lock()
	defer t.mu.Unlock()
	return append([]snapSent(nil), t.snaps...)
}

func addrIndex(a raft.ServerAddress) int {
	i, err := strconv.Atoi(string(a))
	if err != nil {
		panic(err)
	}
	return i
}

func (t *filterTransport) AppendEntries(id raft.ServerID, target raft.ServerAddress, args *raft.AppendEntriesRequest,
	resp *raft.AppendEntriesResponse) error {
	t.mu.Lock()
	f := t.filter
	t.mu.Unlock()
	if f != nil && f(addrIndex(target), args) {
		return inproc.ErrCut
	}
	return t.Transport.AppendEntries(id, target, args, resp)
}

func (t *filterTransport) AppendEntriesPipeline(id raft.ServerID, target raft.ServerAddress) (raft.AppendPipeline, error) {
	return nil, raft.ErrPipelineReplicationNotSupported
}

func (t *filterTransport) InstallSnapshot(id raft.ServerID, target raft.ServerAddress, args *raft.InstallSnapshotRequest,
	resp *raft.InstallSnapshotResponse, data io.Reader) error {
	t.mu.Lock()
	t.snaps = append(t.snaps, snapSent{target: addrIndex(target), req: *args, at: time.Now()})
	t.mu.Unlock()
	return t.Transport.InstallSnapshot(id, target, args, resp, data)
}

// isHeartbeat: the request heartbeat() sends (no previous entry, no entries, no commit index)
func isHeartbeat(req *raft.AppendEntriesRequest) bool {
	return req.PrevLogEntry == 0 && len(req.Entries) == 0 && req.LeaderCommitIndex == 0
}

func copyReq(r *raft.AppendEntriesRequest) *raft.AppendEntriesRequest {
	c := *r
	c.RPCHeader.ID = append([]byte(nil), r.RPCHeader.ID...)
	c.RPCHeader.Addr = append([]byte(nil), r.RPCHeader.Addr...)
	c.Leader = append([]byte(nil), r.Leader...)
	c.Entries = make([]*raft.Log, len(r.Entries))
	for i, e := range r.Entries {
		l := *e
		l.Data = append([]byte(nil), e.Data...)
		l.Extensions = append([]byte(nil), e.Extensions...)
		c.Entries[i] = &l
	}
	return &c
}

// dump: every server's state, logged when a scheduled step does not happen
var dump func() string

func waitFor(t *testing.T, what string, d time.Duration, cond func() bool) {
	t.Helper()
	deadline := time.Now().Add(d)
	for !cond() {
		if time.Now().After(deadline) {
			t.Fatalf("timed out waiting for %s; %s", what, dump())
		}
		time.Sleep(2 * time.Millisecond)
	}
}

func id(i int) raft.ServerID { return raft.ServerID(inproc.Addr(i)) }

func TestDeposedLeaderSnapshot(t *testing.T) {
	nw := inproc.NewNet(nNet)
	ln := &links{nw: nw}
	var voters []raft.Server
	for i := 1; i <= nVoters; i++ {
		voters = append(voters, raft.Server{Suffrage: raft.Voter, ID: id(i), Address: inproc.Addr(i)})
	}

	rec := &recorder{}
	rs := make([]*raft.Raft, nNet+1)
	logs := make([]*raft.InmemStore, nNet+1)
	snaps := make([]*watchedStore, nNet+1)
	transports := make([]*filterTransport, nNet+1)
	for i := 1; i <= nNet; i++ {
		conf := raft.DefaultConfig()
		conf.LocalID = id(i)
		conf.HeartbeatTimeout = 100 * time.Millisecond
		conf.ElectionTimeout = 100 * time.Millisecond
		conf.LeaderLeaseTimeout = 100 * time.Millisecond
		conf.CommitTimeout = 5 * time.Millisecond
		conf.MaxAppendEntries = maxAppendEntries
		conf.TrailingLogs = trailingLogs
		conf.SnapshotThreshold = 1 << 62
		conf.SnapshotInterval = time.Hour
		logs[i] = raft.NewInmemStore()
		stable := raft.NewInmemStore()
		snaps[i] = &watchedStore{Store: snapstore.New()}
		trans := &filterTransport{Transport: nw.Transport(i)}
		transports[i] = trans
		if i <= nVoters {
			if err := raft.BootstrapCluster(conf, logs[i], stable, snaps[i], trans, raft.Configuration{Servers: voters}); err != nil {
				t.Fatal(err)
			}
		}
		r, err := raft.NewRaft(conf, &listFSM{id: i, rec: rec}, logs[i], stable, snaps[i], trans)
		if err != nil {
			t.Fatal(err)
		}
		rs[i] = r
	}
	t.Cleanup(func() {
		for i := 1; i <= nNet; i++ {
			transports[i].setFilter(nil)
		}
		ln.partition([nNet + 1]int{})
		done := make(chan struct{})
		go func() {
			for i := 1; i <= nNet; i++ {
				rs[i].Shutdown().Error()
			}
			close(done)
		}()
		select {
		case <-done:
		case <-time.After(10 * time.Second):
			t.Log("shutdown timed out")
		}
	})

	dump = func() string {
		out := "servers:"
		for i := 1; i <= nNet; i++ {
			out += fmt.Sprintf(" S%d{%v term %d last %d commit %d applied %d}", i, rs[i].State(), rs[i].CurrentTerm(),
				rs[i].LastIndex(), rs[i].CommitIndex(), rs[i].AppliedIndex())
		}
		return out
	}
	leaderAmong := func(set []int, minTerm uint64) int {
		for _, i := range set {
			if rs[i].State() == raft.Leader && rs[i].CurrentTerm() > minTerm {
				return i
			}
		}
		return 0
	}
	// logStore: the entries of server i's log store in [lo, hi], as index:term:data
	logStore := func(i int, lo, hi uint64) []string {
		var out []string
		for j := lo; j <= hi; j++ {
			var l raft.Log
			if err := logs[i].GetLog(j, &l); err == nil {
				data := fmt.Sprintf("%q", l.Data)
				if l.Type != raft.LogCommand {
					data = l.Type.String()
				}
				out = append(out, fmt.Sprintf("%d:t%d:%s", l.Index, l.Term, data))
			} else {
				out = append(out, fmt.Sprintf("%d:-", j))
			}
		}
		return out
	}
	all := []int{1, 2, 3, 4, 5}

	// 1. X leads T1; every voter holds 1..p (configuration, X's no-op, c0), committed
	var x int
	waitFor(t, "a first leader", 10*time.Second, func() bool { x = leaderAmong(all, 0); return x != 0 })
	termX := rs[x].CurrentTerm()
	if err := rs[x].Apply([]byte("c0"), 0).Error(); err != nil {
		t.Fatalf("X's c0: %v", err)
	}
	p := rs[x].LastIndex()
	if p != 3 {
		t.Fatalf("X's c0 is at %d, want 3 (the schedule's batch boundaries assume it)", p)
	}
	waitFor(t, "every voter to hold 1..p in T1", 5*time.Second, func() bool {
		for _, i := range all {
			if rs[i].LastIndex() != p || rs[i].CurrentTerm() != termX {
				return false
			}
		}
		return rs[x].CommitIndex() == p && rs[x].State() == raft.Leader
	})
	f := x%nVoters + 1
	var rest []int // H, I, L (L fixed in step 3)
	for _, i := range all {
		if i != x && i != f {
			rest = append(rest, i)
		}
	}
	s := p + nC

	// 2. {X, F}, everyone else alone: X's c1..c9 reach F only
	var group [nNet + 1]int
	for i := 1; i <= nNet; i++ {
		group[i] = i + 10
	}
	group[x], group[f] = 1, 1
	ln.partition(group)
	for j := 1; j <= nC; j++ {
		rs[x].Apply([]byte(fmt.Sprintf("c%d", j)), 0) // committed only in T0; the outcome is not needed
	}
	waitFor(t, "X's commands to reach F", 5*time.Second, func() bool {
		return rs[x].LastIndex() == s && rs[f].LastIndex() == s
	})
	if rs[x].CommitIndex() != p {
		t.Fatalf("X committed %d with F only (want %d)", rs[x].CommitIndex(), p)
	}

	// 3. {H, I, L} elect L. The network loses every AppendEntries with entries (or a commit index) from them; the
	// first request to F carrying p+1..p+3 is captured for step 7.
	var mu sync.Mutex
	var lostToF [nNet + 1]int // per sender: AppendEntries to F lost (= the replication's failure count: none succeeds)
	var held *raft.AppendEntriesRequest
	heldFrom := 0
	for _, i := range rest {
		i := i
		transports[i].setFilter(func(target int, req *raft.AppendEntriesRequest) bool {
			if isHeartbeat(req) {
				return false
			}
			mu.Lock()
			defer mu.Unlock()
			if target == f {
				lostToF[i]++
				if held == nil && req.PrevLogEntry == p && len(req.Entries) == 3 && req.Entries[0].Index == p+1 {
					held = copyReq(req)
					heldFrom = i
				}
			}
			return true
		})
	}
	group = [nNet + 1]int{}
	for i := 1; i <= nNet; i++ {
		group[i] = i + 10
	}
	for _, i := range rest {
		group[i] = 1
	}
	ln.partition(group)
	var l int
	waitFor(t, "a leader among H, I, L", 10*time.Second, func() bool { l = leaderAmong(rest, termX); return l != 0 })
	termL := rs[l].CurrentTerm()
	var h, i2 int
	for _, i := range rest {
		if i != l {
			if h == 0 {
				h = i
			} else {
				i2 = i
			}
		}
	}
	// L's messages to F get through; F's to L are lost (so F learns no term from L: its pre-vote requests to L would
	// carry L's term back to F once L has a newer one). Responses to L's requests are lost with them; L's requests to
	// F all fail anyway (the filter loses its AppendEntries, the fast path refuses its heartbeats of a newer term).
	ln.set(l, f, false)
	rs[l].Apply([]byte("l1"), 0) // never committed
	rs[l].Apply([]byte("l2"), 0)
	t.Logf("X=S%d (T1 = %d), F=S%d, L=S%d (T = %d), H=S%d, I=S%d, G=S%d; prefix 1..%d, X's c1..c%d at %d..%d",
		x, termX, f, l, termL, h, i2, gID, p, nC, p+1, s)
	waitFor(t, "L's request to F carrying p+1..p+3 to be captured", 5*time.Second, func() bool {
		mu.Lock()
		defer mu.Unlock()
		return held != nil
	})
	if heldFrom != l || held.Term != termL || held.Entries[0].Term != termL || string(held.Entries[1].Data) != "l1" ||
		string(held.Entries[2].Data) != "l2" {
		t.Fatalf("captured request from S%d: term %d, entries %v", heldFrom, held.Term, held.Entries)
	}
	waitFor(t, fmt.Sprintf("L's replication to F to fail %d times", k), 10*time.Second, func() bool {
		mu.Lock()
		defer mu.Unlock()
		return lostToF[l] >= k
	})
	mu.Lock()
	if lostToF[l] != k {
		mu.Unlock()
		t.Fatalf("L's replication to F failed %d times, want %d", lostToF[l], k)
	}
	mu.Unlock()
	// the goroutine returns to replicate(), which calls replicateTo again within CommitTimeout; it then sleeps
	// backoff(10 ms, k) = 2.56 s before it reads the log again
	time.Sleep(30 * time.Millisecond)
	if rs[l].State() != raft.Leader || rs[l].CurrentTerm() != termL || rs[l].CommitIndex() > p {
		t.Fatalf("L is not leader of T with commit index <= p; %s", dump())
	}
	window := time.Now()

	// 4. {X, H, I} | {L, F}: L loses its lease; X leads T0 and commits its no-op at s+1 (and so c1..c9)
	transports[x].setFilter(func(target int, req *raft.AppendEntriesRequest) bool {
		if target != l || len(req.Entries) == 0 || req.Entries[len(req.Entries)-1].Index <= s {
			return false
		}
		// lost once L's log reaches s: L must not receive s+1, so that its applied index stops at s (the requests
		// before, whose previous entry L lacks or holds with another term, reach L and are refused: X walks back)
		lastL, _ := logs[l].LastIndex()
		return lastL >= s
	})
	group = [nNet + 1]int{}
	group[x], group[h], group[i2] = 1, 1, 1
	group[l], group[f] = 2, 2
	group[gID] = 3
	ln.partition(group)
	ln.set(f, l, true)
	var termX0 uint64
	waitFor(t, "X to lead a term above T", 5*time.Second, func() bool {
		if rs[x].State() == raft.Leader && rs[x].CurrentTerm() > termL {
			termX0 = rs[x].CurrentTerm()
			return true
		}
		return false
	})
	waitFor(t, "X to commit its no-op at s+1 with H and I", 5*time.Second, func() bool {
		return rs[x].CommitIndex() == s+1 && rs[h].LastIndex() == s+1 && rs[i2].LastIndex() == s+1
	})
	if rs[l].State() == raft.Leader || rs[l].CurrentTerm() != termL || rs[f].CurrentTerm() > termL {
		t.Fatalf("L should have stepped down in T and F stayed in a term <= T; %s", dump())
	}
	t.Logf("X leads T0 = %d, commit %d (%v after the window opened)", termX0, rs[x].CommitIndex(), time.Since(window))

	// 5. X-L: L adopts T0, takes c1..c9, applies up to s and takes a snapshot (s, T1) with TrailingLogs 0
	ln.open2(x, l)
	waitFor(t, "L to apply up to s in T0", 5*time.Second, func() bool {
		return rs[l].CurrentTerm() == termX0 && rs[l].LastIndex() == s && rs[l].AppliedIndex() == s
	})
	var last raft.Log
	if err := logs[l].GetLog(s, &last); err != nil || last.Term != termX {
		t.Fatalf("L's entry at s: %v %v", last, err)
	}
	if err := rs[l].ReloadConfig(raft.ReloadableConfig{TrailingLogs: 0, SnapshotInterval: time.Hour,
		SnapshotThreshold: 1 << 62, HeartbeatTimeout: 100 * time.Millisecond,
		ElectionTimeout: 100 * time.Millisecond}); err != nil {
		t.Fatalf("L's ReloadConfig: %v", err)
	}
	if err := rs[l].Snapshot().Error(); err != nil {
		t.Fatalf("L's snapshot: %v", err)
	}
	if got := snaps[l].Latest(); got != s {
		t.Fatalf("L's snapshot is at %d, want %d", got, s)
	}
	if err := logs[l].GetLog(p, &last); err == nil {
		t.Fatalf("L's log store still holds %d after its snapshot", p)
	}
	mu.Lock()
	missed := lostToF[l] != k
	mu.Unlock()
	if missed || snaps[l].opens.Load() != 0 {
		t.Fatalf("L's replication goroutine for F woke before L's snapshot (%v after the window opened)", time.Since(window))
	}
	t.Logf("L took its snapshot (%d, %d) %v after the window opened", s, termX, time.Since(window))

	// 6. L's goroutine wakes, misses entry p in its log and opens its snapshot; it sends it to F in term T (the bug)
	// or stops (the fix)
	waitFor(t, "L's replication goroutine for F to open L's snapshot", 5*time.Second, func() bool {
		return snaps[l].opens.Load() > 0
	})
	t.Logf("L's goroutine opened its snapshot %v after the window opened", time.Since(window))
	installed := false
	deadline := time.Now().Add(time.Second)
	for time.Now().Before(deadline) && !installed {
		for _, sn := range transports[l].sent() {
			if sn.target == f {
				installed = true
				if sn.req.Term != termL || sn.req.LastLogIndex != s || sn.req.LastLogTerm != termX {
					t.Fatalf("L's InstallSnapshot to F: term %d, last (%d, %d)", sn.req.Term, sn.req.LastLogIndex, sn.req.LastLogTerm)
				}
			}
		}
		time.Sleep(2 * time.Millisecond)
	}
	mu.Lock()
	if lostToF[l] != k {
		mu.Unlock()
		t.Fatalf("L's replication goroutine sent F an AppendEntries after the window")
	}
	mu.Unlock()
	if installed {
		waitFor(t, "F to install L's snapshot in T", 5*time.Second, func() bool {
			return snaps[f].Latest() == s && rs[f].AppliedIndex() == s && rs[f].CurrentTerm() == termL
		})
		t.Logf("L (term %d) sent F its snapshot (%d, %d) as a request of term %d; F (term %d) installed it; F's log store: %v",
			rs[l].CurrentTerm(), s, termX, termL, rs[f].CurrentTerm(), logStore(f, p, s))
	} else {
		t.Logf("L's replication goroutine for F opened L's snapshot and sent nothing (L's term is %d, the goroutine's %d)",
			rs[l].CurrentTerm(), termL)
	}

	// 7. the captured request {T, prev p, [L's no-op, l1, l2]} reaches F
	if rs[f].CurrentTerm() > termL {
		t.Fatalf("F left T before the captured request is delivered; %s", dump())
	}
	var resp raft.AppendEntriesResponse
	err := transports[l].Transport.AppendEntries(id(f), inproc.Addr(f), held, &resp) // the response is lost (F-L cut)
	var got raft.Log
	if e := logs[f].GetLog(p+3, &got); e != nil || got.Term != termL || string(got.Data) != "l2" {
		t.Fatalf("the captured request did not reach F (call: %v); F's log store: %v; %s", err, logStore(f, p, s), dump())
	}
	t.Logf("captured request delivered to F (term %d); F's log store: %v", rs[f].CurrentTerm(), logStore(f, p, s))

	// 8. heal (no losses): X brings F up to date
	for i := 1; i <= nNet; i++ {
		transports[i].setFilter(nil)
	}
	ln.partition([nNet + 1]int{})
	waitFor(t, "F to catch up with X", 15*time.Second, func() bool {
		return rs[f].CurrentTerm() == termX0 && rs[f].LastIndex() == rs[x].LastIndex() &&
			rs[f].AppliedIndex() == rs[x].LastIndex()
	})
	if rs[x].State() != raft.Leader || rs[x].CurrentTerm() != termX0 {
		t.Fatalf("X lost leadership; %s", dump())
	}
	t.Logf("F caught up with X; F's log store: %v", logStore(f, 1, rs[f].LastIndex()))

	// 9. X transfers leadership to F; F adds G, which catches up from F's log store
	var termF uint64
	for try := 0; ; try++ {
		if try == 5 {
			t.Fatalf("leadership transfer to F did not happen; %s", dump())
		}
		err := rs[x].LeadershipTransferToServer(id(f), inproc.Addr(f)).Error()
		ok := false
		dl := time.Now().Add(2 * time.Second)
		for time.Now().Before(dl) {
			if rs[f].State() == raft.Leader && rs[f].CurrentTerm() > termX0 {
				ok = true
				break
			}
			time.Sleep(2 * time.Millisecond)
		}
		if ok {
			termF = rs[f].CurrentTerm()
			break
		}
		t.Logf("leadership transfer to F: %v; retrying", err)
	}
	if err := rs[f].AddNonvoter(id(gID), inproc.Addr(gID), 0, 0).Error(); err != nil {
		t.Fatalf("F's AddNonvoter(G): %v", err)
	}
	target := rs[f].LastIndex()
	waitFor(t, "G to catch up with F", 10*time.Second, func() bool {
		return rs[gID].AppliedIndex() >= target && rs[gID].CurrentTerm() == termF
	})
	if rs[f].State() != raft.Leader || rs[f].CurrentTerm() != termF {
		t.Fatalf("F lost leadership; %s", dump())
	}
	t.Logf("F leads term %d; G caught up to %d", termF, target)

	// state-machine safety: no two servers apply (or restore) different commands at one index
	byIndex := map[uint64]event{}
	evs := rec.all()
	sort.SliceStable(evs, func(i, j int) bool { return evs[i].index < evs[j].index })
	violated := false
	for _, e := range evs {
		if prev, ok := byIndex[e.index]; ok {
			if prev.cmd != e.cmd {
				t.Errorf("state-machine safety violated: at index %d S%d %s %q but S%d %s %q", e.index,
					prev.server, verb(prev), prev.cmd, e.server, verb(e), e.cmd)
				violated = true
			}
		} else {
			byIndex[e.index] = e
		}
	}
	if violated {
		t.Logf("roles: X=S%d F=S%d L=S%d H=S%d I=S%d G=S%d; L's uncommitted no-op, l1, l2 at %d..%d (term %d); "+
			"c1..c%d at %d..%d (term %d) committed in T0 = %d; L's snapshot (%d, %d) sent to F in term %d; F leader "+
			"in term %d", x, f, l, h, i2, gID, p+1, p+3, termL, nC, p+1, s, termX, termX0, s, termX, termL, termF)
	}
}

func verb(e event) string {
	if e.restore {
		return "restored"
	}
	return "applied"
}
