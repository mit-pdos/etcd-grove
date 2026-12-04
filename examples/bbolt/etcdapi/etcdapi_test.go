package etcdapi

import (
	"bufio"
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/anishathalye/porcupine"
	"github.com/mit-pdos/etcd-grove/examples/lib/robust"
	bolt "go.etcd.io/bbolt"
)

// The tests run every machine's program as a process of the test binary itself: ETCDAPI_PROC set,
// the arguments ROLE ADDRESS DIR. Role "server" runs Server; role "check" runs Check's rounds
// (checkRound, as Check does: the same loop), printing a summary of each round's history (what the
// deployment test reads); the roles "broken-*" run a broken server (broken_test.go).
func TestMain(m *testing.M) {
	if os.Getenv("ETCDAPI_PROC") == "" {
		os.Exit(m.Run())
	}
	args := os.Args[1:]
	if len(args) != 3 {
		fmt.Fprintln(os.Stderr, "usage: ROLE ADDRESS DIR")
		os.Exit(2)
	}
	d := Deployment{Server: args[1], Dir: args[2]}
	switch args[0] {
	case "server":
		Server(d)
		fmt.Fprintln(os.Stderr, "Server returned")
		os.Exit(3)
	case "check":
		if !WellFormed(d) {
			os.Exit(3)
		}
		w := bufio.NewWriter(os.Stdout)
		r := round{start: state{}}
		for i := 0; ; i++ {
			var ops []porcupine.Operation
			r, ops = checkRound(d, r)
			fmt.Fprintf(w, "round %d: %s\n", i, summarize(ops))
			w.Flush()
		}
	default:
		if strings.HasPrefix(args[0], "broken-") {
			brokenServer(d, strings.TrimPrefix(args[0], "broken-"))
			os.Exit(3)
		}
	}
	os.Exit(2)
}

// summary counts what a round's history exercised.
type summary struct {
	txns, unknown  int
	commits        int // known commits of writable transactions with at least one operation
	sessionCommits int // of them, sessions (the writer's lock held across round trips)
	rollbacks      int // known writable transactions with an operation ended by Rollback
	shared         int // known shared read-only transactions of at least two operations
	overlaps       int // known read-only sessions whose interval holds a known commit's (open across it)
	overflow       int // known commits that wrote a value larger than a page
	bigReads       int // known reads of a value larger than a page
	noBucket       int // known results of an operation on a bucket that does not exist
	ranges         int // known ranges (Seek, Next) that visited an entry
	upTos          int // known scans from the first key that visited an entry
	hashes         int // known whole-database reads (opHash, the audits' included) that read a bucket
	snapshots      int // known snapshots that read a bucket
	bucketsMade    int // known commits that created a bucket
	bucketsDeleted int // known commits that deleted a bucket that existed
	defrags        int // known defragmentations
}

func (s summary) String() string {
	return fmt.Sprintf("txns %d unknown %d commits %d sessionCommits %d rollbacks %d shared %d overlaps %d overflow %d bigReads %d noBucket %d ranges %d upTos %d hashes %d snapshots %d bucketsMade %d bucketsDeleted %d defrags %d",
		s.txns, s.unknown, s.commits, s.sessionCommits, s.rollbacks, s.shared, s.overlaps, s.overflow, s.bigReads, s.noBucket, s.ranges, s.upTos, s.hashes, s.snapshots, s.bucketsMade, s.bucketsDeleted, s.defrags)
}

func (s *summary) fields() []*int {
	return []*int{&s.txns, &s.unknown, &s.commits, &s.sessionCommits, &s.rollbacks, &s.shared, &s.overlaps, &s.overflow, &s.bigReads, &s.noBucket, &s.ranges, &s.upTos, &s.hashes, &s.snapshots, &s.bucketsMade, &s.bucketsDeleted, &s.defrags}
}

func (s *summary) add(t summary) {
	a, b := s.fields(), t.fields()
	for i := range a {
		*a[i] += *b[i]
	}
}

// parseSummary reads a summary's String.
func parseSummary(line string) (summary, bool) {
	var s summary
	f := strings.Fields(line)
	ps := s.fields()
	if len(f) != 2*len(ps) {
		return s, false
	}
	for i, p := range ps {
		if _, err := fmt.Sscan(f[2*i+1], p); err != nil {
			return s, false
		}
	}
	return s, true
}

const pageSize = 4096

func committed(o porcupine.Operation) bool {
	in, out := o.Input.(Txn), o.Output.(Outcome)
	return out.Known && in.Writable && in.Commit && len(in.Ops) > 0
}

// summarize counts what the history ops exercised.
func summarize(ops []porcupine.Operation) summary {
	var s summary
	for _, o := range ops {
		in, out := o.Input.(Txn), o.Output.(Outcome)
		s.txns++
		if !out.Known {
			s.unknown++
			continue
		}
		if in.How == howDefrag {
			s.defrags++
		}
		if committed(o) {
			s.commits++
			if in.How == howSession {
				s.sessionCommits++
			}
			for i, op := range in.Ops {
				if op.Kind == opPut && len(op.Val) > pageSize {
					s.overflow++
				}
				if op.Kind == opCreateBucket {
					s.bucketsMade++
				}
				if op.Kind == opDeleteBucket && out.Results[i].Found {
					s.bucketsDeleted++
				}
			}
		}
		if in.Writable && !in.Commit && len(in.Ops) > 0 {
			s.rollbacks++
		}
		if in.How == howShared && len(in.Ops) > 1 {
			s.shared++
		}
		if !in.Writable && in.How == howSession {
			for _, p := range ops {
				if committed(p) && o.Call < p.Call && p.Return < o.Return {
					s.overlaps++
					break
				}
			}
		}
		for i, r := range out.Results {
			if r.Code == codeNoBucket {
				s.noBucket++
			}
			if r.Found && len(r.Val) > pageSize {
				s.bigReads++
			}
			switch in.Ops[i].Kind {
			case opRange:
				if len(r.Pairs) > 0 {
					s.ranges++
				}
			case opUpTo:
				if len(r.Pairs) > 0 {
					s.upTos++
				}
			case opHash:
				if len(r.Dump) > 0 {
					s.hashes++
				}
			case opSnapshot:
				if len(r.Dump) > 0 {
					s.snapshots++
				}
			}
		}
	}
	return s
}

// TestWellFormed checks which deployments WellFormed accepts.
func TestWellFormed(t *testing.T) {
	for _, d := range []Deployment{{Server: "10.0.0.1:7001", Dir: "/var/lib/etcdapi"}, {Server: "127.0.0.1:2000"}} {
		if !WellFormed(d) {
			t.Errorf("%+v rejected", d)
		}
	}
	for _, d := range []Deployment{{Server: "localhost:7001"}, {Server: "10.0.0.1:40000"}, {Server: ""}} {
		if WellFormed(d) {
			t.Errorf("%+v accepted", d)
		}
	}
}

// runSession runs txn as the server runs a session: Begin, each operation, the end.
func runSession(t *testing.T, s *server, txn Txn) []Result {
	tx, err := s.db.Begin(txn.Writable)
	if err != nil {
		t.Fatal(err)
	}
	var rs []Result
	for _, op := range txn.Ops {
		rs = append(rs, s.runOp(tx, txn.Writable, op))
	}
	if end(tx, txn.Writable && txn.Commit) != codeOK {
		t.Fatal("a session's end failed")
	}
	return rs
}

// TestModel checks the model against bbolt itself, in this process, with no network: random
// requests of the checker's generator, one after the other (as a linearization orders them), each
// transaction run by the server's own functions on a bbolt database opened with etcd's options and by
// runTxn on the model's, with the same results, and databases that stay equal (a read of the whole
// database, as the audit's, after every request, which stateOf rebuilds: what a round's audit relies
// on); defragmentations among them change nothing. So a deployment's panic is a failure of strict
// serializability or durability, not a gap between the model and bbolt's API.
func TestModel(t *testing.T) {
	dir := t.TempDir()
	db, err := bolt.Open(filepath.Join(dir, "db"), 0o600, etcdOptions())
	if err != nil {
		t.Fatal(err)
	}
	s := &server{dir: dir, db: db}
	defer func() { s.db.Close() }()
	model := state{}
	kinds := map[byte]int{}
	codes := map[byte]int{}
	hows := map[byte]int{}
	defrags := 0
	for n := 0; n < 3000; n++ {
		how := byte(rand.Intn(5))
		if how == 4 {
			if s.defrag(uint64(rand.Intn(defragLimitMax+1))) != codeOK {
				t.Fatal("defrag failed")
			}
			defrags++
		} else {
			txn := Txn{Writable: rand.Intn(2) == 0, How: how}
			if how == howView || how == howShared {
				txn.Writable = false
			}
			txn.Commit = txn.Writable && rand.Intn(2) == 0
			for k := rand.Intn(6); k > 0; k-- {
				txn.Ops = append(txn.Ops, randomOp(txn.Writable))
			}
			var rs []Result
			code := codeOK
			switch how {
			case howOneShot:
				code, rs = s.oneShot(txn.Writable, txn.Commit, txn.Ops)
			case howView:
				code, rs = s.view(txn.Ops)
			case howShared:
				code, rs = s.shared(txn.Ops)
			default:
				rs = runSession(t, s, txn)
			}
			next, want := runTxn(model, txn)
			if code != codeOK || !sameResults(want, rs) {
				t.Fatalf("transaction %d %+v: bbolt %+v code %d, model %+v", n, txn, rs, code, want)
			}
			model = next
			hows[how]++
			for i, op := range txn.Ops {
				kinds[op.Kind]++
				codes[rs[i].Code]++
			}
		}
		code, rs := s.view([]Op{{Kind: opHash}})
		if code != codeOK || !sameDump(rs[0].Dump, dump(model)) {
			t.Fatalf("after request %d the databases differ", n)
		}
		if !sameState(stateOf(dump(model)), model) {
			t.Fatalf("after request %d the model's dump does not rebuild it", n)
		}
	}
	t.Logf("transactions by kind %v, operations by kind %v, results by code %v, %d defragmentations", hows, kinds, codes, defrags)
	for k := opGet; k <= opDeleteBucket; k++ {
		if kinds[k] == 0 {
			t.Errorf("no operation of kind %d", k)
		}
	}
	for _, c := range []byte{codeOK, codeNoBucket} {
		if codes[c] == 0 {
			t.Errorf("no result of code %d", c)
		}
	}
	if defrags == 0 {
		t.Error("no defragmentation")
	}
}

// window is how long a deployment runs: Check never returns (it runs rounds forever), so the test
// runs it for this long and then stops it.
func window() time.Duration {
	if testing.Short() {
		return 15 * time.Second
	}
	return 40 * time.Second
}

// deploy runs the deployment for real, for the window, with the server's machine running role
// ("server", or a broken one): the server on a machine of its own, crashed at random (SIGKILL, then
// its files synced, or, where dm-flakey disks can be made, at random a power loss of its disk) and
// restarted; the checker on another, its rounds' summaries in its log; in the namespace mode,
// network faults (partitions, delays, losses) between them. It returns the run's first failure (a
// machine's program exiting by itself), the summaries' total and their number, and the crash mode.
func deploy(t *testing.T, role string) (error, summary, int, *robust.Run, string) {
	n, err := robust.NewNetworkOrLocal(robust.NetnsAvailable() == nil, "eap")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(n.Close)
	srvM, err := n.AddMachine("server")
	if err != nil {
		t.Fatal(err)
	}
	cliM, err := n.AddMachine("client")
	if err != nil {
		t.Fatal(err)
	}
	addr := srvM.IP + ":7001"
	if !n.Namespaces() {
		addr = fmt.Sprintf("%s:%d", srvM.IP, 2000+rand.Intn(30000))
	}
	crash := robust.CrashKill
	if n.Namespaces() && robust.PowerAvailable() == nil {
		crash = robust.CrashMixed
	}
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	work := t.TempDir()
	cfg := robust.Config{Crash: crash, CrashPause: 2 * time.Second, Downtime: 300 * time.Millisecond,
		Netns: n.Namespaces(), NetPause: 3 * time.Second, NetHold: 500 * time.Millisecond}
	r, err := robust.NewRun(cfg, robust.Command{Path: exe, Env: []string{"ETCDAPI_PROC=1"}}, n, work)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(r.Stop)
	// the checker first: never crashed; it must not exit (Check never returns), and it waits for the
	// server (its dials are tried again). Started before the server's disk is made and mounted
	// (notes/robustness.md, "Power losses and the machines' mount namespaces").
	logPath := filepath.Join(work, "check.log")
	if k := os.Getenv("ETCDAPI_KEEP_LOG"); k != "" {
		logPath = k
	}
	lf, err := os.Create(logPath)
	if err != nil {
		t.Fatal(err)
	}
	defer lf.Close()
	cli, err := cliM.Start(exe, []string{"check", addr, ""}, []string{"ETCDAPI_PROC=1"}, lf, func(err error) {
		r.Fail(fmt.Errorf("the checker exited (%v); its log:\n%s", err, robust.Tail(logPath, 30)))
	})
	if err != nil {
		t.Fatal(err)
	}
	g := r.NewGroup()
	srv, err := g.Add("server", srvM)
	if err != nil {
		t.Fatal(err)
	}
	srv.Args = []string{role, addr, srv.Dir}
	if err := g.Start(); err != nil {
		t.Fatal(err)
	}
	stop := make(chan struct{})
	faults := make(chan struct{})
	go func() {
		r.RunFaults([]*robust.Machine{srvM, cliM}, stop)
		close(faults)
	}()
	select {
	case <-time.After(window()):
	case <-r.Failed():
	}
	close(stop)
	<-faults
	failure := r.Err()
	cli.Kill()

	var total summary
	rounds := 0
	f, err := os.Open(logPath)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 1<<20), 1<<20)
	for sc.Scan() {
		line := sc.Text()
		if i := strings.Index(line, ": "); strings.HasPrefix(line, "round ") && i > 0 {
			if s, ok := parseSummary(line[i+2:]); ok {
				total.add(s)
				rounds++
			}
		}
	}
	return failure, total, rounds, r, fmt.Sprintf("crash mode %s, namespaces %v", crash, n.Namespaces())
}

// TestDeployment runs the deployment (deploy) with the real server, for the window (non-vacuity of
// the top-level theorem). It passes if no machine's program exits by itself (a panic, which the
// theorem excludes) and the run exercised what the checker is for: commits, of sessions too;
// rollbacks; shared read-only transactions; a read-only session open across a commit; values on
// overflow pages, written and read back; ranges, scans from the first key, whole-database reads and
// snapshots that read data; buckets created and deleted; defragmentations; an unknown outcome; the server's crashes and
// restarts while the checker ran.
func TestDeployment(t *testing.T) {
	if robust.RerunTest(t, "TestDeployment", "10m", testing.Short(), keepLogEnv()) {
		return
	}
	failure, total, rounds, r, mode := deploy(t, "server")
	if failure != nil {
		t.Fatal(failure)
	}
	t.Logf("%s: %s; %s; %d rounds checked: %s", mode, r.Stats.String(), r.NetStats(), rounds, total)
	restarts := r.Stats.Restarts.Load()
	for _, c := range []struct {
		what string
		ok   bool
	}{
		{"a round checked", rounds > 0},
		{"a known commit", total.commits > 0},
		{"a session's commit", total.sessionCommits > 0},
		{"a rollback", total.rollbacks > 0},
		{"a shared read-only transaction", total.shared > 0},
		{"a read-only transaction open across a commit", total.overlaps > 0},
		{"a committed value on overflow pages", total.overflow > 0},
		{"a read of a value on overflow pages", total.bigReads > 0},
		{"an operation on a missing bucket", total.noBucket > 0},
		{"a range visiting an entry", total.ranges > 0},
		{"a scan from the first key visiting an entry", total.upTos > 0},
		{"a whole-database read of a bucket", total.hashes > 0},
		{"a snapshot of a bucket", total.snapshots > 0},
		{"a bucket created", total.bucketsMade > 0},
		{"a bucket deleted", total.bucketsDeleted > 0},
		{"a defragmentation", total.defrags > 0},
		{"an unknown outcome", total.unknown > 0},
		{"a crash and restart of the server", restarts > 0},
	} {
		if !c.ok {
			t.Errorf("the run had no %s", c.what)
		}
	}
}

// keepLogEnv passes ETCDAPI_KEEP_LOG (a path the checker's log is written to, kept after the test)
// to a test RerunTest runs again.
func keepLogEnv() []string {
	if k := os.Getenv("ETCDAPI_KEEP_LOG"); k != "" {
		return []string{"ETCDAPI_KEEP_LOG=" + k}
	}
	return nil
}
