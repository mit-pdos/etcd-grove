package netscw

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

// The tests run every machine's program as a process of the test binary itself: NETSCW_PROC set,
// the arguments ROLE ADDRESS DIR. Role "server" runs Server; role "check" runs Check's rounds
// (checkRound, as Check does: the same loop), printing a summary of each round's history (what the deployment
// test reads); the roles "broken-*" run a broken server (broken_test.go).
func TestMain(m *testing.M) {
	if os.Getenv("NETSCW_PROC") == "" {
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
		r := round{start: emptyTree()}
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
	txns, unknown   int
	commits         int // known commits of writable transactions with at least one operation
	sessionCommits  int // of them, sessions (the writer's lock held across round trips)
	rollbacks       int // known sessions ended by Rollback
	roCommits       int // known read-only sessions ended by Commit (bbolt refuses it)
	overlaps        int // known read-only sessions whose interval holds a known commit's (open across it)
	overflow        int // known commits that wrote a value larger than a page
	bigReads        int // known reads of a value larger than a page
	opErrors        int // known results with an error code
	scans, nonempty int // known scans, and those that visited an entry
}

func (s summary) String() string {
	return fmt.Sprintf("txns %d unknown %d commits %d sessionCommits %d rollbacks %d roCommits %d overlaps %d overflow %d bigReads %d opErrors %d scans %d nonempty %d",
		s.txns, s.unknown, s.commits, s.sessionCommits, s.rollbacks, s.roCommits, s.overlaps, s.overflow, s.bigReads, s.opErrors, s.scans, s.nonempty)
}

func (s *summary) add(t summary) {
	s.txns += t.txns
	s.unknown += t.unknown
	s.commits += t.commits
	s.sessionCommits += t.sessionCommits
	s.rollbacks += t.rollbacks
	s.roCommits += t.roCommits
	s.overlaps += t.overlaps
	s.overflow += t.overflow
	s.bigReads += t.bigReads
	s.opErrors += t.opErrors
	s.scans += t.scans
	s.nonempty += t.nonempty
}

// parseSummary reads a summary's String.
func parseSummary(line string) (summary, bool) {
	var s summary
	_, err := fmt.Sscanf(line, "txns %d unknown %d commits %d sessionCommits %d rollbacks %d roCommits %d overlaps %d overflow %d bigReads %d opErrors %d scans %d nonempty %d",
		&s.txns, &s.unknown, &s.commits, &s.sessionCommits, &s.rollbacks, &s.roCommits, &s.overlaps, &s.overflow, &s.bigReads, &s.opErrors, &s.scans, &s.nonempty)
	return s, err == nil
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
		if committed(o) {
			s.commits++
			if in.Session {
				s.sessionCommits++
			}
			for _, op := range in.Ops {
				if (op.Kind == opPut || op.Kind == opCondPut) && len(op.Val) > pageSize {
					s.overflow++
					break
				}
			}
		}
		if !in.Commit && len(in.Ops) > 0 {
			s.rollbacks++
		}
		if !in.Writable && in.Commit {
			s.roCommits++
		}
		if !in.Writable && in.Session {
			for _, p := range ops {
				if committed(p) && o.Call < p.Call && p.Return < o.Return {
					s.overlaps++
					break
				}
			}
		}
		for i, r := range out.Results {
			if r.Code != codeOK {
				s.opErrors++
			}
			if r.Found && len(r.Val) > pageSize {
				s.bigReads++
			}
			if in.Ops[i].Kind == opScan {
				s.scans++
				if len(r.Pairs) > 0 {
					s.nonempty++
				}
			}
		}
	}
	return s
}

// TestWellFormed checks which deployments WellFormed accepts.
func TestWellFormed(t *testing.T) {
	for _, d := range []Deployment{{Server: "10.0.0.1:7001", Dir: "/var/lib/netscw"}, {Server: "127.0.0.1:2000"}} {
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

// TestModel checks the model against bbolt itself, in this process, with no network: random
// transactions of the checker's generator, one after the other (as a linearization orders them),
// each run on a bbolt database and by runTxn on the model's, with the same results and ends, and
// databases that stay equal (a read of the whole database after every transaction, which a dump
// rebuilds: what a round's audit relies on). So a
// deployment's panic is a failure of strict serializability or durability, not a gap between the
// model and bbolt's API.
func TestModel(t *testing.T) {
	db, err := bolt.Open(filepath.Join(t.TempDir(), "db"), 0o600, nil)
	if err != nil {
		t.Fatal(err)
	}
	defer db.Close()
	model := emptyTree()
	var seen []string
	kinds := map[byte]int{}
	errs := map[byte]int{}
	for n := 0; n < 3000; n++ {
		txn := Txn{Writable: rand.Intn(2) == 0, Commit: rand.Intn(2) == 0}
		for k := rand.Intn(6); k > 0; k-- {
			txn.Ops = append(txn.Ops, randomOp(seen))
		}
		tx, err := db.Begin(txn.Writable)
		if err != nil {
			t.Fatal(err)
		}
		var rs []Result
		for _, op := range txn.Ops {
			r := runOp(tx, op)
			rs = append(rs, r)
			remember(&seen, r)
			kinds[op.Kind]++
			errs[r.Code]++
		}
		var end byte
		if txn.Commit {
			end = code(tx.Commit())
			if end != codeOK {
				tx.Rollback()
			}
		} else {
			end = code(tx.Rollback())
		}
		next, want, wantEnd := runTxn(model, txn)
		if !allowedResults(txn.Ops, want, rs) || end != wantEnd {
			t.Fatalf("transaction %d %+v: bbolt %+v end %d, model %+v end %d", n, txn, rs, end, want, wantEnd)
		}
		model = next
		if got := dbTree(t, db); !sameTree(got, model) {
			t.Fatalf("after transaction %d the databases differ", n)
		}
		if !sameTree(treeOf(dump(model, nil)), model) {
			t.Fatalf("after transaction %d the model's dump does not rebuild it", n)
		}
	}
	t.Logf("operations by kind %v, results by code %v", kinds, errs)
	for k := byte(0); k <= opDump; k++ {
		if kinds[k] == 0 {
			t.Errorf("no operation of kind %d", k)
		}
	}
	for _, c := range []byte{codeOK, codeNoBucket, codeTxNotWritable, codeKeyRequired, codeIncompatibleValue,
		codeBucketExists, codeBucketNotFound, codeBucketNameRequired} {
		if errs[c] == 0 {
			t.Errorf("no result of code %d", c)
		}
	}
}

// dbTree is db's whole contents, as a model tree.
func dbTree(t *testing.T, db *bolt.DB) *tree {
	root := emptyTree()
	var walk func(b *bolt.Bucket, into *tree)
	walk = func(b *bolt.Bucket, into *tree) {
		b.ForEach(func(k, v []byte) error {
			if v == nil {
				kid := emptyTree()
				walk(b.Bucket(k), kid)
				into.kids[string(k)] = kid
			} else {
				into.vals[string(k)] = string(v)
			}
			return nil
		})
	}
	err := db.View(func(tx *bolt.Tx) error {
		return tx.ForEach(func(name []byte, b *bolt.Bucket) error {
			kid := emptyTree()
			walk(b, kid)
			root.kids[string(name)] = kid
			return nil
		})
	})
	if err != nil {
		t.Fatal(err)
	}
	return root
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
// ("server", or a broken one): the server on a machine of its own, crashed at random (SIGKILL, then its
// files synced, or, where dm-flakey disks can be made, at random a power loss of its disk) and
// restarted; the checker on another, its rounds' summaries in its log; in the namespace mode, network
// faults (partitions, delays, losses) between them. It returns the run's first failure (a machine's
// program exiting by itself), the summaries' total and their number, and the crash mode.
func deploy(t *testing.T, role string) (error, summary, int, *robust.Run, string) {
	n, err := robust.NewNetworkOrLocal(robust.NetnsAvailable() == nil, "nsw")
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
	r, err := robust.NewRun(cfg, robust.Command{Path: exe, Env: []string{"NETSCW_PROC=1"}}, n, work)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(r.Stop)
	// the checker first: never crashed; it must not exit (Check never returns), and it waits for the
	// server (its dials are tried again). Started before the server's disk is made and mounted: a
	// process started by ip netns exec gets a copy of the mounts there are then (the work directory's
	// mount is private, so a later umount does not reach the copy), and its copy of the disk's mount
	// would keep the file system, and its page cache, through a power loss
	// (notes/robustness.md, "Power losses and the machines' mount namespaces").
	logPath := filepath.Join(work, "check.log")
	if k := os.Getenv("NETSCW_KEEP_LOG"); k != "" {
		logPath = k
	}
	lf, err := os.Create(logPath)
	if err != nil {
		t.Fatal(err)
	}
	defer lf.Close()
	cli, err := cliM.Start(exe, []string{"check", addr, ""}, []string{"NETSCW_PROC=1"}, lf, func(err error) {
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
// rollbacks; a read-only session's refused commit; a read-only session open across a commit; values on
// overflow pages, written and read back; operations' errors; scans; an unknown outcome; the server's
// crashes and restarts while the checker ran.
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
		{"a read-only session's refused commit", total.roCommits > 0},
		{"a read-only transaction open across a commit", total.overlaps > 0},
		{"a committed value on overflow pages", total.overflow > 0},
		{"a read of a value on overflow pages", total.bigReads > 0},
		{"an operation's error", total.opErrors > 0},
		{"a scan visiting an entry", total.nonempty > 0},
		{"an unknown outcome", total.unknown > 0},
		{"a crash and restart of the server", restarts > 0},
	} {
		if !c.ok {
			t.Errorf("the run had no %s", c.what)
		}
	}
}

// keepLogEnv passes NETSCW_KEEP_LOG (a path the checker's log is written to, kept after the test)
// to a test RerunTest runs again.
func keepLogEnv() []string {
	if k := os.Getenv("NETSCW_KEEP_LOG"); k != "" {
		return []string{"NETSCW_KEEP_LOG=" + k}
	}
	return nil
}
