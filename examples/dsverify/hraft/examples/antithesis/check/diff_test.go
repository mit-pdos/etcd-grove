package check_test

// The differential test: Check against TLC (streamcheck.py), on the verdicts the scripts of
// testdata/ recorded (testdata/README.md): Antithesis's recorded streams and the cases of their
// scripts/mutate.py (verdicts.txt), random perturbations of the recorded streams
// (verdicts-fuzz.txt), hand-built streams for the guards nothing else reaches
// (verdicts-targeted.txt). The verdict's kind, event index and violated properties must be TLC's
// (for TLC's ERROR, the kind only). Where the scripts also recorded TLC's distinct states, maximum
// outdegree and notes (extras*.txt), the checker must take as many steps (1 + events + GC steps:
// TLC's frontier stays at one state per event), the outdegree must be 1, and its notes must be
// TLC's. EXTRA_VERDICTS=<file> checks another verdicts file of the same format (paths relative to
// it; an extras file beside it named extras<suffix> is read too), e.g. streams of our harness.

import (
	"bufio"
	"compress/gzip"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"testing"

	"github.com/hashicorp/raft/examples/antithesis/check"
	"github.com/hashicorp/raft/examples/antithesis/check/ndjson"
)

type fixture struct {
	source, file, cfg string
	at                int
	tlc               string // streamcheck.py's line
}

func readVerdicts(t *testing.T, path string, optional bool) []fixture {
	f, err := os.Open(path)
	if os.IsNotExist(err) && optional {
		return nil
	}
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	var out []fixture
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 1<<20), 1<<20)
	for sc.Scan() {
		fs := strings.SplitN(sc.Text(), " ", 5)
		if len(fs) < 5 {
			continue
		}
		at, _ := strconv.Atoi(fs[3])
		out = append(out, fixture{source: fs[0], file: filepath.Join(filepath.Dir(path), fs[1]), cfg: fs[2], at: at, tlc: fs[4]})
	}
	return out
}

// extra is a line of extras*.txt: TLC's distinct states, maximum outdegree and notes.
type extra struct {
	distinct, outdeg, at string
	notes                []string // "i:name"
}

func readExtras(t *testing.T, path string, into map[string]extra) {
	f, err := os.Open(path)
	if os.IsNotExist(err) {
		return
	}
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 1<<20), 1<<24)
	for sc.Scan() {
		fs := strings.Fields(sc.Text())
		if len(fs) < 2 {
			continue
		}
		var x extra
		for _, kv := range fs[1:] {
			k, v, _ := strings.Cut(kv, "=")
			switch k {
			case "distinct":
				x.distinct = v
			case "outdeg":
				x.outdeg = v
			case "at":
				x.at = v
			case "notes":
				if v != "" {
					x.notes = strings.Split(v, ",")
				}
			}
		}
		into[filepath.Join(filepath.Dir(path), fs[0])] = x
	}
}

// readLines reads a stream's non-blank lines (gzipped if .gz).
func readLines(path string) ([]string, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	var r io.Reader = f
	if strings.HasSuffix(path, ".gz") {
		z, err := gzip.NewReader(f)
		if err != nil {
			return nil, err
		}
		r = z
	}
	var out []string
	sc := bufio.NewScanner(r)
	sc.Buffer(make([]byte, 1<<20), 1<<28)
	for sc.Scan() {
		if strings.TrimSpace(sc.Text()) != "" {
			out = append(out, sc.Text())
		}
	}
	return out, sc.Err()
}

var (
	srcMu    sync.Mutex
	srcLines = map[string][]string{}
)

// patch is a fuzz fixture (gen-fuzz.py): the stream (src[:A] + Mid + src[B:C])[:N].
type patch struct {
	Src     string
	A, B, C int
	Mid     []string
	N       int
}

// streamLines is a fixture's lines: a stream file, or a patch of a recorded one (.json).
func streamLines(path string) ([]string, error) {
	if !strings.HasSuffix(path, ".json") {
		return readLines(path)
	}
	text, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var p patch
	if err := json.Unmarshal(text, &p); err != nil {
		return nil, err
	}
	src := filepath.Join(filepath.Dir(filepath.Dir(path)), p.Src)
	srcMu.Lock()
	o, ok := srcLines[src]
	srcMu.Unlock()
	if !ok {
		if o, err = readLines(src); err != nil {
			return nil, err
		}
		srcMu.Lock()
		srcLines[src] = o
		srcMu.Unlock()
	}
	if p.A > len(o) || p.B > p.C || p.C > len(o) {
		return nil, fmt.Errorf("%s: patch outside %s", path, src)
	}
	var out []string
	out = append(out, o[:p.A]...)
	out = append(out, p.Mid...)
	out = append(out, o[p.B:p.C]...)
	if p.N < len(out) {
		out = out[:p.N]
	}
	return out, nil
}

func parseStream(path string) ([]*check.Event, error) {
	lines, err := streamLines(path)
	if err != nil {
		return nil, err
	}
	var evs []*check.Event
	for k, l := range lines {
		ev, err := ndjson.Parse([]byte(l))
		if err != nil {
			return nil, fmt.Errorf("%s line %d: %v", path, k+1, err)
		}
		evs = append(evs, ev)
	}
	return evs, nil
}

func readStream(t testing.TB, path string) []*check.Event {
	evs, err := parseStream(path)
	if err != nil {
		t.Fatal(err)
	}
	return evs
}

// agrees: the same kind of verdict at the same event, and for a violation the same properties.
func agrees(v check.Verdict, tlc string) bool {
	fs := strings.Fields(tlc)
	if len(fs) == 0 {
		return false
	}
	switch fs[0] {
	case "ACCEPTED", "REJECTED":
		k, _ := strconv.Atoi(fs[1])
		want := check.Accepted
		if fs[0] == "REJECTED" {
			want = check.Rejected
		}
		return v.Kind == want && v.K == k
	case "VIOLATED":
		if len(fs) < 3 {
			return false
		}
		k, _ := strconv.Atoi(fs[1])
		names := strings.Split(fs[2], ",")
		got := append([]string(nil), v.Names...)
		sort.Strings(names)
		sort.Strings(got)
		return v.Kind == check.Violated && v.K == k && strings.Join(names, ",") == strings.Join(got, ",")
	case "ERROR":
		return v.Kind == check.Error
	}
	return false
}

// steps is the number of states TLC finds for the checker's run: the initial state, one per event
// taken (and the violating one), one per GC step.
func steps(c *check.Checker, v check.Verdict) int {
	switch v.Kind {
	case check.Accepted:
		return 1 + v.K + c.GCs
	case check.Rejected:
		return 1 + v.K - 1 + c.GCs
	}
	return 1 + v.K + c.GCs
}

// result is one fixture's outcome: its problems (none if it agrees fully).
type result struct {
	agree, extra bool
	errs         []string
}

func runOne(f fixture, extras map[string]extra) result {
	var r result
	cfg := check.ConfigByName(f.cfg)
	if cfg == nil {
		r.errs = append(r.errs, fmt.Sprintf("%s: unknown configuration %s", f.file, f.cfg))
		return r
	}
	evs, err := parseStream(f.file)
	if err != nil {
		r.errs = append(r.errs, err.Error())
		return r
	}
	c := check.NewChecker(cfg)
	c.KeepNotes = true
	v, c := check.CheckWith(c, evs)
	name := filepath.Base(f.file)
	if !agrees(v, f.tlc) {
		tlc := f.tlc
		if len(tlc) > 160 {
			tlc = tlc[:160]
		}
		r.errs = append(r.errs, fmt.Sprintf("%s (%s): Go %v, TLC %s", name, f.cfg, v, tlc))
		return r
	}
	r.agree = true
	if f.source == "mutation" && v.Kind != check.Accepted && v.K < f.at {
		r.errs = append(r.errs, fmt.Sprintf("%s: stopped at %d, before the mutated event %d", f.file, v.K, f.at))
	}
	x, ok := extras[f.file]
	if ok && v.Kind == check.Error && x.at != "" && x.at != "-" && x.at != strconv.Itoa(v.K) {
		r.errs = append(r.errs, fmt.Sprintf("%s: TLC's error at event %s, the checker's at %d (%s)", name, x.at, v.K, v.Err))
	}
	if !ok || v.Kind == check.Error {
		return r
	}
	r.extra = true
	if x.distinct != "-" && x.distinct != strconv.Itoa(steps(c, v)) {
		r.errs = append(r.errs, fmt.Sprintf("%s: TLC found %s distinct states, the checker %d", name, x.distinct, steps(c, v)))
	}
	if x.outdeg != "-" && x.outdeg != "1" && !(x.outdeg == "0" && steps(c, v) == 1) {
		r.errs = append(r.errs, fmt.Sprintf("%s: TLC's maximum outdegree is %s", name, x.outdeg))
	}
	var got []string
	for _, n := range c.Notes {
		got = append(got, strconv.Itoa(n.I)+":"+n.Name)
	}
	want := append([]string(nil), x.notes...)
	sort.Strings(got)
	sort.Strings(want)
	if strings.Join(got, ",") != strings.Join(want, ",") {
		r.errs = append(r.errs, fmt.Sprintf("%s: notes differ:\n  Go  %.300v\n  TLC %.300v", name, got, want))
	}
	return r
}

func runFixtures(t *testing.T, fx []fixture, extras map[string]extra) {
	results := make([]result, len(fx))
	var wg sync.WaitGroup
	next := make(chan int)
	for w := 0; w < runtime.GOMAXPROCS(0); w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := range next {
				results[i] = runOne(fx[i], extras)
			}
		}()
	}
	for i := range fx {
		next <- i
	}
	close(next)
	wg.Wait()
	type tally struct{ agree, disagree, extra int }
	counts := map[string]*tally{}
	for i, f := range fx {
		if counts[f.source] == nil {
			counts[f.source] = &tally{}
		}
		r := results[i]
		if r.agree {
			counts[f.source].agree++
		} else {
			counts[f.source].disagree++
		}
		if r.extra {
			counts[f.source].extra++
		}
		for _, e := range r.errs {
			t.Error(e)
		}
	}
	var srcs []string
	for s := range counts {
		srcs = append(srcs, s)
	}
	sort.Strings(srcs)
	for _, s := range srcs {
		t.Logf("%-9s agree %4d  disagree %d  (states and notes compared on %d)", s, counts[s].agree,
			counts[s].disagree, counts[s].extra)
	}
}

func TestDifferential(t *testing.T) {
	fx := readVerdicts(t, "testdata/verdicts.txt", false)
	fx = append(fx, readVerdicts(t, "testdata/verdicts-fuzz.txt", true)...)
	// DIFF_NO_TARGETED=1: the recorded, mutated and perturbed streams only (self-mutate.py).
	if os.Getenv("DIFF_NO_TARGETED") == "" {
		fx = append(fx, readVerdicts(t, "testdata/verdicts-targeted.txt", true)...)
	}
	extras := map[string]extra{}
	readExtras(t, "testdata/extras.txt", extras)
	readExtras(t, "testdata/extras-fuzz.txt", extras)
	readExtras(t, "testdata/extras-targeted.txt", extras)
	runFixtures(t, fx, extras)
}

func TestDifferentialExtra(t *testing.T) {
	p := os.Getenv("EXTRA_VERDICTS")
	if p == "" {
		t.Skip("EXTRA_VERDICTS not set")
	}
	extras := map[string]extra{}
	base := filepath.Base(p)
	if strings.HasPrefix(base, "verdicts") {
		readExtras(t, filepath.Join(filepath.Dir(p), "extras"+strings.TrimPrefix(base, "verdicts")), extras)
	}
	runFixtures(t, readVerdicts(t, p, false), extras)
}

// TestConfigs checks ConfigByName against ParseCfg on the vendored .cfg files, where present.
func TestConfigs(t *testing.T) {
	dir := "../../../../../../third_party/hashicorp-raft-formalized/spec"
	for _, name := range []string{"RaftBinding.cfg", "RaftBinding5.cfg", "RaftBindingNoPV.cfg", "RaftBindingNoPV5.cfg"} {
		text, err := os.ReadFile(filepath.Join(dir, name))
		if os.IsNotExist(err) {
			t.Skipf("%s not vendored yet", dir)
		}
		if err != nil {
			t.Fatal(err)
		}
		got, err := check.ParseCfg(string(text))
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		want := check.ConfigByName(name)
		if !got.Server.Equal(want.Server) || got.Nil != want.Nil || got.PreVote != want.PreVote || got.Snapshots != want.Snapshots {
			t.Errorf("%s: parsed %+v, ConfigByName %+v", name, got, want)
		}
	}
}
