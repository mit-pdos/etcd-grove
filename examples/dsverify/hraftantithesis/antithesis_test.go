// Package hraftantithesis runs the traced hraft deployment (examples/dsverify/hraft/examples/
// antithesis; issue #68, stage H0) the way hraftrobust's crash runs do: every machine a network
// namespace (examples/lib/robust: machine k at 10.77.k.1), servers 1..N (each a restartable in a
// group of its own, killed at random and restarted on its directory: robust.CrashKill only),
// clients, the collector (which never crashes and which the network faults never touch: the
// reports are the observation, not the system), then the orchestrator; the network faults of the
// router over the servers, the clients and the orchestrator, from the start.
//
// A run fails if a machine panics (the orchestrator's porcupine check; the collector's checker,
// once plugged in; a server) or the orchestrator is not done by the deadline. Each run's stream
// (the collector's file) is saved gzipped as ANT_STREAMS/<run>.ndjson.gz (default
// /shared/tmp/i68/streams), with <run>.config naming its TLC configuration (Antithesis's
// spec/RaftBinding{,NoPV}{,5}.cfg) and a line in ANT_STREAMS/INDEX.tsv.
//
// Environment: ANT_RUN=1 to run; ANT_ROUNDS (default 2); ANT_SERVERS (3, 5, or "mix": 3 and 5 in
// turn, the default); ANT_PREVOTE (1, 0, or "mix", the default: on and off in turn, out of step
// with the sizes); ANT_CLIENTS (default 3); ANT_OPS (operations per client, default 20);
// ANT_CRASH_MS (mean time between a server's crashes, default 4000; 0: none), ANT_DOWN_MS
// (default 1500); ANT_PAUSE_MS, ANT_HOLD_MS (network faults, default 1500 and 1000; ANT_PAUSE_MS=0:
// none); ANT_DEADLINE_S (default 300); and the machines' own (machine/main.go: ANT_HB_MS,
// ANT_COMMIT_MS, ANT_WARM_MS, ANT_ADMIN_MS). ANT_TAG prefixes the run names.
package hraftantithesis

import (
	"compress/gzip"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/lib/robust"
)

// build builds the machine binary into dir.
func build(t *testing.T, dir string) string {
	kit, err := filepath.Abs("../hraft")
	if err != nil {
		t.Fatal(err)
	}
	bin := filepath.Join(dir, "machine")
	cmd := exec.Command("go", "build", "-tags", "antithesismachine,covmachine", "-o", bin, "./examples/antithesis/machine")
	cmd.Dir = kit
	cmd.Env = append(os.Environ(), "GOWORK=off", "CGO_ENABLED=0")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("building the machine: %v\n%s", err, out)
	}
	return bin
}

func envInt(name string, def int) int {
	if v, err := strconv.Atoi(os.Getenv(name)); err == nil && v >= 0 {
		return v
	}
	return def
}

func ms(name string, def int) time.Duration {
	return time.Duration(envInt(name, def)) * time.Millisecond
}

func env(name, def string) string {
	if v := os.Getenv(name); v != "" {
		return v
	}
	return def
}

// shape is round i's number of servers and pre-vote setting.
func shape(i int) (int, bool) {
	n := 3
	switch s := env("ANT_SERVERS", "mix"); s {
	case "mix":
		if i%2 == 1 {
			n = 5
		}
	default:
		n, _ = strconv.Atoi(s)
	}
	pv := true
	switch env("ANT_PREVOTE", "mix") {
	case "mix":
		pv = (i/2)%2 == 0
	case "0":
		pv = false
	}
	return n, pv
}

func configName(n int, pv bool) string {
	s := "RaftBinding"
	if !pv {
		s += "NoPV"
	}
	if n == 5 {
		s += "5"
	}
	return s + ".cfg"
}

// gzipTo writes src gzipped to dst; the number of lines.
func gzipTo(src, dst string) (int, error) {
	b, err := os.ReadFile(src)
	if err != nil {
		return 0, err
	}
	f, err := os.Create(dst)
	if err != nil {
		return 0, err
	}
	z := gzip.NewWriter(f)
	if _, err := z.Write(b); err != nil {
		f.Close()
		return 0, err
	}
	if err := z.Close(); err != nil {
		f.Close()
		return 0, err
	}
	return strings.Count(string(b), "\n"), f.Close()
}

func appendLine(path, line string) {
	f, err := os.OpenFile(path, os.O_CREATE|os.O_APPEND|os.O_WRONLY, 0o644)
	if err != nil {
		return
	}
	io.WriteString(f, line+"\n")
	f.Close()
}

// round runs the deployment once.
func round(t *testing.T, i int, bin string) {
	n, pv := shape(i)
	m := envInt("ANT_CLIENTS", 3)
	name := fmt.Sprintf("%s%d-%d-n%d-pv%d", env("ANT_TAG", "h0-"), os.Getpid(), i, n, map[bool]int{false: 0, true: 1}[pv])
	net, err := robust.NewNetwork(fmt.Sprintf("ha%d", (os.Getpid()*7+i)%100000))
	if err != nil {
		t.Fatal(err)
	}
	defer net.Close()
	var names []string
	for s := 1; s <= n; s++ {
		names = append(names, "server"+strconv.Itoa(s))
	}
	for c := 0; c < m; c++ {
		names = append(names, "client"+strconv.Itoa(c))
	}
	names = append(names, "collector", "orch")
	var machines []*robust.Machine
	for _, nm := range names {
		mc, err := net.AddMachine(nm)
		if err != nil {
			t.Fatal(err)
		}
		machines = append(machines, mc)
	}
	work, err := os.MkdirTemp("", "hraftantithesis-")
	if err != nil {
		t.Fatal(err)
	}
	pvs := "0"
	if pv {
		pvs = "1"
	}
	cmdEnv := []string{"ANT_SERVERS=" + strconv.Itoa(n), "ANT_CLIENTS=" + strconv.Itoa(m), "ANT_PREVOTE=" + pvs}
	for _, k := range []string{"ANT_HB_MS", "ANT_COMMIT_MS", "ANT_OPS", "ANT_WARM_MS", "ANT_ADMIN_MS"} {
		if v := os.Getenv(k); v != "" {
			cmdEnv = append(cmdEnv, k+"="+v)
		}
	}
	// ANT_VERIFIED=1: the verified program's servers (antithesis.Server: in-memory stores, never
	// crashed).
	verified := os.Getenv("ANT_VERIFIED") == "1"
	crashPause := ms("ANT_CRASH_MS", 4000)
	if verified {
		crashPause = 0
	}
	cfg := robust.Config{Crash: robust.CrashKill, CrashPause: crashPause, Downtime: ms("ANT_DOWN_MS", 1500),
		Netns: true, NetPause: ms("ANT_PAUSE_MS", 1500), NetHold: ms("ANT_HOLD_MS", 1000),
		Deadline: time.Duration(envInt("ANT_DEADLINE_S", 300)) * time.Second, FaultsAtStart: true}
	r, err := robust.NewRun(cfg, robust.Command{Path: bin, Env: cmdEnv}, net, work)
	if err != nil {
		t.Fatal(err)
	}
	defer r.Stop()
	stream := filepath.Join(work, "stream.ndjson")
	var groups []*robust.Group
	for k := 0; k < n; k++ {
		g := r.NewGroup()
		rs, err := g.Add(names[k], machines[k])
		if err != nil {
			t.Fatal(err)
		}
		rs.Args = []string{names[k], rs.Dir}
		if verified {
			rs.Args = []string{names[k]}
		}
		groups = append(groups, g)
	}
	// The collector first (it serves until killed), then the servers, the clients, the
	// orchestrator. The servers' reports wait for the collector anyway.
	coll := machines[n+m]
	var nodes []robust.Client
	nodes = append(nodes, robust.Client{Name: "collector", Machine: coll, Args: []string{"collector", stream}})
	for c := 0; c < m; c++ {
		nodes = append(nodes, robust.Client{Name: names[n+c], Machine: machines[n+c], Args: []string{names[n+c]}})
	}
	orch := []robust.Client{{Name: "orch", Machine: machines[n+m+1], Args: []string{"orch"}}}
	// faults over every machine but the collector
	var faulty []*robust.Machine
	for k, mc := range machines {
		if k != n+m {
			faulty = append(faulty, mc)
		}
	}
	for _, g := range groups {
		if err := g.Start(); err != nil {
			t.Fatal(err)
		}
	}
	t0 := time.Now()
	r.RunClientsAwait(nodes, orch, faulty, nil)
	dur := time.Since(t0).Round(time.Second)
	runErr := r.Err()
	r.Stop()
	outDir := env("ANT_STREAMS", "/shared/tmp/i68/streams")
	os.MkdirAll(outDir, 0o755)
	lines, gzErr := gzipTo(stream, filepath.Join(outDir, name+".ndjson.gz"))
	os.WriteFile(filepath.Join(outDir, name+".config"), []byte(configName(n, pv)+"\n"), 0o644)
	collStats := ""
	if b, err := os.ReadFile(r.LogPath("collector")); err == nil {
		for _, l := range strings.Split(string(b), "\n") {
			if strings.HasPrefix(l, "collector: ") {
				collStats = strings.TrimPrefix(l, "collector: ")
			}
		}
	}
	outcome := "ok"
	if runErr != nil {
		outcome = "FAIL: " + strings.SplitN(runErr.Error(), "\n", 2)[0]
	}
	appendLine(filepath.Join(outDir, "INDEX.tsv"), strings.Join([]string{name, configName(n, pv), strconv.Itoa(lines),
		dur.String(), fmt.Sprintf("kills=%d restarts=%d", r.Stats.Kills.Load(), r.Stats.Restarts.Load()),
		r.NetStats(), collStats, outcome}, "\t"))
	t.Logf("round %d (%s, %s): %v, %d lines; crashes: %s; network: %s", i, name, configName(n, pv), dur, lines,
		r.Stats.String(), r.NetStats())
	if gzErr != nil {
		t.Errorf("round %d: saving the stream: %v", i, gzErr)
	}
	if runErr != nil {
		t.Errorf("round %d (%s): %v (logs kept in %s)", i, name, runErr, work)
		return
	}
	if os.Getenv("ANT_KEEP") == "" {
		os.RemoveAll(work)
	}
}

// TestAntithesis runs ANT_ROUNDS rounds. Set ANT_RUN=1 to run it.
func TestAntithesis(t *testing.T) {
	if os.Getenv("ANT_RUN") == "" {
		t.Skip("set ANT_RUN=1 to run (processes and network namespaces)")
	}
	var pass []string
	for _, kv := range os.Environ() {
		if strings.HasPrefix(kv, "ANT_") {
			pass = append(pass, kv)
		}
	}
	if robust.RerunTest(t, "TestAntithesis", "600m", testing.Short(), pass) {
		return
	}
	if err := robust.NetnsAvailable(); err != nil {
		t.Skipf("no network namespaces: %v", err)
	}
	bin := build(t, t.TempDir())
	for i := 0; i < envInt("ANT_ROUNDS", 2); i++ {
		round(t, i, bin)
	}
}
