package dist

// TestNonVacuity: how much each of the deployment's checks actually checks (K12's pre-landing item 1,
// notes/k8s-dist-k12-scope.md). It runs random deployments as TestDist does, every machine its own
// process, but no member crashing (k8s_robust_nocrash.spec: the network faults only, or none with
// DIST_NV_FAULTS=none), and counts, per deployment:
//
//   - the store history's operations, the failed calls among them (the driver's EOther or a failed
//     watch), and the foreign revisions it shows (above the seeds, not written by the store);
//   - porcupine on SharedModel (CheckShared): its verdict, the operations it checked;
//   - the compacted-error check: the answers it inspected (every answer), the compacted ones;
//   - Kubernetes' checker: whether it ran, and if not each reason it is skipped for (a compacted
//     error, a failed call, a raw answer that did not cross the wire (RawOK false), foreign
//     revisions), not only the first that RunStore's result line names;
//   - the compactor's CheckLog: the logs checked.
//
// The orchestrators are the program's (MainDeployment, the store's history given to an Observer
// that counts); the store's API server machines run nvStoreNode, StoreNode with each answer's
// RawOK and Compacted flags (as EncStoreOut computes them) logged to a file, nothing else changed,
// since RunStore keeps them to itself. The compactor's client machines are NodeDeployment's.
//
// DIST_NV=1 runs it (root, for network namespaces); DIST_NV_ROUNDS deployments (default 6),
// DIST_NV_SIZES=short|full (default short), DIST_NV_FAULTS=net|none (default net). It fails if a
// check checked nothing over all the deployments.

import (
	"encoding/json"
	"fmt"
	"math/rand/v2"
	"os"
	"path/filepath"
	"reflect"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/anishathalye/porcupine"

	etcddist "github.com/mit-pdos/etcd-grove/examples/etcd/dist"
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/client"
	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
	"github.com/mit-pdos/etcd-grove/examples/lib/robust"

	k8s "github.com/mit-pdos/etcd-grove/examples/k8s/etcd3"
)

// roleNV is a k8s client machine's process in TestNonVacuity (roleK8s's, counting; DIST_NV_DIR the
// directory of its counts).
const roleNV = "k8snv"

// nvHist is what the store orchestrator's observer counts of its history.
type nvHist struct {
	Ops, Unary, Watches, Failed int
	FailureFree, NoForeign      bool
	Foreign                     uint64
}

// runNVProcess is runProcess for roleNV: the n-th client machine (a store API server: nvStoreNode;
// a compactor machine: NodeMain), or workload j's orchestrator (MainDeployment, its history counted
// and its result written to DIST_NV_DIR).
func runNVProcess(args []string) error {
	if len(args) != 2 {
		return fmt.Errorf("usage: k8snv FILE.json")
	}
	b, err := os.ReadFile(args[1])
	if err != nil {
		return err
	}
	var a procArgs
	if err := json.Unmarshal(b, &a); err != nil {
		return err
	}
	dir := os.Getenv("DIST_NV_DIR")
	d := a.D
	if a.IsNode {
		if WellFormed(d) != nil {
			return fmt.Errorf("not well formed")
		}
		j, c, ok := d.Node(a.Index)
		if !ok {
			return fmt.Errorf("no node")
		}
		w, addrs, _ := d.Workload(j)
		if j == StoreWorkload {
			nvStoreNode(w, c, addrs, d.Cluster.Endpoints(), filepath.Join(dir, fmt.Sprintf("node-%d.log", c)))
		} else {
			NodeMain(w, c, addrs, d.Cluster.Endpoints())
		}
		return fmt.Errorf("NodeDeployment returned")
	}
	w, _, _ := d.Workload(a.Index)
	obs := Observer{Ready: func() { os.WriteFile(args[1]+".ready", nil, 0o644) },
		History: func(seeded k8s.Seeded, ops []porcupine.Operation) {
			h := nvHist{Ops: len(ops), FailureFree: k8s.FailureFree(ops), NoForeign: seeded.NoForeign(ops)}
			writes := map[uint64]bool{}
			r0, r1 := seeded.SeedRevs()
			top := max(r0, r1)
			m := top
			for _, op := range ops {
				in, out := op.Input.(k8s.Input), op.Output.(k8s.Output)
				if in.Kind == k8s.KWatch {
					h.Watches++
				} else {
					h.Unary++
				}
				if (in.Kind == k8s.KWatch && !in.Skip && out.WFailed) || (in.Kind != k8s.KWatch && out.Err == k8s.EOther) {
					h.Failed++ // failureFree's failed call
				}
				if k8s.IsWrite(in) && out.Err == k8s.ENone && out.RV > top {
					writes[out.RV] = true
					m = max(m, out.RV)
				}
			}
			h.Foreign = m - top - uint64(len(writes))
			b, _ := json.Marshal(h)
			os.WriteFile(filepath.Join(dir, "hist.json"), b, 0o644)
		}}
	res := MainDeployment(d, a.Index, obs)
	os.WriteFile(filepath.Join(dir, w.Kind.String()+".result"), []byte(res.String()), 0o644)
	fmt.Printf("%s: %v\n", w.Kind, res)
	return nil
}

// nvStoreNode is StoreNode, each answer's round trip (whether its Raw decodes to one DeepEqual to
// it, which RawOK said until K10-8) and Compacted (EncStoreOut's) appended to the file log as a
// line "<roundtrip> <compacted> <unknown>".
func nvStoreNode(w Workload, a int, addrs []string, eps []string, log string) {
	kc := newKubeClient(client.Rotate(eps, a))
	s, ok := k8s.NewStoreOnly(kc)
	if !ok {
		return
	}
	f, err := os.OpenFile(log, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
	if err != nil {
		return
	}
	var mu sync.Mutex
	op := func(sys any, in any) any {
		out := k8s.Serve(s, in.(k8s.Input))
		so, _ := DecOutput(EncStoreOut(out))
		mu.Lock()
		// (K10-8: RawOK is gone; the first column says whether the Raw round-trips, what RawOK said)
		fmt.Fprintf(f, "%v %v %v\n", reflect.DeepEqual(so.Out.Raw, out.Raw), so.Compacted, StoreCodec().IsUnknown(so))
		mu.Unlock()
		return out
	}
	for c := 0; c < storeClients(w); c++ {
		if c%w.Apiservers == a {
			go remote.Serve(addrs[c], s, op, StoreCodec(), StoreAttempt)
		}
	}
	holdForever()
}

// nvRound is one deployment's counts.
type nvRound struct {
	Deploy, Store, Comp string
	H                   nvHist
	HistOK              bool
	Answers, RawLost    int // the API servers' answers (every one the compacted check inspects), RawOK false
	Compacted           int
	PorcupineOK         bool
	RealRan             bool
	Logs                int
}

func (r nvRound) realSkips() string {
	var s []string
	if r.Compacted > 0 {
		s = append(s, "compacted")
	}
	if !r.H.FailureFree {
		s = append(s, "failed-call")
	}
	if r.RawLost > 0 {
		s = append(s, "rawlost")
	}
	if !r.H.NoForeign {
		s = append(s, "foreign")
	}
	if len(s) == 0 {
		return "-"
	}
	return strings.Join(s, ",")
}

// nvDeploy runs one deployment as deployRound does (no crash; network faults if faults), every k8s
// machine a roleNV process, and returns its counts.
func nvDeploy(t *testing.T, round int, netns bool, faults bool, sz Sizes, deadline time.Duration) (nvRound, error) {
	var res nvRound
	exe, err := os.Executable()
	if err != nil {
		return res, err
	}
	n, err := robust.NewNetworkOrLocal(netns, "nv")
	if err != nil {
		return res, err
	}
	defer n.Close()
	var ms []*robust.Machine
	for i := 0; i < 3; i++ {
		m, err := n.AddMachine(fmt.Sprintf("member-%d", i))
		if err != nil {
			return res, err
		}
		ms = append(ms, m)
	}
	base := 20000 + 2*rand.IntN(4000)
	tag := fmt.Sprintf("nv%d-%d", os.Getpid(), round)
	cm := &clientMachines{n: n, localPort: 31000 + 20*rand.IntN(80)}
	d, err := RandomDeployment(tag, 3, etcddist.MemberAddrs(n, ms, base), sz, cm.addrs)
	if cm.err != nil {
		return res, cm.err
	}
	if err != nil {
		return res, err
	}
	res.Deploy = d.String()
	cfg := robust.Config{Crash: robust.CrashKill, Netns: netns, Deadline: deadline, SetupWait: 3 * time.Minute}
	if faults {
		cfg.NetPause, cfg.NetHold = time.Second, 2*time.Second
	}
	work, err := os.MkdirTemp("", "k8snv-")
	if err != nil {
		return res, err
	}
	dir := filepath.Join(work, "nv")
	os.MkdirAll(dir, 0o755)
	r, err := robust.NewRun(cfg, robust.Command{Path: exe, Env: []string{"DIST_PROC=1", "DIST_NV_DIR=" + dir}}, n, work)
	if err != nil {
		return res, err
	}
	c, err := etcddist.Start(d.Cluster, r, n, ms, nil)
	if err == nil {
		_, err = nvClients(r, cm, d, ms)
	}
	if err == nil {
		err = r.Err()
	}
	r.Stop()
	if c != nil {
		c.Stop()
	}
	if err != nil {
		return res, fmt.Errorf("%v (work directory kept: %s)", err, work)
	}
	b, _ := os.ReadFile(filepath.Join(dir, "store.result"))
	res.Store = string(b)
	b, _ = os.ReadFile(filepath.Join(dir, "compactor.result"))
	res.Comp = string(b)
	if b, err := os.ReadFile(filepath.Join(dir, "hist.json")); err == nil && json.Unmarshal(b, &res.H) == nil {
		res.HistOK = true
	}
	logs, _ := filepath.Glob(filepath.Join(dir, "node-*.log"))
	for _, l := range logs {
		b, _ := os.ReadFile(l)
		for _, line := range strings.Split(strings.TrimSpace(string(b)), "\n") {
			f := strings.Fields(line)
			if len(f) != 3 {
				continue
			}
			res.Answers++
			if f[0] == "false" && f[2] == "false" {
				res.RawLost++
			}
			if f[1] == "true" {
				res.Compacted++
			}
		}
	}
	res.PorcupineOK = strings.HasPrefix(res.Store, "checked")
	res.RealRan = strings.Contains(res.Store, "model and Kubernetes' checker")
	if i := strings.Index(res.Comp, " of "); strings.HasPrefix(res.Comp, "checked (") && i > 0 {
		res.Logs, _ = strconv.Atoi(res.Comp[len("checked ("):i])
	}
	os.RemoveAll(work)
	return res, nil
}

// nvClients is runClients with roleNV processes.
func nvClients(r *robust.Run, cm *clientMachines, d Deployment, members []*robust.Machine) ([]string, error) {
	all := append([]*robust.Machine{}, members...)
	var nodes, orchs []robust.Client
	n := 0
	for j := range cm.orch {
		w, _, _ := d.Workload(j)
		all = append(all, cm.orch[j])
		for c, nm := range cm.nodes[j] {
			all = append(all, nm)
			name := fmt.Sprintf("%s-node-%d", w.Kind, c)
			p, err := writeArgs(r.Work(), name, procArgs{D: d, IsNode: true, Index: n})
			if err != nil {
				return nil, err
			}
			n++
			nodes = append(nodes, robust.Client{Name: name, Machine: nm, Args: []string{roleNV, p}})
		}
		name := fmt.Sprintf("orch-%s", w.Kind)
		p, err := writeArgs(r.Work(), name, procArgs{D: d, Index: j})
		if err != nil {
			return nil, err
		}
		orchs = append(orchs, robust.Client{Name: name, Machine: cm.orch[j], Args: []string{roleNV, p}, Ready: p + ".ready"})
	}
	return r.RunClients(nodes, orchs, all), nil
}

func TestNonVacuity(t *testing.T) {
	if os.Getenv("DIST_NV") == "" {
		t.Skip("set DIST_NV=1 to run (minutes per deployment; namespaces need root)")
	}
	env := []string{"DIST_NV=1"}
	for _, k := range []string{"DIST_NV_ROUNDS", "DIST_NV_SIZES", "DIST_NV_FAULTS"} {
		env = append(env, k+"="+os.Getenv(k))
	}
	if robust.RerunTest(t, "TestNonVacuity", "6h", false, env) {
		return
	}
	netns := robust.NetnsAvailable() == nil
	rounds := 6
	if v, err := strconv.Atoi(os.Getenv("DIST_NV_ROUNDS")); err == nil && v > 0 {
		rounds = v
	}
	sz, deadline := ShortSizes, 10*time.Minute
	if os.Getenv("DIST_NV_SIZES") == "full" {
		sz, deadline = FullSizes, 20*time.Minute
	}
	faults := os.Getenv("DIST_NV_FAULTS") != "none"
	t.Logf("netns %v, network faults %v, sizes %+v", netns, faults && netns, sz)
	var total nvRound
	realRounds, rawOnly := 0, 0
	for i := 1; i <= rounds; i++ {
		r, err := nvDeploy(t, i, netns, faults, sz, deadline)
		if err != nil {
			t.Errorf("round %d: %v", i, err)
			continue
		}
		porc, real := 0, 0
		if r.PorcupineOK && r.HistOK {
			porc = r.H.Ops
		}
		if r.RealRan {
			real = r.H.Ops
			realRounds++
		}
		if r.RawLost > 0 && r.Compacted == 0 && r.H.FailureFree {
			rawOnly++
		}
		t.Logf("NV round %d: %s\n  store: %s\n  compactor: %s", i, r.Deploy, r.Store, r.Comp)
		t.Logf("NV row %d: ops %d (unary %d, watch %d) failed %d foreign %d | porcupine %d | answers %d compacted %d rawlost %d | k8s-checker %d (skipped for: %s) | checklog %d",
			i, r.H.Ops, r.H.Unary, r.H.Watches, r.H.Failed, r.H.Foreign, porc, r.Answers, r.Compacted, r.RawLost,
			real, r.realSkips(), r.Logs)
		total.H.Ops += porc
		total.Answers += r.Answers
		total.Compacted += r.Compacted
		total.RawLost += r.RawLost
		total.Logs += r.Logs
		total.H.Unary += real
	}
	t.Logf("NV total over %d rounds: porcupine checked %d ops; compacted check inspected %d answers (%d compacted); "+
		"Kubernetes' checker ran in %d rounds on %d ops; RawOK false on %d answers (the only skip reason in %d rounds); CheckLog %d logs",
		rounds, total.H.Ops, total.Answers, total.Compacted, realRounds, total.H.Unary, total.RawLost, rawOnly, total.Logs)
	if total.H.Ops == 0 {
		t.Error("porcupine checked no operation")
	}
	if total.Answers == 0 {
		t.Error("the compacted-error check inspected no answer")
	}
	if total.Logs == 0 {
		t.Error("CheckLog checked no log")
	}
	if realRounds == 0 {
		t.Error("Kubernetes' checker checked nothing")
	}
}
