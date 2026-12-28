// Package client is the program of a client machine of etcd_safe (notes/etcd-dist-plan.md,
// §2): one process runs one workload against the cluster's client endpoints, checks its property
// and panics if the check fails; the machine never crashes (Lean: Robust's stable list), so the
// workload keeps its history.
//
// Each workload is today's driver with its start removed: the driver's Main minus etcdstart's
// StartMembers/Serve, the bridges, the partitioner, CutPeer/MendPeer and HardStop, its clients made
// of the endpoints it is given. Faults are the network's (cuts, delays, refused dials) and the
// server machines' crashes, never the program's. Where a driver's helpers are exported and take
// clients, they are called (txnwork.Apply/Gen/Model, etcdstart.Writer/Collect/Check, authwork.SetUp/
// Work/CheckHistory, ...); where its workload is inline in Main or its helpers are unexported, the
// code is copied here, each copy saying which driver function it is (the list: the plan's §2,
// "Copies").
//
// Rules every checker follows (etcd-grove#24, the grpc model's errors), audited per workload in the
// plan (§2, "The error rules, audited"): any non-OK gRPC error is an unknown outcome (the request
// may or may not have been applied, now or later), never "not applied"; a server stream's clean end
// (io.EOF, a closed watch channel) is never taken as complete (grpc-go's spurious EOF after a
// transparent retry, nonissues/grpc-transparent-retry-spurious-eof.md); and keepalive is never
// relied on for safety (the model accepts its options and does nothing).
//
// Keys (Q1, review F1): each workload writes only under its own prefix, and no two workloads write
// one key: kv's keys are txnlin's (k0000 to k1023; its List ranges over [k, l)), which land under
// kvremote.Namespace (ns/: its client machines see the store through etcd's namespace wrapper),
// auth's and authLease's are package auth's (a/..., c/..., z/...: they run alone), and the others'
// prefixes below start with none of a, c/, k, ns/, z. A workload whose check reads the store's revisions as its own (kv,
// watch, cache, auth, authLease) runs beside none that writes keys (Lean: Compatible).
//
// Clients on separate machines (the plan's §2, the user's decision; stage D8): a workload with
// several clients (kv, watch, cache, auth) runs each client on a machine of its own, which serves
// the orchestrator's calls through examples/lib/remote (NodeMain, nodes.go), and the orchestrating
// part (generating the operations, recording the history, the check) on this machine. Two
// workloads check a history with porcupine against txnlin's model (txnwork.Model): kv's (its
// clients' operations) and cache's (its writers' Puts, each a call to a client machine, with the
// default, linearizable, cache Gets of readers on this machine, which owns the cache).
package client

import (
	"context"
	"os"
	"time"

	"go.uber.org/zap"

	clientv3 "go.etcd.io/etcd/client/v3"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/backup"
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// Result is how a workload ended without a panic: Checked if its checks ran (and passed: a failed
// check is a panic), otherwise Why names the step that ended it (an error, a stream that ended, a
// lease never seen gone): the specs allow every step to fail. Note is what a checked workload reports
// of the history it checked, for the test to see that the check was not vacuous (the cache
// workload's counts); it checks nothing.
type Result struct {
	Checked bool
	Why     string
	Note    string
}

// checked and ended are a workload's results.
func checked() Result         { return Result{Checked: true} }
func ended(why string) Result { return Result{Why: why} }
func (r Result) String() string {
	if r.Checked && r.Note != "" {
		return "checked (" + r.Note + ")"
	}
	if r.Checked {
		return "checked"
	}
	return "ended: " + r.Why
}

// The prefixes of the workloads that write keys under a prefix of their own (see the package doc;
// the cache workload's, cachePrefix, is txnwork's key space, watch.go).
const (
	watchPrefix   = "wk/"
	compactPrefix = "cw/"
	putgetPrefix  = "pg/"
	durablePrefix = "du/"
	mirrorPrefix  = "mi/"
	stmPrefix     = "st/"
	leasedPrefix  = "ld/" // the leasing workload's keys
	leasePrefix   = "le/" // and the leasing KVs' records of who holds them
	kubePrefix    = "op/"
	quotaPrefix   = "qu/"
	// naming's keys are under namingTarget + "/", "nm/svc/" (naming.go)
)

// newClient connects a client of the endpoints eps (etcdstart.NewClients: the examples' timeouts
// and etcd's default retries).
func newClient(eps []string) (*clientv3.Client, error) {
	return etcdstart.NewClients(eps, zap.NewNop())
}

// How many times, and how far apart, AwaitCluster tries its read (k8s/dist's wait; etcd_safe's
// programs do not retry: see MainReady).
const (
	readyTries = 60
	readyPause = 500 * time.Millisecond
)

// AwaitCluster waits until a linearizable read through a client of eps returns (a liveness wait,
// as restartN's wait for a leader: the members may still be starting, or down): a read writes
// nothing, so trying it again is safe, where a workload's first write (auth's set-up) cannot be
// retried after an unknown outcome. It reports whether one returned.
func AwaitCluster(eps []string) bool {
	cli, err := newClient(eps)
	if err != nil {
		return false
	}
	defer cli.Close()
	for t := 0; t < readyTries; t++ {
		ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
		_, err := cli.Get(ctx, "dist/ready")
		cancel()
		if err == nil {
			return true
		}
		time.Sleep(readyPause)
	}
	return false
}

// Main runs w with no observer of its set-up (MainReady).
func Main(w deployment.Workload, eps []string, nodes []string) Result {
	return MainReady(w, eps, nodes, nil, nil, func() {})
}

// hasSetUp says whether a workload of kind k has a set-up: steps before its checks whose unknown
// outcome cannot be redone (auth's and authAdmin's users and AuthEnable, authLease's leases, leaseCatchup's first
// lease) or that must precede the writes (the watch, the cache and naming's watches opened before any write).
func hasSetUp(k deployment.Kind) bool {
	return k == deployment.Watch || k == deployment.Cache || k == deployment.Auth ||
		k == deployment.AuthLease || k == deployment.LeaseCatchup || k == deployment.AuthAdmin ||
		k == deployment.Naming
}

// MainReady runs w against the members' client endpoints eps (in the members' order: the workloads
// that pick a member use eps[i mod len(eps)]), with its client machines nodes (deployment.NodeCount(w) of
// them: nodes.go) and the members' health addresses heps and whether
// each may stop gracefully, stops (in the members' order; read by the health workload only). A failed check is a panic inside the workload.
//
// ready is called once the workload's set-up is done (at once for a workload with none), or not at
// all if the workload ends before: the test may hold its faults until then (examples/etcd/dist (its
// test)). It is an observer only: nothing the workload does depends on it.
//
// No step is retried for liveness: the first failure of a step the workload needs ends it (a
// Result that is not Checked). Waiting until the members serve clients and the client machines
// listen is the harness's (examples/etcd/dist's Cluster.Run, before it starts the orchestrators),
// not the program's.
func MainReady(w deployment.Workload, eps []string, nodes []string, heps []string, stops []bool, ready func()) Result {
	if len(eps) == 0 {
		return ended("no endpoint")
	}
	if len(nodes) != deployment.NodeCount(w) {
		return ended("not one client machine per client")
	}
	if !hasSetUp(w.Kind) {
		ready()
	}
	switch w.Kind {
	case deployment.KV:
		return RunKV(eps, nodes, w.Ops, ready)
	case deployment.Watch:
		return RunWatch(eps, nodes, w.Ops, ready)
	case deployment.Cache:
		return RunCache(eps, nodes, w.Ops, ready)
	case deployment.Compact:
		return RunCompact(eps)
	case deployment.PutGet:
		return RunPutGet(eps)
	case deployment.Auth:
		return RunAuth(eps, nodes, ready)
	case deployment.AuthLease:
		return RunAuthLease(eps, ready)
	case deployment.LeaseRead:
		return RunLeaseRead(eps)
	case deployment.LeaseCatchup:
		return RunLeaseCatchup(eps, ready)
	case deployment.LeaseExpiry:
		return RunLeaseExpiry(eps)
	case deployment.Durable:
		return RunDurable(eps, w.Clients)
	case deployment.Maint:
		return RunMaint(eps, w.Clients, w.Ops)
	case deployment.AuthAdmin:
		return RunAuthAdmin(eps, ready)
	case deployment.Locks:
		return RunLocks(eps)
	case deployment.Recipes:
		return RunRecipes(eps)
	case deployment.MoveLeader:
		return RunMoveLeader(eps, w.Clients, w.Ops)
	case deployment.Naming:
		return RunNaming(eps, ready)
	case deployment.Mirror:
		return RunMirror(eps)
	case deployment.Health:
		return RunHealth(eps, heps, stops, w.Clients, w.Ops)
	case deployment.STM:
		return RunSTM(eps, w.Clients, w.Ops)
	case deployment.Leasing:
		return RunLeasing(eps, w.Clients, w.Ops)
	case deployment.Kube:
		return RunKube(eps)
	case deployment.Quota:
		return RunQuota(eps)
	case deployment.Backup:
		return RunBackup(eps[0])
	}
	return ended("unknown workload")
}

// BackupDir is a root of the stable orchestrator's private disk. The
// launcher supplies only an empty out directory under it. Its suffix is
// a checked IPv4:port endpoint, unique in the deployment.
func BackupDir(addr string) string { return "/tmp/etcd-grove-backup-" + addr }

// RunBackup compares the raw MVCC histories once Save succeeds. Like the
// health client it only uses direct connections. Restore runs with
// etcd's optional internal verification disabled.
func RunBackup(addr string) Result {
	if !deployment.AddrOk(addr) {
		return ended("invalid backup address")
	}
	if proxyEnvSet() || os.Getenv("ETCD_VERIFY") != "" {
		return ended("backup requires a direct connection and ETCD_VERIFY unset")
	}
	if !backup.Run(addr, BackupDir(addr)) {
		return ended("Save failed")
	}
	return checked()
}

// MainDeployment is workload j's orchestrator machine of the deployment d (Lean: clientProg d j):
// if d is well formed (deployment.WellFormed) and has a workload j, MainReady of that workload, the
// members' client endpoints and the workload's client machines; otherwise it returns at once.
func MainDeployment(d deployment.Deployment, j int, ready func()) Result {
	if deployment.WellFormed(d) != nil {
		return ended("the deployment is not well formed")
	}
	if j < 0 || j >= len(d.Workloads) {
		return ended("no such workload")
	}
	return MainReady(d.Workloads[j], d.Endpoints(), d.Nodes[j], d.HealthEndpoints(), d.Stops(), ready)
}

// Orchestrator is workload j's orchestrator machine of the deployment d, as etcd_safe states it (Lean:
// clientProg d j): MainDeployment with no set-up signal (the binary's signal, a line on its output,
// is the harness's), its result discarded (a failed check panics).
func Orchestrator(d deployment.Deployment, j int) {
	MainDeployment(d, j, func() {})
}

// NodeDeployment is the n-th client machine of the deployment d (Lean: nodeProg d n; in the
// workloads' order, then by index within the workload: Deployment.Node): if d is well formed and
// has an n-th client machine, NodeMain, client machine c of workload j at its address
// d.Nodes[j][c]; otherwise it returns at once.
func NodeDeployment(d deployment.Deployment, n int) {
	if deployment.WellFormed(d) != nil {
		return
	}
	j, c, ok := d.Node(n)
	if !ok {
		return
	}
	NodeMain(d.Workloads[j], c, d.Nodes[j][c], d.Endpoints())
}
