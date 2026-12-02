package dist

// The deployment: one etcd cluster, an etcd-dist deployment of members with no etcd workload (its
// members run etcd-dist's server.MainDeployment), which both workloads use at once, as one etcd
// cluster serves all of a Kubernetes control plane's API servers, its compaction running while they
// serve (k8s_all's program has two clusters: notes/k8s-dist.md, "One cluster"); the workloads'
// sizes; and the workloads' client machines' addresses. WellFormed is etcd-dist's predicate on the
// cluster, with what the k8s drivers fix of their clusters: etcd's own compactor off (every
// compaction is a Kubernetes compactor's) and no auth (the drivers' clients log in as nobody).
//
// The machines' programs, as etcd-dist's (client.Orchestrator, client.NodeDeployment): the
// orchestrator of workload j (0: the store, 1: the compactor) is Orchestrator(d, j), the n-th
// client machine NodeDeployment(d, n) (the store's API server machines, then the compactor's),
// each checking d first.

import (
	"fmt"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
)

// Deployment is a k8s deployment: the cluster, the two workloads over it, and their client
// machines' addresses: StoreAddrs the store's clients' (AddrCount(StoreW), client c's served by
// API server machine c mod StoreW.Apiservers), CompAddrs the compactor's machines'
// (CompactorMachines).
type Deployment struct {
	Cluster    deployment.Deployment
	StoreW     Workload
	CompW      Workload
	StoreAddrs []string
	CompAddrs  []string
}

// The workloads' indices (Orchestrator's j).
const (
	StoreWorkload     = 0
	CompactorWorkload = 1
)

// Workload is d's workload j and its addresses; ok is false if d has no workload j.
func (d Deployment) Workload(j int) (w Workload, addrs []string, ok bool) {
	if j == StoreWorkload {
		return d.StoreW, d.StoreAddrs, true
	}
	if j == CompactorWorkload {
		return d.CompW, d.CompAddrs, true
	}
	return Workload{}, nil, false
}

// Node is the n-th client machine of d (the store's API server machines, then the compactor's):
// its workload's index j and its index c among the workload's client machines; ok is false if d
// has no n-th client machine.
func (d Deployment) Node(n int) (j int, c int, ok bool) {
	if n < 0 {
		return 0, 0, false
	}
	s := NodeCount(d.StoreW)
	if n < s {
		return StoreWorkload, n, true
	}
	n -= s
	if n < NodeCount(d.CompW) {
		return CompactorWorkload, n, true
	}
	return 0, 0, false
}

// The backend quota bound: the writes of a deployment's workloads, each growing the members' backend
// by at most one bbolt page, stay below etcd's space quota, so that no member raises the NOSPACE alarm
// (etcd's quota check: the backend's Size plus a request's cost below the quota). A real limit of the
// deployment, not only of its proof. The derivation:
//   - the quota: the cluster sets no QuotaBackendBytes, so etcd's default, storage.DefaultQuotaBytes =
//     2 GiB = 2^31 bytes (server/storage/quota.go:30);
//   - a write's backend growth: at most one bbolt page (4096 bytes, bbolt's page size on Linux). The
//     largest write is a store object: its key ("/registry/objs/" and a workload key: at most 26 bytes) and
//     its value (etcd3's encodeObj: the 3-byte tag, five length-prefixed fields of at most 6 bytes, a
//     1-byte value: at most 33 bytes), as an mvccpb.KeyValue under a 17-byte revision key (under 120 bytes with the
//     protobuf framing and the four revision fields) and bbolt's 16-byte leaf element: under 160 bytes,
//     twice that at bbolt's fill of half a page after a split, an eighth of a page. The compactor's Puts
//     (compactor.WriteKeyShared, a value of at most 3 digits) and compact_rev_key's (a revision's
//     digits) are smaller. Pages copied on write are freed at the commit and reused once no read
//     transaction holds them (etcd's are short);
//   - the fixed part (bbolt's meta, freelist and bucket pages, the pages pending reuse, the cluster's
//     membership, the seed's two Puts, etcd's meta keys rewritten in place): quotaReserve pages, 256 MiB;
//   - the writes: the store's at most one per unary operation (a Create, Delete or GuaranteedUpdate
//     commits one Txn; a watcher writes nothing): Clients·Ops; the compactor's per round: the writer's
//     compactor.Writes Puts and one compact_rev_key Txn per compaction, each of the Servers own compactors
//     and the shared process's one compacting at most once per its 20 ms interval during an API server's
//     call (apiserverAttempt, 40 s): (Servers+1)·2000; quotaRoundWrites = 400 + 4·2000 = 8400.
//
// So Clients·Ops + Rounds·quotaRoundWrites < quotaWrites = 2^31/4096 − quotaReserve = 2^19 − 2^16.
// The test's sizes (FullSizes: 4·200 + 20·8400 = 168800) are below it.
const (
	quotaReserve     = 1 << 16
	quotaWrites      = 1<<19 - quotaReserve
	quotaRoundWrites = 8400
)

// WellFormed checks d: the cluster etcd-dist's WellFormed with no auth, no etcd compactor and no
// etcd workload; the store workload's bounds (the driver's clients+watchers < 2^31, every count
// non-negative, at least one client, 1 to clients+watchers API servers, Ops and WOps below 2^29 and
// clients·Ops + watchers·WOps below 2^48, lintest's operation count: with a watch answer capped at
// etcd3's maxEvents = 200 events (consume), the history's size stays below 2^62); the compactor's at least
// one round; the writes below the backend quota (quotaWrites); every client machine address valid (deployment.AddrOk), of at most deployment.MaxLen
// bytes, distinct from each other and from the members', AddrCount of them per workload.
func WellFormed(d Deployment) error {
	c := d.Cluster
	if err := deployment.WellFormed(c); err != nil {
		return err
	}
	if c.Cfg.Auth || c.Cfg.Retention != 0 || len(c.Workloads) != 0 {
		return fmt.Errorf("the cluster has auth, etcd's compactor or an etcd workload")
	}
	w := d.StoreW
	n := w.Clients + w.Watchers
	if w.Kind != Store || w.Clients < 0 || w.Watchers < 0 || w.Ops < 0 || w.WOps < 0 || n < 1 ||
		n >= 1<<31 || w.Apiservers < 1 || w.Apiservers > n ||
		w.Ops >= 1<<29 || w.WOps >= 1<<29 || w.Clients*w.Ops+w.Watchers*w.WOps >= 1<<48 {
		return fmt.Errorf("store workload bounds")
	}
	if d.CompW.Kind != Compactor || d.CompW.Rounds < 1 {
		return fmt.Errorf("compactor workload")
	}
	if d.CompW.Rounds >= 1<<20 || w.Clients*w.Ops+d.CompW.Rounds*quotaRoundWrites >= quotaWrites {
		return fmt.Errorf("backend quota")
	}
	if len(d.StoreAddrs) != AddrCount(d.StoreW) || len(d.CompAddrs) != AddrCount(d.CompW) {
		return fmt.Errorf("client machine address counts")
	}
	seen := map[string]bool{}
	for _, m := range c.Members {
		seen[m.Peer] = true
		seen[m.Client] = true
	}
	for _, as := range [][]string{d.StoreAddrs, d.CompAddrs} {
		for _, a := range as {
			if len(a) > deployment.MaxLen || !deployment.AddrOk(a) || seen[a] {
				return fmt.Errorf("client machine address %q", a)
			}
			seen[a] = true
		}
	}
	return nil
}

// MainDeployment is workload j's orchestrator machine of the deployment d: if d is well formed and
// has a workload j, MainReady of that workload, the members' client endpoints and the workload's
// addresses; otherwise it returns at once. obs is MainReady's (an observer only).
func MainDeployment(d Deployment, j int, obs Observer) Result {
	if WellFormed(d) != nil {
		return ended("the deployment is not well formed")
	}
	w, addrs, ok := d.Workload(j)
	if !ok {
		return ended("no such workload")
	}
	return MainReady(w, d.Cluster.Endpoints(), addrs, obs)
}

// Orchestrator is workload j's orchestrator machine of the deployment d, as a statement over the
// deployment names it: MainDeployment with no observer (the test's set-up signal, a file marker,
// and its history dump are the harness's), its result discarded (a failed check panics).
func Orchestrator(d Deployment, j int) {
	MainDeployment(d, j, Observer{Ready: func() {}})
}

// NodeDeployment is the n-th client machine of the deployment d (Deployment.Node): if d is well
// formed and has an n-th client machine, NodeMain, client machine c of workload j over the
// workload's addresses; otherwise it returns at once.
func NodeDeployment(d Deployment, n int) {
	if WellFormed(d) != nil {
		return
	}
	j, c, ok := d.Node(n)
	if !ok {
		return
	}
	w, addrs, _ := d.Workload(j)
	NodeMain(w, c, addrs, d.Cluster.Endpoints())
}
