// Package dist runs etcd_safe's deployments for real (notes/etcd-dist-plan.md, stage D1)
// over examples/lib/robust: every member a process of server.Main on a
// machine of its own, every workload a process of client.Main on a client machine of its own, all
// started at once and connected by TCP through examples/lib/robust's network; meanwhile the environment
// makes the faults the theorem's executions allow: members crash for real (SIGKILL, then their
// files synced, or their disk losing power where the device mapper is available) and restart with
// the same program and configuration, and the network partitions (both ways or one way) and
// delays, loses, duplicates and reorders packets (robust.NetNemesis, in the namespace mode). The
// programs have no fault of their own.
//
// A run passes if no process panics (a client's failed check, or a member's panic) and no member
// exits on its own, and every client is done by the deadline. A client that ends without a check
// (its start failed, a watch ended, a lease was never seen gone) is not a failure: the theorem
// says nothing more; the test reports how many checks ran.
//
// Every machine receives the whole deployment and its own index (examples/etcd/dist/deployment;
// server.MainDeployment, client.MainDeployment, client.NodeDeployment), and checks it first
// (deployment.WellFormed, the Lean predicate's Go mirror). The deployments are random among the
// well-formed ones of a fixed member count: a random server configuration and a random compatible
// mix of workloads.
package dist

import (
	"fmt"
	"math/rand/v2"
	"strconv"
	"strings"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
)

// The deployment's types and its check, from package deployment (the machines' programs import it).
type (
	Deployment = deployment.Deployment
	Member     = deployment.Member
	ServerCfg  = deployment.ServerCfg
	Workload   = deployment.Workload
)

// WellFormed is deployment.WellFormed.
func WellFormed(d Deployment) error { return deployment.WellFormed(d) }

// Sizes are the workloads' sizes in a random deployment.
type Sizes struct {
	KVClients, KVOps   int
	Writers, WriterOps int
	CacheOps           int // the cache workload's operations per writer and per reader (Writers of each)
	DurablePuts        int
	MaintLoops         int // the maint workload's concurrent loops
	MaintRounds        int // and rounds per loop
	MoveLoops          int // the moveLeader workload's concurrent loops
	MoveRounds         int // and rounds per loop
	HealthLoops        int // the health workload's concurrent loops
	HealthRounds       int // and rounds per loop
	STMLoops           int // the stm workload's concurrent loops
	STMRounds          int // and rounds per loop
	LeasingLoops       int // the leasing workload's concurrent loops
	LeasingRounds      int // and rounds per loop
	DowngradeRounds    int // the downgrade workload's rounds
}

// ShortSizes and FullSizes are the short mode's and the full test's.
var (
	ShortSizes = Sizes{KVClients: 3, KVOps: 25, Writers: 3, WriterOps: 15, CacheOps: 15, DurablePuts: 40,
		MaintLoops: 2, MaintRounds: 30, MoveLoops: 1, MoveRounds: 20, HealthLoops: 2, HealthRounds: 60, STMLoops: 3, STMRounds: 20,
		LeasingLoops: 3, LeasingRounds: 20, DowngradeRounds: 20}
	// 50 operations per client for kv and cache (200 and 100 until 2026-12-23): their linearizability
	// checks grow fast with the calls a fault leaves without an outcome. At the old sizes about half of
	// the fault rounds ran out of time or memory in porcupine; at 50, all 8 kv rounds and 7 of 8 cache
	// rounds finished, the slowest in 4 s (#102 item 10).
	FullSizes = Sizes{KVClients: 4, KVOps: 50, Writers: 4, WriterOps: 200, CacheOps: 50, DurablePuts: 256,
		MaintLoops: 3, MaintRounds: 200, MoveLoops: 2, MoveRounds: 100, HealthLoops: 3, HealthRounds: 400, STMLoops: 4, STMRounds: 200,
		LeasingLoops: 4, LeasingRounds: 40, DowngradeRounds: 100}
)

// pick is a random element of xs.
func pick[T any](xs ...T) T { return xs[rand.IntN(len(xs))] }

// RandomWorkloads is a random compatible mix of workloads of the sizes sz: one workload that reads revisions as its own (kv,
// watch or cache), a locks or recipes workload, or some of compact, putget, durable, naming, mirror, stm and kube, each perhaps with leaseRead; or auth,
// authLease or authAdmin alone; or quota, perhaps with leaseRead; or any nonempty subset of leaseRead, leaseCatchup and leaseExpiry; or leasing, perhaps
// with leaseRead.
// Any mix except auth, authLease or authAdmin may also run maint, moveLeader, health and downgrade.
func RandomWorkloads(sz Sizes) []Workload {
	var ws []Workload
	switch rand.IntN(14) {
	case 0, 1:
		ws = append(ws, Workload{Kind: deployment.KV, Clients: sz.KVClients, Ops: sz.KVOps})
	case 2:
		ws = append(ws, Workload{Kind: deployment.Watch, Clients: sz.Writers, Ops: sz.WriterOps})
	case 3:
		ws = append(ws, Workload{Kind: deployment.Cache, Clients: sz.Writers, Ops: sz.CacheOps})
	case 4, 5:
		for len(ws) == 0 {
			if rand.IntN(2) == 0 {
				ws = append(ws, Workload{Kind: deployment.Compact})
			}
			if rand.IntN(2) == 0 {
				ws = append(ws, Workload{Kind: deployment.PutGet})
			}
			if rand.IntN(2) == 0 {
				ws = append(ws, Workload{Kind: deployment.Durable, Clients: sz.DurablePuts})
			}
			if rand.IntN(2) == 0 {
				ws = append(ws, Workload{Kind: deployment.Naming})
			}
			if rand.IntN(2) == 0 {
				ws = append(ws, Workload{Kind: deployment.Mirror})
			}
			if rand.IntN(2) == 0 {
				ws = append(ws, Workload{Kind: deployment.STM, Clients: sz.STMLoops, Ops: sz.STMRounds})
			}
			if rand.IntN(2) == 0 {
				ws = append(ws, Workload{Kind: deployment.Kube})
			}
		}
	case 6:
		return []Workload{{Kind: deployment.Auth}}
	case 7:
		return []Workload{{Kind: deployment.AuthLease}}
	case 13:
		ws = append(ws, Workload{Kind: deployment.Quota})
	case 9:
		return []Workload{{Kind: deployment.AuthAdmin}}
	case 8:
		for len(ws) == 0 {
			if rand.IntN(2) == 0 {
				ws = append(ws, Workload{Kind: deployment.LeaseRead})
			}
			if rand.IntN(2) == 0 {
				ws = append(ws, Workload{Kind: deployment.LeaseCatchup})
			}
			if rand.IntN(2) == 0 {
				ws = append(ws, Workload{Kind: deployment.LeaseExpiry})
			}
		}
		return withMaint(ws, sz)
	case 10:
		ws = append(ws, Workload{Kind: deployment.Locks})
	case 11:
		ws = append(ws, Workload{Kind: deployment.Recipes})
	case 12:
		ws = append(ws, Workload{Kind: deployment.Leasing, Clients: sz.LeasingLoops, Ops: sz.LeasingRounds})
	}
	if rand.IntN(2) == 0 {
		ws = append(ws, Workload{Kind: deployment.LeaseRead})
	}
	return withMaint(ws, sz)
}

// withMaint is ws, perhaps with the maint, the moveLeader, the health and the downgrade workload (of the sizes sz) added:
// they write no key, so they run beside every workload but the ones that run alone.
func withMaint(ws []Workload, sz Sizes) []Workload {
	if rand.IntN(2) == 0 {
		ws = append(ws, Workload{Kind: deployment.Maint, Clients: sz.MaintLoops, Ops: sz.MaintRounds})
	}
	if rand.IntN(2) == 0 {
		ws = append(ws, Workload{Kind: deployment.MoveLeader, Clients: sz.MoveLoops, Ops: sz.MoveRounds})
	}
	if rand.IntN(2) == 0 {
		ws = append(ws, Workload{Kind: deployment.Health, Clients: sz.HealthLoops, Ops: sz.HealthRounds})
	}
	if rand.IntN(2) == 0 {
		ws = append(ws, Workload{Kind: deployment.Downgrade, Ops: sz.DowngradeRounds})
	}
	return ws
}

// randomCfg is a random supported server configuration for the workloads ws: the token provider
// exactly if a workload needs it; the compactor off, in revision mode or in periodic mode (not beside
// compact); a small quota exactly for the quota workload; snapshots often or rarely.
func randomCfg(ws []Workload) ServerCfg {
	var c ServerCfg
	auth, compact := false, false
	for _, w := range ws {
		auth = auth || deployment.NeedsAuth(w.Kind)
		compact = compact || w.Kind == deployment.Compact
	}
	c.Auth = auth
	switch rand.IntN(4) {
	case 1:
		c.CompactorMode, c.Retention = deployment.CompactorRevision, pick[int64](1, 10, 1000)
	case 2:
		if !compact {
			c.CompactorMode, c.Retention = deployment.CompactorPeriodic, pick(int64(10*time.Millisecond), int64(time.Second))
		}
	}
	for _, w := range ws {
		if w.Kind == deployment.Quota {
			c.Quota = pick[int64](256<<10, 1<<20)
		}
	}
	c.SnapCount = pick[uint64](1, 10, 100, 10000)
	c.CatchUp = pick[uint64](1, 5, 100, 1<<48)
	return c
}

// HealthPort is how far above a member's client port its health endpoints are.
const HealthPort = 1000

// HealthAddr is the health address of the member whose client address is c: the same host, HealthPort above.
func HealthAddr(c string) string {
	host, port, _ := strings.Cut(c, ":")
	p, _ := strconv.Atoi(port)
	return host + ":" + strconv.Itoa(p+HealthPort)
}

// RandomDeployment is a random well-formed deployment of k members at the addresses addr(i)
// (peer and client; its health endpoints on the client address's host, port HealthPort above the client
// port), its names and token tagged by tag, with the workloads ws (RandomWorkloads)
// and their client machines' addresses nodes (nodes[j]: deployment.NodeCount(ws[j]) of them): a
// random server configuration for ws, a defrag mode per member, and the first token tag-<n> whose member ids pass
// WellFormed's condition 3.
func RandomDeployment(tag string, k int, addr func(i int) (peer, client string), ws []Workload, nodes [][]string) (Deployment, error) {
	d := Deployment{Cfg: randomCfg(ws), Workloads: ws, Nodes: nodes}
	for i := 0; i < k; i++ {
		p, c := addr(i)
		d.Members = append(d.Members, Member{Name: fmt.Sprintf("%s-%d", tag, i), Peer: p, Client: c, BlockingDefrag: pick(false, true), Health: HealthAddr(c)})
	}
	for n := 0; n < 1000; n++ {
		d.Token = fmt.Sprintf("%s-%d", tag, n)
		if deployment.IdsOk(d) {
			break
		}
	}
	return d, WellFormed(d)
}
