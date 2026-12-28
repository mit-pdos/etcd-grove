// Package deployment is etcd_safe's deployment (notes/etcd-dist-plan.md, §11.2): the cluster, its
// server configuration and its workloads with their client machines' addresses (Lean: Deployment,
// in Proof/.../examples/etcd/dist/TopLevelDefs.lean), and WellFormed, the check every machine's
// program makes first (Lean: Deployment.WellFormed). Every machine receives the whole deployment and
// its own index (server.MainDeployment, client.MainDeployment, client.NodeDeployment) and returns at
// once if WellFormed fails, so that the Lean statement needs no premise about the deployment.
package deployment

import (
	"fmt"
	"strconv"
	"strings"

	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/etcdserver/api/membership"
)

// Kind is a workload's kind (Lean: Workload's constructors, in this order).
type Kind int

const (
	KV           Kind = iota // txnlinfaultsN's workload: concurrent clients, porcupine (txnlin's model)
	Watch                    // partition.MainWatch's: a watch from revision 1 and writers (etcdstart.Check)
	Cache                    // cache's: etcd's watch cache over the client (cachekv's checks)
	Compact                  // compactwatch's rounds: Put, explicit Compact, latest and old Gets; watches
	PutGet                   // compacted's Put then Get, in rounds
	Auth                     // authN's set-up, barriers, four principals and checks
	AuthLease                // authlease's lease rows of auth
	LeaseRead                // leaseN's Leases/TimeToLive reads at every member
	LeaseCatchup             // leasecatchup's grant, fillers and listing (no cut: the network's)
	LeaseExpiry              // leaseexpiryN's shortest leases, polled until gone, listed once more
	Durable                  // restartN's check over gRPC: acknowledged Puts present, at version 1
	Maint                    // maintenance: defragmentation, HashKV agreement across members, no CORRUPT alarm
	AuthAdmin                // runtime auth administration: grants, revocations, password change, auth toggled; revoked access refused (#101 item 6)
	Locks        Kind = 13   // two sessions contend for a mutex and an election
	MoveLeader   Kind = 14   // leader transfer: Status finds the leader, MoveLeader to another voter; no check of its own (#101 item 10; 12 is authAdmin's, item 6, and 13 Locks', item 9)
	Naming       Kind = 15   // service endpoints registered, removed and resolved with client/v3/naming, checked against its writes (#102 item 7)
	Mirror       Kind = 16   // client/v3/mirror's copy of a prefix, compared with Gets at its revisions (#102 item 8; 15 is naming's, item 7)
	Health       Kind = 17   // the members' health endpoints: a healthy quorum check means a caught-up member, the local checks never fail (#102 item 9; 15 is naming's, item 7, and 16 mirror's, item 8)
	Recipes      Kind = 19   // queue, barrier and reader/writer handoffs (18 reserved for downgrade)
	STM          Kind = 20   // transfers between accounts by client/v3/concurrency's STM: the total never changes (#102 item 13; 18, 19 and 22 are other proposals')
	Leasing      Kind = 21   // client/v3/leasing: a client's cached Gets of the keys it holds, compared with the store (#102 item 14; 18, 19 and 22 are reserved, 20 is STM's, item 13)
	Kube         Kind = 22   // client/v3/kubernetes: concurrent optimistic puts and deletes, lists, pages and counts (#102 item 15)
	Quota        Kind = 23   // a small backend quota filled: writes refused while the NOSPACE alarm is on, then space freed and the alarm disarmed (#102 item 16)
)

// kindNames are the kinds' names, in the kinds' order (a function, not a package variable: the
// package has no state to initialize).
func kindNames() []string {
	return []string{"kv", "watch", "cache", "compact", "putget", "auth", "authLease",
		"leaseRead", "leaseCatchup", "leaseExpiry", "durable", "maint", "authAdmin", Locks: "locks", MoveLeader: "moveLeader", Naming: "naming", Mirror: "mirror", Health: "health", Recipes: "recipes", STM: "stm", Leasing: "leasing", Kube: "kube", Quota: "quota"}
}

// String is the kind's name (the Lean constructor's).
func (k Kind) String() string {
	if k < 0 || int(k) >= len(kindNames()) || kindNames()[k] == "" {
		return "unknown"
	}
	return kindNames()[k]
}

// Workload is one workload and its parameters (Lean: Workload; a kind without parameters in Lean
// ignores Clients and Ops).
type Workload struct {
	Kind    Kind
	Clients int // KV: concurrent clients; Watch, Cache: writers; Durable: Puts (at most MaxDurable); Maint, MoveLeader, Health, STM, Leasing: concurrent loops
	Ops     int // KV: operations per client; Watch, Cache: Puts per writer; Maint, MoveLeader, Health, STM, Leasing: rounds per loop
}

// MaxQuota is the largest quota etcd suggests (storage.MaxQuotaBytes).
const MaxQuota = 8 << 30

// MaxDurable bounds the durable workload's Puts (restartN's keys: one byte after the prefix).
const MaxDurable = 256

// AuthPrincipals is the auth workload's client machines: one per principal, len(authwork.Principals())
// (examples/etcd/auth; checked by examples/etcd/dist's TestNodeCount).
const AuthPrincipals = 4

// NodeCount is how many client machines a workload has (Lean: Workload.nodeCount; 0: it runs on
// its orchestrator machine alone).
func NodeCount(w Workload) int {
	switch w.Kind {
	case KV, Watch, Cache:
		return w.Clients
	case Auth:
		return AuthPrincipals
	}
	return 0
}

// The auto-compactor's modes (etcd's --auto-compaction-mode, v3compactor.ModeRevision and
// ModePeriodic).
const (
	CompactorRevision = "revision"
	CompactorPeriodic = "periodic"
)

// MaxMembers bounds the cluster's size and MaxLen every address and the token (in bytes), so that
// the strings etcd builds from them (a member's peer URLs joined, the initial cluster's
// "name=http://peer" list) stay far below strings.Join's length bound (Lean: typed.maxMembers,
// typed.maxLen). MaxMembers is also the interim bootstrap axiom's bound on the initial cluster
// (Lean: bootstrap.wp_proof_dist). MaxNameLen bounds every member name (Lean: typed.maxNameLen): the member's data
// directory "<name>.etcd" and its WAL area's paths must fit in a path component (255 bytes); the
// proof's bound is 200.
const (
	MaxMembers = 1000
	MaxLen     = 255
	MaxNameLen = 200
)

// Member is a member of a deployment (Lean: Member). BlockingDefrag turns etcd's NonBlockingDefrag
// feature gate off at this member (false, etcd's default: on), so that a cluster may mix the two
// defragmentation paths. Health is the address of the member's health endpoints (/health, /livez, /readyz),
// served as etcd serves them at --listen-metrics-urls; empty (etcd's default): not served.
// StopAfter, if positive, stops the member gracefully
// (EtcdServer.Stop) that many nanoseconds after its first start is ready, before it serves clients;
// the machine's next crash restarts it from its files, and a restart never stops.
type Member struct {
	Name           string
	Peer           string
	Client         string
	BlockingDefrag bool
	Health         string
	StopAfter      int64
}

// ServerCfg is the server configuration, the same at every member (Lean: ServerCfg; its compactor
// is off when Retention is 0, otherwise CompactorMode's with Retention).
type ServerCfg struct {
	CompactorMode string // CompactorRevision or CompactorPeriodic
	Retention     int64  // revisions (revision mode) or nanoseconds (periodic); 0: no auto-compactor
	SnapCount     uint64
	CatchUp       uint64
	Auth          bool
	// etcd's corruption checks: CorruptCheckTime is the period of the leader's KV hash check against
	// its followers (etcd's --corrupt-check-time; 0: off), CompactHashCheckTime the period of the
	// leader's check of the compaction hashes (etcd's --compact-hash-check-time, with the
	// CompactHashCheck feature gate on; 0: the gate off), both in nanoseconds; InitialCorruptCheck is
	// the InitialCorruptCheck feature gate (a restarting member compares its hash with its peers'
	// before it starts).
	CorruptCheckTime     int64
	CompactHashCheckTime int64
	InitialCorruptCheck  bool
	Quota                int64 // the bytes a member's database may take (etcd's --quota-backend-bytes); 0: etcd's default, 2 GiB
}

// Deployment is a cluster and its workloads (Lean: Deployment): the members, in the initial
// cluster's order, the token, the server configuration, the workloads (each run by an orchestrator
// machine), and, per workload, its client machines' addresses (Nodes[j], NodeCount(Workloads[j])
// of them).
type Deployment struct {
	Members   []Member
	Token     string
	Cfg       ServerCfg
	Workloads []Workload
	Nodes     [][]string
	// Discovery, if not empty, are the members of a second etcd cluster, on machines of their own, that
	// serves as etcd's discovery service (--discovery-endpoints): Members are then not given their
	// cluster (--initial-cluster), each registers itself there and learns the others; Token is their
	// discovery token, and DiscoveryToken the second cluster's own token.
	Discovery      []Member
	DiscoveryToken string
}

// String describes d for the logs.
func (d Deployment) String() string {
	var ws []string
	for _, w := range d.Workloads {
		s := w.Kind.String()
		if w.Clients != 0 {
			s += fmt.Sprintf("(%d,%d)", w.Clients, w.Ops)
		}
		ws = append(ws, s)
	}
	comp := "off"
	if d.Cfg.Retention != 0 {
		comp = d.Cfg.CompactorMode + " " + strconv.FormatInt(d.Cfg.Retention, 10)
	}
	disc := ""
	if len(d.Discovery) > 0 {
		disc = fmt.Sprintf(" found by discovery (%d members)", len(d.Discovery))
	}
	return fmt.Sprintf("%d members%s, compactor %s, snapshots %d/%d, auth %v; workloads %s",
		len(d.Members), disc, comp, d.Cfg.SnapCount, d.Cfg.CatchUp, d.Cfg.Auth, strings.Join(ws, " "))
}

// Endpoints are the members' client addresses, in the members' order (the clients' eps).
func (d Deployment) Endpoints() []string {
	var eps []string
	for _, m := range d.Members {
		eps = append(eps, m.Client)
	}
	return eps
}

// DiscoveryService is the cluster of d's discovery service as a deployment of its own: no workload,
// auth off, no compactor, etcd's default snapshot settings.
func (d Deployment) DiscoveryService() Deployment {
	return Deployment{Members: d.Discovery, Token: d.DiscoveryToken,
		Cfg: ServerCfg{SnapCount: 10000, CatchUp: 5000}}
}

// HealthEndpoints are the members' health addresses, in the members' order.
func (d Deployment) HealthEndpoints() []string {
	var eps []string
	for _, m := range d.Members {
		eps = append(eps, m.Health)
	}
	return eps
}

// Stops says of each member, in the members' order, whether its program may stop gracefully
// (server.MainLogger's condition).
func (d Deployment) Stops() []bool {
	var stops []bool
	for _, m := range d.Members {
		stops = append(stops, m.StopAfter > 0)
	}
	return stops
}

// Node is the n-th client machine of d (Lean: Deployment.nodeList's n-th entry: in the workloads'
// order, then by index within the workload): its workload's index j, its index c among the
// workload's client machines, and its address d.Nodes[j][c]; ok is false if d has no n-th client
// machine.
func (d Deployment) Node(n int) (j int, c int, ok bool) {
	if n < 0 {
		return 0, 0, false
	}
	for j := 0; j < len(d.Workloads) && j < len(d.Nodes); j++ {
		if n < len(d.Nodes[j]) {
			return j, n, true
		}
		n -= len(d.Nodes[j])
	}
	return 0, 0, false
}

// The workload predicates (Lean: Workload.writesKeys, needsSoleWriter, alone, needsAuth,
// grantsLeases).
func writesKeys(k Kind) bool {
	return k != LeaseRead && k != LeaseCatchup && k != LeaseExpiry && k != Maint && k != MoveLeader && k != Health
}
func needsSoleWriter(k Kind) bool {
	return k == KV || k == Watch || k == Cache || k == Auth || k == AuthLease || k == Quota
}
func alone(k Kind) bool { return k == Auth || k == AuthLease || k == AuthAdmin }

// NeedsAuth says whether a workload of kind k needs the simple token provider (Lean:
// Workload.needsAuth).
func NeedsAuth(k Kind) bool { return alone(k) }
func grantsLeases(k Kind) bool {
	return k == AuthLease || k == LeaseCatchup || k == LeaseExpiry || k == Locks || k == Recipes || k == Leasing
}

// compatible is Lean's Compatible (the kinds known: WellFormed checks them first). A kind that
// needs a sole writer (review F1; quota, whose alarm stops every write), or grants leases, runs beside no workload that writes keys (the
// latter decided 2026-11-26, notes/etcd-dist-plan.md §27.7 Q2: a cluster that grants leases keeps the
// store's ghost state whole, so no client holds a share of it to write with; the single-process
// etcd_safe ran every driver on a cluster of its own, so no lease grant met another's key writes).
func compatible(ws []Workload) bool {
	seen := map[Kind]bool{}
	for _, w := range ws {
		if seen[w.Kind] {
			return false
		}
		seen[w.Kind] = true
		if alone(w.Kind) && len(ws) != 1 {
			return false
		}
	}
	for i, w := range ws {
		if !needsSoleWriter(w.Kind) && !grantsLeases(w.Kind) {
			continue
		}
		for j, x := range ws {
			if i != j && writesKeys(x.Kind) {
				return false
			}
		}
	}
	return true
}

// boundsOk is Lean's Workload.BoundsOk (Lean's parameters are naturals: none negative here).
func boundsOk(w Workload) bool {
	c, o := w.Clients, w.Ops
	switch w.Kind {
	case KV:
		return 0 <= c && c < 1<<31 && 0 <= o && (c == 0 || o <= (1<<60-1)/c)
	case Watch, Cache:
		return 0 <= c && c < 1<<31 && 0 <= o && (c == 0 || o <= (1<<62-1)/c)
	case Durable:
		return 0 <= c && c <= MaxDurable
	case Maint, MoveLeader, Health, STM, Leasing:
		return 0 <= c && c < 1<<31 && 0 <= o
	}
	return true
}

// nameOk is Lean's nameOk: nonempty, ASCII letters, digits and '-'.
func nameOk(n string) bool {
	if n == "" {
		return false
	}
	for _, c := range []byte(n) {
		if !('0' <= c && c <= '9' || 'A' <= c && c <= 'Z' || 'a' <= c && c <= 'z' || c == '-') {
			return false
		}
	}
	return true
}

// AddrOk is the net extension's addrOk (Lean: Net.addrOk): a canonical a.b.c.d:p, the first octet
// 1-223, the port 1-65535 outside Linux's ephemeral range. kvnet.AddrOk's code, copied (kvnet is a
// module of its own), with its decimal helper, so that its proof is reused.
func AddrOk(a string) bool {
	var parts [5]string
	n := 0
	start := 0
	for i := 0; i <= len(a); i++ {
		end := i == len(a)
		if end || a[i] == '.' || a[i] == ':' {
			// three dots, then one colon, in that order
			if n >= 5 || (!end && a[i] == '.' && n >= 3) || (!end && a[i] == ':' && n != 3) || (end && n != 4) {
				return false
			}
			parts[n] = a[start:i]
			n++
			start = i + 1
		}
	}
	var v [5]uint64
	for i := 0; i < 5; i++ {
		x, ok := decimal(parts[i], 65535)
		if !ok {
			return false
		}
		v[i] = x
	}
	return 1 <= v[0] && v[0] < 224 && v[1] <= 255 && v[2] <= 255 && v[3] <= 255 &&
		1 <= v[4] && (v[4] < 32768 || 60999 < v[4])
}

// decimal is the value of s as a canonical decimal numeral (digits, at least one, no leading
// zero), at most max; false otherwise.
func decimal(s string, max uint64) (uint64, bool) {
	if len(s) == 0 || len(s) > 5 || (len(s) > 1 && s[0] == '0') {
		return 0, false
	}
	n := uint64(0)
	for i := 0; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return 0, false
		}
		n = n*10 + uint64(s[i]-'0')
	}
	return n, n <= max
}

// memberIDs are the member ids etcd computes for d's cluster (Lean: Deployment.ids, memberId):
// membership.NewMember's, from the member's one peer URL as server.Config builds it (http://Peer)
// and the token, as bootstrap does; in the members' order.
func memberIDs(d Deployment) []uint64 {
	var ids []uint64
	for _, m := range d.Members {
		u := types.URLs{{Scheme: "http", Host: m.Peer}}
		ids = append(ids, uint64(membership.NewMember(m.Name, u, d.Token, nil).ID))
	}
	return ids
}

// RaftIdOk says whether raft accepts id as a node's id: raft v3.7's Config.validate refuses an id
// that IsLocalMsgTarget names, LocalAppendThread (math.MaxUint64) and LocalApplyThread
// (math.MaxUint64-1), and StartNode panics on its error. (Exported for TestWellFormed: a deployment
// with such a member id would need a SHA-1 preimage.)
func RaftIdOk(id uint64) bool {
	return id != 1<<64-1 && id != 1<<64-2
}

// IdsOk is WellFormed's condition 3: the member ids' 16 low bits distinct and nonzero, and, if a
// workload grants leases, their 15 low bits distinct (Lean: leaseIdsApart); every id one raft
// accepts (RaftIdOk).
func IdsOk(d Deployment) bool {
	ids := memberIDs(d)
	grants := false
	for _, w := range d.Workloads {
		grants = grants || grantsLeases(w.Kind)
	}
	low16, low15 := map[uint64]bool{}, map[uint64]bool{}
	for _, id := range ids {
		a, b := id&0xffff, id&0x7fff
		if a == 0 || !RaftIdOk(id) || low16[a] || (grants && low15[b]) {
			return false
		}
		low16[a], low15[b] = true, true
	}
	return true
}

// WellFormed is Lean's Deployment.WellFormed: d's cluster is (clusterWellFormed), and so is its
// discovery service (DiscoveryOk).
func WellFormed(d Deployment) error {
	if err := clusterWellFormed(d); err != nil {
		return err
	}
	return DiscoveryOk(d)
}

// DiscoveryOk is WellFormed's condition on the discovery service: there is none (and no token for it),
// or its cluster is well formed on its own, shares no address with d's machines, and d's token, which
// is part of the keys the members register under (path.Join), is a plain name.
func DiscoveryOk(d Deployment) error {
	if len(d.Discovery) == 0 {
		if d.DiscoveryToken != "" {
			return fmt.Errorf("a discovery token without a discovery service")
		}
		return nil
	}
	if err := clusterWellFormed(d.DiscoveryService()); err != nil {
		return err
	}
	if !nameOk(d.Token) {
		return fmt.Errorf("discovery token %q", d.Token)
	}
	used := map[string]bool{}
	for _, m := range d.Members {
		used[m.Peer], used[m.Client], used[m.Health] = true, true, true
	}
	for _, ns := range d.Nodes {
		for _, a := range ns {
			used[a] = true
		}
	}
	for _, m := range d.Discovery {
		if used[m.Peer] || used[m.Client] || m.Health != "" && used[m.Health] {
			return fmt.Errorf("discovery member %q: a repeated address", m.Name)
		}
	}
	return nil
}

// clusterWellFormed is the condition on one cluster and its workloads (clause by clause, numbered as in Lean), with the
// bounds of the workloads (Workload.BoundsOk) and of the server configuration (ServerCfg.Supported):
// nil if d is well formed, otherwise the first clause it fails. (Its messages format a kind as
// int(w.Kind) under %d: fmt calls no method of a basic-typed argument, which the proof's model of fmt
// needs.)
func clusterWellFormed(d Deployment) error {
	// 1. a member, at most MaxMembers; the names valid, distinct, of at most MaxNameLen bytes
	if len(d.Members) == 0 || len(d.Members) > MaxMembers {
		return fmt.Errorf("%d members", len(d.Members))
	}
	names := map[string]bool{}
	for _, m := range d.Members {
		if !nameOk(m.Name) || len(m.Name) > MaxNameLen || names[m.Name] {
			return fmt.Errorf("member name %q", m.Name)
		}
		names[m.Name] = true
	}
	// 5 (first): every workload of a kind Lean has (Workload's constructors), within its bounds
	for _, w := range d.Workloads {
		if w.Kind < 0 || int(w.Kind) >= len(kindNames()) || kindNames()[w.Kind] == "" {
			return fmt.Errorf("unknown workload kind %d", int(w.Kind))
		}
		if !boundsOk(w) {
			return fmt.Errorf("workload kind %d: bounds", int(w.Kind))
		}
	}
	// 2. every address valid (Deployment.addrs: the members' peer, client and health addresses (if not empty), then the
	// client machines'), of at most MaxLen bytes, all distinct; each workload has its NodeCount client machines
	if len(d.Nodes) != len(d.Workloads) {
		return fmt.Errorf("client machines: %d lists for %d workloads", len(d.Nodes), len(d.Workloads))
	}
	addrs := map[string]bool{}
	addr := func(a string) error {
		if len(a) > MaxLen || !AddrOk(a) || addrs[a] {
			return fmt.Errorf("address %q", a)
		}
		addrs[a] = true
		return nil
	}
	for _, m := range d.Members {
		if err := addr(m.Peer); err != nil {
			return err
		}
		if err := addr(m.Client); err != nil {
			return err
		}
		if m.Health != "" {
			if err := addr(m.Health); err != nil {
				return err
			}
		}
	}
	for j, w := range d.Workloads {
		if len(d.Nodes[j]) != NodeCount(w) {
			return fmt.Errorf("workload kind %d: %d client machines, not %d", int(w.Kind), len(d.Nodes[j]), NodeCount(w))
		}
		for _, a := range d.Nodes[j] {
			if err := addr(a); err != nil {
				return err
			}
		}
	}
	// 3. the member ids
	if !IdsOk(d) {
		return fmt.Errorf("member ids")
	}
	// 4. the token, of at most MaxLen bytes; the server configuration supported
	if d.Token == "" || len(d.Token) > MaxLen {
		return fmt.Errorf("empty token")
	}
	c := d.Cfg
	if c.SnapCount < 1 || c.CatchUp < 1 {
		return fmt.Errorf("snapshot settings")
	}
	if c.Retention != 0 && !(c.CompactorMode == CompactorRevision && c.Retention >= 1 ||
		c.CompactorMode == CompactorPeriodic && c.Retention >= 10) {
		return fmt.Errorf("compactor")
	}
	// the corruption checks' periods: 0 (off) or positive (time.NewTicker panics on a negative
	// period, and etcd refuses a compact hash check period that is not positive)
	if c.CorruptCheckTime < 0 || c.CompactHashCheckTime < 0 {
		return fmt.Errorf("corruption check periods")
	}
	if c.Quota < 0 || c.Quota > MaxQuota {
		return fmt.Errorf("quota")
	}
	// 5. compatible; the token provider exactly where a workload needs it; no compact under the
	// periodic compactor
	if !compatible(d.Workloads) {
		return fmt.Errorf("workloads not compatible")
	}
	needed, fills := false, false
	for _, w := range d.Workloads {
		if NeedsAuth(w.Kind) {
			if !c.Auth {
				return fmt.Errorf("workload kind %d needs the token provider", int(w.Kind))
			}
			needed = true
		}
		fills = fills || w.Kind == Quota
		// the health workload asks every member
		if w.Kind == Health {
			for _, m := range d.Members {
				if m.Health == "" {
					return fmt.Errorf("the health workload with a member serving no health endpoint")
				}
			}
		}
		if w.Kind == Compact && c.Retention != 0 && c.CompactorMode == CompactorPeriodic {
			return fmt.Errorf("compact under the periodic compactor")
		}
	}
	// a quota of its own exactly where the quota workload fills it: the others run with etcd's default
	if fills != (c.Quota != 0) {
		return fmt.Errorf("a quota exactly with the quota workload")
	}
	// the token provider only with a workload that needs it (auth, authLease and authAdmin, which run alone;
	// decided 2026-11-26, notes/etcd-dist-plan.md §27.7 Q1: the other workloads are proved with auth
	// off, as in the single-process etcd_safe, where auth was on only in the auth drivers' own clusters)
	if c.Auth && !needed {
		return fmt.Errorf("the token provider without a workload that needs it")
	}
	return nil
}
