/- Lean-first (no Rocq counterpart).

# `k8s/dist`: the distributed Kubernetes theorem

**One statement**, `k8s_robust_nocrash.spec` (`k8s_safe_nocrash`, no machine crashing), over etcd-dist's
fixed bundle `etcdNetExts` (`[idIssueExt, fsExt at etcdFsSem, netExt, reflectExt]`).

**For every deployment** of one etcd cluster and the two Kubernetes workloads over it (Go's
`dist.Deployment`, `examples/k8s/dist`) -- `k ≥ 1` members, each running etcd-dist's
`examples/etcd/dist/server` on a machine of its own; the **store** workload: an orchestrator machine and
`Apiservers` API server machines, each Kubernetes' etcd3 storage (`storage/etcd3`) over a kubernetes client of
its own to the cluster, the orchestrator making the driver's clients' operations at them (`remote.Do`) and
checking the history; the **compactor** workload: an orchestrator machine and `CompactorMachines` client
machines (a writer, API servers with a compactor of their own, one process of API servers sharing one),
the orchestrator checking each API server's compactor log -- all machines **never crashing** -- **in every
execution** of Perennial's distributed semantics (any interleaving, every fault the net extension allows:
bytes delayed, a direction cut at any read or write, a dial refused; a partition is such an execution) of
fewer than `etcdSteps` (`2 ^ 48`) steps along which every machine keeps fewer than `etcdThreads`
(`2 ^ 28`) live threads, **no thread of any machine is stuck or has an unrecovered panic**.

**What panics** (the properties, stated in Go):
- the store's orchestrator (`RunStore`): porcupine finding the history not linearizable against the
  driver's model with foreign revisions (`etcd3.SharedModel`: the compactor workload writes and compacts
  the same cluster); a "compacted" error on an operation at no old revision. (`RunStore` does not run
  Kubernetes' own checker, and no theorem relates it to this history: the dist wire carries no `Raw`
  response, which that checker reads; ledger "2026-11-30 · D3" in `notes/specs-only/ledger.md`);
- the compactor's orchestrator (`RunCompactor`, `compactor.CheckLog`): an API server's compactor
  revision decreasing, or running ahead of the cluster's.
A porcupine check that times out (`CheckTimeout`) ends without a verdict, a safe run: such a run checks
nothing. An API server machine whose store cannot be made returns; its clients' calls then fail at the
orchestrator, as calls to an unreachable machine do.

**The two bounds** are etcd-dist's (`Robust`'s; etcd-dist's `TopLevelDefs.lean`): `etcdThreads = 2 ^ 28`,
a bound on the execution, which the specs' thread pools are capped by; `etcdSteps = 2 ^ 48`, the cap on
the proofs' time receipts set by the server's lifetime counters (`idutil`'s 48-bit request ids, the mvcc
store's changes, the auth store's fuel). The k8s side's own caps (`2 ^ 30` threads, `2 ^ 63` receipts, the
store's revisions below `2 ^ 61`) are above them; the workload's operation count
(`Clients·Ops + Watchers·WOps < 2 ^ 48`) is checked in Go.

**The deployment is not a premise.** Every k8s machine's program receives the whole deployment as a Go
value and checks it first (Go's `dist.WellFormed`: the cluster etcd-dist's well-formed deployment with no
auth, no etcd compactor and no etcd workload; the workloads' kinds and bounds; every client machine
address valid, distinct and apart from the members'), the members the cluster (`deployment.WellFormed`),
returning at once if it fails; `TestWellFormed` and `TestDist` show the check passes on random
deployments, refuses malformed ones, and the real path runs.

**The backend quota: a real limit of the deployment** (2026-12-02, Upamanyu's review). `dist.WellFormed`
also refuses a deployment whose workloads could fill a member's backend: it requires fewer than `2 ^ 20`
compactor rounds and `Clients·Ops + Rounds·8400 < 2 ^ 19 - 2 ^ 16` (`quotaWrites`). The derivation (the Go
comment on `quotaWrites`, `deploy.go`): etcd's default space quota `storage.DefaultQuotaBytes` = 2 GiB (the
cluster sets no `QuotaBackendBytes`), at most one 4 KiB bbolt page per write (the largest write, a store
object of at most 26 key and 33 value bytes, is under 160 bytes in bbolt), `2 ^ 16` pages reserved for
bbolt's fixed pages, the pages pending reuse and the cluster's own keys; at most one write per store
operation (watchers write nothing) and, per compactor round, the writer's 400 Puts and one
`compact_rev_key` Txn per compaction, each of the 4 compactors compacting at most once per 20 ms interval
during an API server's 40 s call (8400). Larger workloads are outside what the theorem covers: their
programs return at once.

**The premises**, classified (all etcd-dist's, at the deployment's cluster):
- *start states*: `ServerStart` (a member's files as on disk, its data directory and WAL area empty) and
  `ClientStart` (`FsInit`) for the orchestrators and the client machines. The rest of the start (fresh
  processes, no listener, no connection) is `Robust`'s own;
- *bootstrap's log*, `BootFacts d.cluster boot` (pure): the node API's bootstrap log of the peers and
  contexts Go computes from the cluster;
- *environment and workload*, `EtcdEnv d.cluster`: opaque propositions about the run (`backendUnderQuota`,
  `grpcRepliesFit`, ...); here their workload is the k8s workloads' writes and replies;
- *`ETCD_VERIFY` off*, `EtcdVerifyOff`; *`GODEBUG` `fips140` unset or `off`*, `Hfips`, a condition on the
  machines' initial state, written plainly (Go reads it once, at `crypto/internal/fips140`'s `init`,
  which raft's `crypto/rand` import reaches; another value panics there or turns on FIPS 140-3 mode,
  which the models do not describe; and `crypto/sha1`, with which the deployment checks compute the
  member ids, panics in `fips140=only` mode);
- the instance binders: the Goose translations' `Assumptions` classes of the two programs' packages
  (`examples/etcd/dist/server`'s and `examples/k8s/dist`'s, which include their imports' classes) and
  the `log` model.

No function contract is a premise: each is a per-function axiom in the function's own file, or a
theorem.

**What the semantics assumes** (not premises): the file extension at `etcdFsSem` (no file operation fails
with an I/O error, no `flock`/`mmap` error); the request ids' issue record of `idIssueExt` (no machine
crashes here, so no restart's generator is in question); the feature gates' environment assumption
(`Proof/k8s_io/apiserver/pkg/util/feature/Gate.lean`).

**Not covered**: crashes (members crashing); auth; etcd's own compactor; a timed-out check.

**Trusted gap**: the test's machine processes (`dist_test.go`'s `k8s FILE.json` entry, etcd-dist's
`cmd/server`) parse a JSON file the harness writes from the deployment; the parsing is not
translated, so the boot programs are the entry points applied to the deployment's Go value.

**The statements' definitions** are in this file, above the statements (KC-5, 2026-12-01: moved verbatim
from the former `Proof/.../examples/k8s/dist/TopLevelDefs.lean`): the deployment as the programs receive
it (a Go value: `Deployment`, `deploymentLit`), the machines and their boot programs (`orchProg`,
`nodeProg`, `machines`, `members`, `others`) and the counts of machines (`orchCount`,
`Deployment.nodeCount`). The members' programs and the bounds are etcd-dist's
(`Spec/.../examples/etcd/dist/Deployment.lean`); its start states, bootstrap log and environment premises,
which the no-crash statement names, are still in `Proof/.../examples/etcd/dist/TopLevelDefs.lean`.

**The orchestrators' observer**: the statement's orchestrator machines run `dist.Orchestrator d j`,
which is `MainDeployment d j` with the empty observer (`Ready` doing nothing, no `History`). The Go
test harness (`dist_test.go`, `nonvacuity_test.go`) calls `MainDeployment` with an observer of its
own, to start the faults once set-up is done and to dump or count the store's history; the observer
is told things outside what the orchestrator checks, and is not part of the verified program.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.TopLevelDefs
public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.k8s.dist
public import Proof.runtime.Start
public import Proof.go_etcd_io.etcd.client.pkg.v3.verify.Env
public import Net.Statement.DistDeploy
public import GooseLang.Ext.Net.Ghost
public import GooseLang.Ext.Fs.Ghost
public import GooseLang.Ext.Fs.FsOf
public import GooseLang.Ext.IdIssue.Specs
public import Robustness.Statement
public import Perennial.TrustedCode.crypto.fips140

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

/-! ## The deployment, as the programs receive it (Go's `dist.Deployment`, field by field)

These structures mirror `examples/k8s/dist`'s types field for field (Go's `int` as `w64`), and
`deploymentLit` is the composite literal of that value. Which deployments are well formed is the
programs' business (Go's `dist.WellFormed`); its Lean vocabulary is the proofs' (`DeploymentDefs.lean`). -/

/-- Go's `dist.Workload` (`dist.go`): its kind (`dist.Kind`, an `int`: `Store` 0, `Compactor` 1) and its
sizes: the store's unary clients and their operations each, its watchers and their watches each, its API
server machines; the compactor's rounds. -/
structure Workload where
  kind : w64
  clients : w64
  ops : w64
  watchers : w64
  wops : w64
  apiservers : w64
  rounds : w64

/-- Go's `dist.Deployment` (`deploy.go`): the etcd cluster (an etcd-dist deployment, run by the members),
the store and compactor workloads over it, and their client machines' addresses. -/
structure Deployment where
  cluster : etcd_dist.Deployment
  storeW : Workload
  compW : Workload
  storeAddrs : List GoString
  compAddrs : List GoString

/-- Go's `Store` and `Compactor` (`dist.Kind`). -/
def storeKind : w64 := W64 0
def compactorKind : w64 := W64 1

/-- Go's `CompactorMachines` (`compactor.go`: `1 + comp.Servers + 1`, the writer, `comp.Servers = 3` API
servers with a compactor of their own, and the process of the shared one). -/
def compactorMachines : Nat := 1 + 3 + 1

/-- How many client machines a workload has (Go's `NodeCount`, as an integer). -/
def Workload.nodeCountZ (w : Workload) : Int :=
  if w.kind = storeKind then sint.Z w.apiservers
  else if w.kind = compactorKind then compactorMachines
  else 0

/-- **How many client machines `d` has**: Go's `NodeCount(d.StoreW) + NodeCount(d.CompW)` (the store's
API server machines, then the compactor's), `0` if negative. `Deployment.Node` names exactly these on a
well-formed deployment; on a deployment `WellFormed` refuses, every machine returns at once. -/
def Deployment.nodeCount (d : Deployment) : Nat :=
  (d.storeW.nodeCountZ + d.compW.nodeCountZ).toNat

/-- **The number of orchestrator machines**: one per workload (Go's `StoreWorkload`, `CompactorWorkload`). -/
def orchCount : Nat := 2

/-! ## The programs

Every machine's program receives the **whole deployment** as a Go value (`deploymentLit d`) and its own
index; the k8s machines first check it (Go's `dist.WellFormed`), returning at once if it fails
(`TestWellFormed`: the check passes on the test's deployments and refuses malformed ones), the members
check the cluster (etcd-dist's `deployment.WellFormed`). -/

section programs
variable [GooseExts] [GoGlobalContext]

open github_com.mit_pdos.etcd_grove.examples.k8s in
/-- **The deployment as a Go value**: the composite literal `dist.Deployment{Cluster: <the cluster's
literal, etcd_dist.deploymentLit>, StoreW: dist.Workload{Kind: …, Clients: …, Ops: …, Watchers: …,
WOps: …, Apiservers: …, Rounds: …}, CompW: …, StoreAddrs: []string{…}, CompAddrs: []string{…}}`,
field for field `d`. -/
def deploymentLit (d : Deployment) : Expr :=
  let str (s : GoString) := ElementExpression go.string (Val #s)
  let lit (t : go.GoType) (es : List keyed_element) := App (Val (GoInstruction (CompositeLiteral t))) (LiteralValue es)
  let fld (n : GoString) (t : go.GoType) (e : Expr) := KeyedElement (some (KeyField n)) (ElementExpression t e)
  let workloadE (w : Workload) := lit dist.Workload.ty
    [fld go!"Kind" dist.Kind.ty (Val #w.kind), fld go!"Clients" go.int (Val #w.clients),
     fld go!"Ops" go.int (Val #w.ops), fld go!"Watchers" go.int (Val #w.watchers),
     fld go!"WOps" go.int (Val #w.wops), fld go!"Apiservers" go.int (Val #w.apiservers),
     fld go!"Rounds" go.int (Val #w.rounds)]
  let addrsE (addrs : List GoString) := lit (go.GoType.SliceType go.string) (addrs.map (fun a => KeyedElement none (str a)))
  lit dist.Deployment.ty
    [fld go!"Cluster" github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Deployment.ty
       (etcd_dist.deploymentLit d.cluster),
     fld go!"StoreW" dist.Workload.ty (workloadE d.storeW),
     fld go!"CompW" dist.Workload.ty (workloadE d.compW),
     fld go!"StoreAddrs" (go.GoType.SliceType go.string) (addrsE d.storeAddrs),
     fld go!"CompAddrs" (go.GoType.SliceType go.string) (addrsE d.compAddrs)]

variable [GoSemanticsFunctions]

/-- **Member `i`'s machine's boot program**: etcd-dist's member program on the cluster, unchanged
(`server`'s initialization, then `server.MainDeployment(d.Cluster, i)`). -/
def serverProg (d : Deployment) (i : Nat) : Expr := etcd_dist.serverProg d.cluster i

open github_com.mit_pdos.etcd_grove.examples.k8s in
/-- **Workload `j`'s orchestrator machine's boot program** (`0` the store, `1` the compactor): `dist`'s
initialization, then `dist.Orchestrator(d, j)` (`dist.WellFormed(d)`, then `MainReady` of workload `j`
with the members' client addresses and the workload's client machines' addresses). -/
def orchProg (d : Deployment) (j : Nat) : Expr :=
  dist.initialize' #() ;;
  App (App (Val (@! dist.Orchestrator)) (deploymentLit d)) (Val #(W64 j))

open github_com.mit_pdos.etcd_grove.examples.k8s in
/-- **The `n`-th client machine's boot program** (the store's API server machines, then the compactor's
writer and API server machines): `dist`'s initialization, then `dist.NodeDeployment(d, n)`
(`dist.WellFormed(d)`, then `NodeMain`: client machine `c` of workload `j`). -/
def nodeProg (d : Deployment) (n : Nat) : Expr :=
  dist.initialize' #() ;;
  App (App (Val (@! dist.NodeDeployment)) (deploymentLit d)) (Val #(W64 n))

/-- **Every machine of the deployment**, with their start states: the members' (`σs`, in the cluster's
members' order), the two orchestrators' (`σo`), the client machines' (`σn`). -/
def machines (d : Deployment) (σs σo σn : List state) : List (Expr × state) :=
  σs.mapIdx (fun i σ => (serverProg d i, σ)) ++
  σo.mapIdx (fun j σ => (orchProg d j, σ)) ++
  σn.mapIdx (fun n σ => (nodeProg d n, σ))

end programs

open Robustness go_etcd_io.raft.v3

attribute [local instance] etcdNetExts etcdNetExtsSemantics etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSem

/-- **`k8s_safe_nocrash`** (see the file header): every deployment of an etcd cluster and of the two
Kubernetes workloads over it (the store's and the compactor's orchestrators and client machines), no
machine crashing, is robust: no thread of any machine is stuck or has an unrecovered panic. -/
def k8s_robust_nocrash.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [k8s_sem : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
    -- the deployment (checked by the programs, not a premise)
    (d : Deployment)
    -- bootstrap's log at Go's peers and contexts of the cluster; the environment premises not yet discharged
    (boot : List LogEntry) (Hbf : etcd_dist.BootFacts d.cluster boot)
    (Henv : etcd_dist.EtcdEnv d.cluster)
    -- the machines' start states: members, orchestrators, client machines
    (σs σo σn : List state) (g : GlobalState)
    (Hσs : σs.length = d.cluster.members.length ∧
      ∀ p ∈ d.cluster.members.zip σs, etcd_dist.ServerStart p.1 p.2)
    (Hσo : σo.length = orchCount ∧ ∀ σ ∈ σo, etcd_dist.ClientStart σ)
    (Hσn : σn.length = d.nodeCount ∧ ∀ σ ∈ σn, etcd_dist.ClientStart σ)
    -- `ETCD_VERIFY` off (the deployment's value of the variable enables no check)
    (HEnv : EtcdVerifyOff)
    -- the run's `fips140` GODEBUG setting unset or off (raft's `crypto/rand` initializer; `crypto/sha1`, with which the programs' checks of the
    -- deployment compute the member ids, panics in `fips140=only`)
    (Hfips : crypto.fips140.godebugFips140 = go!"" ∨
      crypto.fips140.godebugFips140 = go!"off"),
    Robust [] (machines d σs σo σn) g (threads := etcd_dist.etcdThreads) (bound := etcd_dist.etcdSteps)

/-! ## `k8s_safe`: members crash (KC-4, 2026-12-01, for review; Upamanyu's rulings on #50)

**For every deployment** `d` (Go's `dist.Deployment`, checked by every program: `dist.WellFormed`, the
members `deployment.WellFormed`; no premise on it), with the etcd members on machines that **crash and
restart** (each restart runs the member's program `serverProg` again on the files `etcdFsSem`'s crash
relation keeps: a power loss, or a kill then a sync) and the two orchestrators and the client machines on
machines that never crash, **in every execution** of Perennial's distributed semantics with crashes (any
interleaving, every net fault, any crash of a member at any step) of fewer than `etcdSteps` (`2 ^ 48`) steps
along which every machine keeps fewer than `etcdThreads` (`2 ^ 28`) live threads, **no thread of any machine
is stuck or has an unrecovered panic** -- provided the run's settings and the members' disks start as
follows:
- the run's `fips140` GODEBUG setting is unset or `off` (`crypto/sha1`, with which the deployment checks
  compute the member ids, panics in `fips140=only`);
- the run's `ETCD_VERIFY` is unset or `off` (etcd's runtime checks, `verify.IsVerificationEnabled`, off);
- each member's data directory `/tmp/etcd-grove-data/<name>.etcd` and WAL area
  `/tmp/etcd-grove-wal/<name>.etcd` are roots of its machine's file system, empty.
The members' machine start states are `σs i` (member `i`, in the cluster's order), the orchestrators'
`σo j` (`0` the store, `1` the compactor), the client machines' `σn n`. What the panics check, the bounds
and the trusted gaps are as in this file's header for `k8s_safe_nocrash`. The crash adds assumptions of the
semantics, not of the statement: `etcdFsSem`'s crash relation (what a power loss or a kill keeps), the
request ids' issue record across restarts (`idIssueCrash`: the wall clock does not step back across a
restart). -/

section crashprog
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- **The etcd members' machines** (the machines that crash), member `i` with start state `σs i`. -/
def members (d : Deployment) (σs : Nat → state) : List (Expr × state) :=
  (List.range d.cluster.members.length).map (fun i => (serverProg d i, σs i))

/-- **The other machines** (never crashing): the two orchestrators (`σo j`), then the client machines
(`σn n`). -/
def others (d : Deployment) (σo σn : Nat → state) : List (Expr × state) :=
  (List.range orchCount).map (fun j => (orchProg d j, σo j)) ++
  (List.range d.nodeCount).map (fun n => (nodeProg d n, σn n))

end crashprog

/-- **`k8s_safe`** (see the section's text above): every deployment of an etcd cluster whose members crash
and restart, and of the two Kubernetes workloads over it, is robust. -/
def k8s_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [k8s_sem : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
    (d : Deployment) (σs σo σn : Nat → state) (g : GlobalState),
    (crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") →
    (etcdVerifyEnv = go!"" ∨ etcdVerifyEnv = go!"off") →
    (∀ (i : Nat) (m : etcd_dist.Member), d.cluster.members[i]? = some m →
      ∀ p ∈ [go!"/tmp/etcd-grove-data/" ++ m.name ++ go!".etcd", go!"/tmp/etcd-grove-wal/" ++ m.name ++ go!".etcd"],
        p ∈ (fsOf (σs i)).fs.roots.map (·.1) ∧                 -- p is an empty root
        ∀ c, (fsOf (σs i)).lookup (joinPath p [c]) = none) →
    Robust (members d σs) (others d σo σn) g (threads := etcd_dist.etcdThreads) (bound := etcd_dist.etcdSteps)

end k8s_dist
end EtcdGrove
end Perennial

end
