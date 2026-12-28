/- Lean-first (no Rocq counterpart).

# `k8s/dist`: the distributed Kubernetes theorem

**Two statements**: `k8s_robust.spec` (`k8s_robust`, the members crashing and restarting; DRAFT, stated
only, not proved: #92, Frans's ask of 2026-12-15) and `k8s_robust_nocrash.spec` (`k8s_safe_nocrash`, no
machine crashing), both over etcd-dist's
fixed bundle `etcdNetExts` (`[idIssueExt, fsExt, netExt, reflectExt, clockExt, sha256Ext sha256NoFilter]`, each extension's own semantics,
`etcdNetExtsReal`), for the executions that satisfy etcd's environment assumptions
(`RobustWithAssumption etcdEnvAssumption`, below; its covered executions exclude a WAL or bbolt file, or any
file, reaching ext4's 16 TiB limit).

**For every deployment** of one etcd cluster and the two Kubernetes workloads over it (Go's
`dist.Deployment`, `examples/k8s/dist`) -- `k ≥ 1` members, each running etcd-dist's
`examples/etcd/dist/server` on a machine of its own; the **store** workload: an orchestrator machine and
`Apiservers` API server machines, each Kubernetes' etcd3 storage (`storage/etcd3`) over a kubernetes client of
its own to the cluster, the orchestrator making the driver's clients' operations at them (`remote.Do`) and
checking the history; the **compactor** workload: an orchestrator machine and `CompactorMachines` client
machines (a writer, API servers with a compactor of their own, one process of API servers sharing one),
the orchestrator checking each API server's compactor log -- in `k8s_robust.spec` **each member's machine
may crash at any step and restart** (with the same program, from the files the Linux file extension's
crash relation keeps: a power loss, or a kill followed by a sync; `Robust`'s `crashing` list,
`memberMachines`) while the orchestrators and the client machines **never crash** (its `stable` list,
`orchMachines`, `clientMachines`); in `k8s_robust_nocrash.spec` all machines **never crash** -- **in every
execution** of Perennial's distributed semantics (any interleaving, every fault the net extension allows:
bytes delayed, a direction cut at any read or write, a dial refused; a partition is such an execution; in
`k8s_robust.spec` any crash of any member, any number of times) of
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

**The deployment is not an assumption.** Every k8s machine's program receives the whole deployment as a Go
value and checks it first (Go's `dist.WellFormed`: the cluster etcd-dist's well-formed deployment with no
auth, no etcd compactor and no etcd workload; the workloads' kinds and bounds; every client machine
address valid, distinct and apart from the members'), the members the cluster (`deployment.WellFormed`),
returning at once if it fails; `TestWellFormed` and `TestDist` show the check passes on random
deployments, refuses malformed ones, and the real path runs.

**The assumptions**, classified (all etcd-dist's, at the deployment's cluster):
- *start states*: `ServerStart` (a member's files as on disk, its data directory and WAL area empty) and
  `ClientStart` (`FsInit`) for the orchestrators and the client machines. The rest of the start (fresh
  processes, no listener, no connection) is `Robust`'s own;
- *bootstrap's log*, `BootFacts d.cluster boot` (pure): the node API's bootstrap log of the peers and
  contexts Go computes from the cluster;
- *environment and workload*, `EtcdEnv d.cluster`: opaque propositions about the run (`grpcRepliesFit`, ...); here their workload is the k8s workloads' writes and replies;
- *initial-state assumptions* (plain conditions on each machine's initial state, written in the
  statement): *`ETCD_VERIFY` unset or empty on every member*, `HEnv`, and gRPC's binary logging off on every machine,
  `Hbinlog` (`GRPC_BINARY_LOG_FILTER` empty), each over the machine's environment `(extLocal Fs.fsExt σ.world).env`
  (the Linux extension's, #80; env80, 2026-12-02); *`GODEBUG` `fips140` unset or `off`*, `Hfips`, a condition on the
  machines' initial state, written plainly (Go reads it once, at `crypto/internal/fips140`'s `init`,
  which raft's `crypto/rand` import reaches; another value panics there or turns on FIPS 140-3 mode,
  which the models do not describe; and `crypto/sha1`, with which the deployment checks compute the
  member ids, panics in `fips140=only` mode); *`GODEBUG` `httpmuxgo121` not `1`*, `Hmux` (#85 S4, as
  `etcd_robust_nocrash`'s; the members' peer handler `NewPeerHandler_dist`), a condition on the machines' initial
  state, how they are launched: under `1`, net/http's `ServeMux` routes by Go 1.21's rules and redirects with
  `301`, which the models of the members' peer mux do not describe;
- the instance binders: the Goose translations' `Assumptions` classes of the two programs' packages
  (`examples/etcd/dist/server`'s and `examples/k8s/dist`'s, which include their imports' classes) and
  the `log` model.

**Netlink replies come from the kernel** (a closed-world assumption, like the one that only the deployment's
programs listen at its addresses): `netutil.GetDefaultHost`, which the initializer of etcd's `server/embed`
calls (every member imports it: its program runs etcd's own `main` as one of its two start-ups), reads the
machine's routes over a netlink socket, and its axiom assumes that every reply on that socket comes from the
kernel. No reply of the kernel makes the Go code panic. A forged one can: a process with `CAP_NET_ADMIN` in
etcd's network namespace could send it, and the deployments run no such process (coordinator-E, #102
8093172683; `Proof/go_etcd_io/etcd/pkg/v3/netutil/GetDefaultHost.lean`).

**No SIGINT or SIGTERM is delivered** (a closed-world assumption, like the netlink one): etcd's own `main`
stops the member on either (`osutil.HandleInterrupts`), which the proofs do not cover, and the deployments
send neither (`os.signal.Notify.implOkQuietSigs`, `Proof/os/signal/ImplOk.lean`).

No function contract is an assumption: each is a per-function axiom in the function's own file, or a
theorem.

**The environment assumptions** (`etcdEnvAssumption`, on every step of the execution, on every machine;
an execution that takes a step they exclude is covered up to that step; until 2026-12-04 the file
extension's semantics restricted by them, `etcdFsSem`, #50): no file operation returns an I/O error where
it could succeed (`NoIoErr`: `EIO`, `ENOSPC`, `EDQUOT`, `EINTR` and the like); **no file reaches ext4's largest file size**, 16 TiB (`NoFileMax`, 2026-12-05, #50: covered executions
exclude a WAL or bbolt file, or any other, reaching that limit: no `pwrite` at or past `maxBytes` and no
`ftruncate` or `fallocate` past it, on any file; such an execution is covered up to that call, which can
only fail, not after); no `flock`,
`mmap` or `munmap` error (`NoMapLockErr`); and every crash keeps bbolt's validating meta pages whole and the WAL's accepted
frames as of one moment (`BoltCrashDb`, `W1`; vacuous in `k8s_robust_nocrash.spec`, where no machine
crashes; in `k8s_robust.spec` on every member's crash, as in etcd-dist's `etcd_robust.spec`). **What the
semantics assumes**: the request ids' issue record of `idIssueExt` (in `k8s_robust_nocrash.spec` no restart's
generator is in question; in `k8s_robust.spec` the record is read, as in `etcd_safe`, through its crash
interpretation keyed by incarnation, D4b, and idutil's clock assumption, that the wall clock does not step
back across a restart, `nonissues/etcd-request-id-restart-reuse.md`, spans a member's restarts); the feature
gates' environment assumption (`Proof/k8s_io/apiserver/pkg/util/feature/Gate.lean`).

**Lease mode.** Kubernetes workloads grant no leases. In a well-formed deployment
`d.Cluster.Workloads` is empty, auth is off and there is no compactor. Both Kubernetes
proofs start members of a well-formed cluster at mode `.none`, even when the enclosing
deployment fails validation.

**Not covered**: a k8s machine crashing (an orchestrator's or a client machine's: Frans's scope, 2026-12-15;
the orchestrators keep the histories they check in memory); in `k8s_robust_nocrash.spec`, members crashing;
auth; etcd's own compactor; a timed-out check.
gRPC over TLS (etcd's TLS client listeners, served through `grpc.Server.ServeHTTP`); the deployments serve plaintext gRPC only.

**Trusted gap**: the test's machine processes (`dist_test.go`'s `k8s FILE.json` entry, etcd-dist's
`cmd/server`) parse a JSON file the harness writes from the deployment; the parsing is not
translated, so the boot programs are the entry points applied to the deployment's Go value.

**The orchestrators' observer**: the statement's orchestrator machines run `dist.Orchestrator d j`,
which is `MainDeployment d j` with the empty observer (`Ready` doing nothing, no `History`). The Go
test harness (`dist_test.go`, `nonvacuity_test.go`) calls `MainDeployment` with an observer of its
own, to start the faults once set-up is done and to dump or count the store's history; the observer
is told things outside what the orchestrator checks, and is not part of the verified program.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.TopLevelDefs
public import Proof.runtime.Start
public import Proof.go_etcd_io.etcd.client.pkg.v3.verify.Env
public import Net.Statement.DistDeploy
public import GooseLang.Ext.Net.Ghost
public import GooseLang.Ext.Fs.Ghost
public import GooseLang.Ext.IdIssue.Specs
public import Robustness.Statement
public import Perennial.TrustedCode.crypto.fips140

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Robustness go_etcd_io.raft.v3

attribute [local instance] etcdNetExts etcdNetExtsReal etcdNetExtsInterp etcdNetExtsReal_hasIdIssue
  etcdNetExtsReal_hasFs etcdNetExtsReal_hasNet etcdNetExtsReal_hasClock

/-- **`k8s_robust`** (DRAFT, stated only; see the file header): every deployment of an etcd cluster on
machines that may crash and restart, and of the two Kubernetes workloads over it on machines that never crash
(the store's and the compactor's orchestrators and client machines), is robust: no thread of any machine is
stuck or has an unrecovered panic, in every execution etcd's environment assumptions cover
(`etcdEnvAssumption`). `k8s_robust_nocrash.spec`'s binders and premises, unchanged; only the conclusion
differs: the members' machines are `Robust`'s crashing ones, as `etcd_robust.spec`'s. -/
def k8s_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [k8s_sem : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
    -- the deployment (checked by the programs, not an assumption)
    (d : Deployment)
    -- bootstrap's log at Go's peers and contexts of the cluster; the environment assumptions not yet discharged
    (boot : List LogEntry) (Hbf : etcd_dist.BootFacts d.cluster boot)
    (Henv : etcd_dist.EtcdEnv d.cluster)
    -- the machines' start states: members, orchestrators, client machines
    (σs σo σn : List state) (g : GlobalState)
    (Hσs : σs.length = d.cluster.members.length ∧
      ∀ p ∈ d.cluster.members.zip σs, etcd_dist.ServerStart p.1 p.2)
    (Hσo : σo.length = orchCount ∧ ∀ σ ∈ σo, etcd_dist.ClientStart σ)
    (Hσn : σn.length = d.nodeCount ∧ ∀ σ ∈ σn, etcd_dist.ClientStart σ)
    -- initial-state assumption: `ETCD_VERIFY` unset or empty on every member (its value enables no check)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    -- initial-state assumption: on every machine, the environment does not set `GRPC_BINARY_LOG_FILTER` (gRPC's binary logging off)
    (Hbinlog : ∀ σ ∈ σs ++ σo ++ σn, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    -- the run's `fips140` GODEBUG setting unset or off (raft's `crypto/rand` initializer; `crypto/sha1`, with which the programs' checks of the
    -- deployment compute the member ids, panics in `fips140=only`)
    (Hfips : crypto.fips140.godebugFips140 = go!"" ∨
      crypto.fips140.godebugFips140 = go!"off")
    -- initial-state assumption of the launch: `GODEBUG` does not set `httpmuxgo121=1` (#85 S4, 7436961410,
    -- the line approved in 7401319480; net/http's `init` reads it once: under `1` its `ServeMux` routes by Go
    -- 1.21's rules and redirects with `301`, which the models of the members' peer mux do not describe;
    -- `net.http.godebugHttpmuxgo121`, the setting's opaque text)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1"),
    RobustWithAssumption etcdEnvAssumption (memberMachines d σs) (orchMachines d σo ++ clientMachines d σn) g
      (threads := etcd_dist.etcdThreads) (bound := etcd_dist.etcdSteps)

/-- **`k8s_safe_nocrash`** (see the file header): every deployment of an etcd cluster and of the two
Kubernetes workloads over it (the store's and the compactor's orchestrators and client machines), no
machine crashing, is robust: no thread of any machine is stuck or has an unrecovered panic. -/
def k8s_robust_nocrash.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [k8s_sem : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
    -- the deployment (checked by the programs, not an assumption)
    (d : Deployment)
    -- bootstrap's log at Go's peers and contexts of the cluster; the environment assumptions not yet discharged
    (boot : List LogEntry) (Hbf : etcd_dist.BootFacts d.cluster boot)
    (Henv : etcd_dist.EtcdEnv d.cluster)
    -- the machines' start states: members, orchestrators, client machines
    (σs σo σn : List state) (g : GlobalState)
    (Hσs : σs.length = d.cluster.members.length ∧
      ∀ p ∈ d.cluster.members.zip σs, etcd_dist.ServerStart p.1 p.2)
    (Hσo : σo.length = orchCount ∧ ∀ σ ∈ σo, etcd_dist.ClientStart σ)
    (Hσn : σn.length = d.nodeCount ∧ ∀ σ ∈ σn, etcd_dist.ClientStart σ)
    -- initial-state assumption: `ETCD_VERIFY` unset or empty on every member (its value enables no check)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    -- initial-state assumption: on every machine, the environment does not set `GRPC_BINARY_LOG_FILTER` (gRPC's binary logging off)
    (Hbinlog : ∀ σ ∈ σs ++ σo ++ σn, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    -- the run's `fips140` GODEBUG setting unset or off (raft's `crypto/rand` initializer; `crypto/sha1`, with which the programs' checks of the
    -- deployment compute the member ids, panics in `fips140=only`)
    (Hfips : crypto.fips140.godebugFips140 = go!"" ∨
      crypto.fips140.godebugFips140 = go!"off")
    -- initial-state assumption of the launch: `GODEBUG` does not set `httpmuxgo121=1` (#85 S4, 7436961410,
    -- the line approved in 7401319480; net/http's `init` reads it once: under `1` its `ServeMux` routes by Go
    -- 1.21's rules and redirects with `301`, which the models of the members' peer mux do not describe;
    -- `net.http.godebugHttpmuxgo121`, the setting's opaque text)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1"),
    RobustWithAssumption etcdEnvAssumption [] (machines d σs σo σn) g (threads := etcd_dist.etcdThreads)
      (bound := etcd_dist.etcdSteps)

end k8s_dist
end EtcdGrove
end Perennial

end
