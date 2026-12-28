/- Lean-first (no Rocq counterpart).

# `etcd/dist`: the distributed etcd theorem

**Two statements** (`notes/etcd-dist-plan.md` §11-§15): `etcd_robust.spec` (`etcd_safe`, with crashes)
and `etcd_robust_nocrash.spec` (`etcd_safe_nocrash`, no machine crashing), both over the fixed bundle
`etcdNetExts` (`[idIssueExt, fsExt, netExt, reflectExt, clockExt, sha256Ext sha256NoFilter]`, each extension's own semantics, `etcdNetExtsReal`),
for the executions that satisfy etcd's environment assumptions (`RobustWithAssumption etcdEnvAssumption`,
below). **The covered executions exclude a WAL or bbolt file (or any file) reaching ext4's 16 TiB limit.**
The crash proof is in `dist/crash/m1/Results.lean` and the no-crash proof in
`dist/TopLevelRobustness.lean` under `Proof/`.

**For every deployment** of one etcd cluster and its clients -- `k ≥ 1` members, each running
`examples/etcd/dist/server` on a machine of its own **that may crash at any step and restart** (with the
same program, from the files the Linux file extension's crash relation keeps: a power loss, or a kill
followed by a sync), and, per workload, an orchestrator machine and its client machines **that never
crash** (`examples/etcd/dist/client`: KV with porcupine, watch, watch cache, compaction, auth, auth's
lease rows, lease reads, lease catch-up, lease expiry, durability) against the members' client
addresses -- **in every execution** of Perennial's distributed semantics (any interleaving, any crash of
any member, every fault the net extension allows: bytes delayed, a direction cut at any read or write, a
dial refused; a partition is such an execution) of fewer than `etcdSteps` (`2 ^ 48`) steps along which
every machine keeps fewer than `etcdThreads` (`2 ^ 28`) live threads, **no thread of any machine is stuck
or has an unrecovered panic**. Each client panics if its check fails, so no check fails.

**Not covered by the executable checks**
- In `authLease`, root checks the attachment of a present `z/lease` after u's refused revoke.
  Root accepts an empty Get without checking whether Lz expired. The proof establishes that
  Lz is absent in the state of that empty Get. The theorem makes no separate assertion
  about the disappearance of `z/lease` after expiry.

**How the cluster starts**: each member is given the cluster (`--initial-cluster`), or, when the deployment has
`discovery` members, only the addresses of a second etcd cluster on machines of its own, which may crash and
restart too (`discoveryServers`): etcd's discovery service, where each member registers itself and learns the
others. One more machine that never crashes writes the cluster's size there (`discoverySize`), as etcd's operator
does; a member that starts before that ends with etcd's error. The discovery service has no check of its own: the
workloads' checks are made on the cluster that results. Not covered: discovery through DNS (`--discovery-srv`).

**The two bounds** (`Robust`'s; `TopLevelDefs.lean`, `notes/etcd-dist-plan.md` §14):
- `etcdThreads = 2 ^ 28`, a bound on the execution (one where a machine reaches `2 ^ 28` live threads is
  covered up to the configuration before): the server's and clients' specs cap their thread pools by it;
- `etcdSteps = 2 ^ 48`, the cap on the proofs' time receipts, the highest the specs allow, for three
  lifetime counters of the Go code: `idutil`'s request ids (a 48-bit suffix: distinct for fewer than
  `2 ^ 48` ids per generator), the mvcc store's changes, and the auth store's admin requests (its fuel).

**The deployment is not an assumption.** Every machine's program receives the whole deployment as a Go value
and checks it first (Go's `deployment.WellFormed`: names, `addrOk` addresses, all distinct, the members'
ids apart in their low bits, the server configuration in its supported set, the workloads compatible and
within their bounds), returning at once if it fails; `TestWellFormed` and `TestDist` show the check
passes on random deployments, rejects malformed ones, and the real path runs.

**The assumptions**, classified:
- *start states* (deployment facts): `ServerStart` (the member's files as on disk, `FsInit`, its data
  directory and WAL area empty) and `ClientStart` (`FsInit`). The rest of the start (fresh processes, no
  listener, no connection) is `Robust`'s own (`extsInitLocal`/`extsInitGlobal`);
- *bootstrap's log*, `BootFacts d boot` (pure): `boot` is the node API's bootstrap log of the peers and
  contexts Go computes from the deployment (`distPs d`, `distCtxs d`: `bootGo`'s values at its initial
  cluster and token, Lean functions of the deployment), with `BootCore`'s facts of it;
- *environment and workload*, `EtcdEnv`: `grpcRepliesFit`,
  `diskOk`, `leasePeersOk`; its `peerRequests` field is `True`, a
  PLACEHOLDER until etcd's peer clients are over the net extension (phase 7 S5);
- *initial-state assumptions* (plain conditions on each machine's initial state, written in the
  statement): *`ETCD_VERIFY` unset or empty on every member*, `HEnv` (each member's environment, the Linux
  extension's `(extLocal Fs.fsExt σ.world).env`, #80; env80, 2026-12-02: until then `EtcdVerifyOff`, one opaque value for the run); *gRPC's binary
  logging off on every machine*, `Hbinlog` (`GRPC_BINARY_LOG_FILTER` empty: grpc's `internal/binarylog`
  `init` then configures no logger; #80/#81 binarylog (d));
- *`GODEBUG` `fips140` unset or `off`*, `Hfips`, a condition on the machines' initial state, written
  plainly: Go reads the setting once, at `crypto/internal/fips140`'s `init` (raft's `crypto/rand`
  import reaches it), and it cannot change afterwards; another value panics there or turns on FIPS
  140-3 mode, which the models do not describe (and `crypto/sha1`, with which every program's check
  computes the member ids, panics in `fips140=only` mode);
- *`GODEBUG` `httpmuxgo121` not `1`*, `Hmux` (#85 S4, approved by Upamanyu, 7436961410; the line of
  7401319480, as etcd/all's and k8s/all's), a condition on the machines' initial state, how they are launched:
  every process is launched with `GODEBUG`'s `httpmuxgo121` setting not `1` (`net.http.godebugHttpmuxgo121`,
  the opaque text of the setting as net/http's `init` reads it, from the process's `GODEBUG` and the binary's
  default GODEBUG; one constant, so the same condition on every machine). Under `1`, net/http's `ServeMux`
  routes by Go 1.21's rules and redirects with `301` (`notes/axiom-review/http-handlefunc.md`), which the
  models of the members' peer mux (`http.mux_handlerOk_spec`, `NewPeerHandler_dist`) do not describe;
- the instance binders: the Goose translations' `Assumptions` classes and models.

No function contract is an assumption: each is a per-function axiom in the function's own file, or a
theorem.

**The environment assumptions** (`etcdEnvAssumption`, `examples/lib/etcdstart/FsExts.lean`, on every step
of the execution, on every machine; an execution that takes a step they exclude is covered up to that step;
until 2026-12-04 the file extension's semantics restricted by them, `etcdFsSem`, #50): no file operation
returns an I/O error where it could succeed (`NoIoErr`: `EIO`, `ENOSPC`, `EDQUOT`, `EINTR` and the like);
**no file reaches ext4's largest file size**, 16 TiB (`NoFileMax`, 2026-12-05, #50: covered executions
exclude a WAL or bbolt file, or any other, reaching that limit: no `pwrite` at or past `maxBytes` and no
`ftruncate` or `fallocate` past it, on any file; such an execution is covered up to that call, which can
only fail, not after); no `flock`/`mmap`/`munmap` error (`NoMapLockErr`); a crash is a power loss, or a kill followed by a sync
(the file extension's own crash relation), that keeps `etcdCQ`: a validating meta page of a file named `db`
is not torn (bbolt's `BoltCrashDb`), and every frame a fresh WAL reader accepts in a `.wal` file has its core
but its `Type` field as of one moment (the WAL's `W1`; no CRC-32C collision on a torn frame).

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

**Request IDs and token prefixes**
- The request ID issue record survives a crash. `idIssue_crash_interp` distinguishes
  incarnations of a restarted generator. The clock assumption spans restarts
  (`nonissues/etcd-request-id-restart-reuse.md`). Validation requires distinct low 16
  bits of member IDs, and distinct low 15 bits when a workload grants leases because
  the server clears the sign bit of generated lease IDs.
- The simple token provider assumes that successful prefix generation never repeats
  a previously issued prefix, even after a token expires. The implementation samples
  with replacement. See `nonissues/etcd-auth-withroot-token-collision-panic.md`.

**Not covered**: gRPC over TLS (etcd's TLS client listeners, served through `grpc.Server.ServeHTTP`); the deployments serve plaintext gRPC only. Nor is a cluster downgrade (`etcdctl
downgrade enable`): no workload asks for one, and the invariant of the requested log excludes the request
(`apply.rqOk`), so no execution here has a downgrade enabled. The same holds for the k8s statements.

**Trusted gap**: the binaries (`cmd/{server,client,node}`) parse a JSON file the harness writes from the
deployment; the parsing is not translated, so the boot programs are the entry points applied to the
deployment's Go value.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ReadLaunch
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.TopLevelDefs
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
namespace etcd_dist

open Robustness go_etcd_io.raft.v3

attribute [local instance] etcdNetExts etcdNetExtsReal etcdNetExtsInterp etcdNetExtsReal_hasIdIssue
  etcdNetExtsReal_hasFs etcdNetExtsReal_hasNet etcdNetExtsReal_hasClock

/-
An optional stable read proxy routes standalone linearizable KV reads for
a prefix of the KV clients. The ordinary checker covers the full history.
Other operations, including entire transactions, still go to the members.
An absent or invalid plan runs the original machine list. No condition on
the deployment or on successful proxy startup is assumed.
-/
/-- **`etcd_safe`** (see the file header): every deployment of an etcd cluster on machines that may
crash and restart, and of its checking clients on machines that never crash (each workload an
orchestrator machine and its client machines), is robust: no thread of any machine is stuck or has
an unrecovered panic, in every execution etcd's environment assumptions cover (`etcdEnvAssumption`). -/
def etcd_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [launch_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions] [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    -- the deployment (checked by the programs, not an assumption)
    (d : Deployment)
    -- bootstrap's log at Go's peers and contexts; the environment and workload assumptions not yet discharged
    (boot : List LogEntry) (Hbf : BootFacts d boot)
    -- the same of the discovery service's cluster, if there is one
    (dboot : List LogEntry) (Hdbf : d.discovery ≠ [] → BootFacts d.discoveryService dboot)
    (Henv : EtcdEnv d)
    -- the machines' start states: members, orchestrators, client machines
    (σs σc σn : List state) (g : GlobalState)
    -- the discovery service's members and the machine that prepares it (unused without a discovery service)
    (σd : List state) (σz : state)
    (Hσd : σd.length = d.discovery.length ∧ ∀ p ∈ d.discovery.zip σd, ServerStart p.1 p.2) (Hσz : ClientStart σz)
    (plan : Option readlaunch.Plan) (Hplan : readlaunch.starts plan)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (Hσc : σc.length = d.workloads.length ∧ ∀ σ ∈ σc, ClientStart σ)
    (Hσn : σn.length = d.nodeList.length ∧ ∀ σ ∈ σn, ClientStart σ)
    -- initial-state assumption: `ETCD_VERIFY` unset or empty on every member (its value enables no check)
    (HEnv : ∀ σ ∈ σs ++ σd, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    -- initial-state assumption: on every machine, the environment does not set `GRPC_BINARY_LOG_FILTER` (gRPC's binary logging off)
    (Hbinlog : ∀ σ ∈ σs ++ σc ++ σn ++ σd ++ [σz], (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    -- the run's `fips140` GODEBUG setting unset or off (raft's `crypto/rand` initializer; `crypto/sha1`, which
    -- the programs' check of the deployment computes the member ids with, panics in `fips140=only`)
    (Hfips : crypto.fips140.godebugFips140 = go!"" ∨
      crypto.fips140.godebugFips140 = go!"off")
    -- initial-state assumption of the launch: `GODEBUG` does not set `httpmuxgo121=1` (#85 S4, 7436961410,
    -- the line approved in 7401319480; net/http's `init` reads it once: under `1` its `ServeMux` routes by Go
    -- 1.21's rules and redirects with `301`, which the models of the members' peer mux do not describe;
    -- `net.http.godebugHttpmuxgo121`, the setting's opaque text)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1"),
    RobustWithAssumption etcdEnvAssumption (servers d σs ++ discoveryServers d σd)
      (readlaunch.programs d σc σn plan ++ discoverySize d σz) g
      (threads := etcdThreads) (bound := etcdSteps)

/-- **`etcd_safe_nocrash`** (the interim milestone): `etcd_safe`'s deployment with no
machine crashing (`RobustWithAssumption etcdEnvAssumption []` over every machine: members, orchestrators,
client machines). The crash theorem `etcd_safe` implies it. -/
def etcd_robust_nocrash.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [launch_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions] [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (d : Deployment)
    (boot : List LogEntry) (Hbf : BootFacts d boot)
    -- the same of the discovery service's cluster, if there is one
    (dboot : List LogEntry) (Hdbf : d.discovery ≠ [] → BootFacts d.discoveryService dboot)
    (Henv : EtcdEnv d)
    (σs σc σn : List state) (g : GlobalState)
    -- the discovery service's members and the machine that prepares it (unused without a discovery service)
    (σd : List state) (σz : state)
    (Hσd : σd.length = d.discovery.length ∧ ∀ p ∈ d.discovery.zip σd, ServerStart p.1 p.2) (Hσz : ClientStart σz)
    (plan : Option readlaunch.Plan) (Hplan : readlaunch.starts plan)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (Hσc : σc.length = d.workloads.length ∧ ∀ σ ∈ σc, ClientStart σ)
    (Hσn : σn.length = d.nodeList.length ∧ ∀ σ ∈ σn, ClientStart σ)
    -- initial-state assumption: `ETCD_VERIFY` unset or empty on every member (its value enables no check)
    (HEnv : ∀ σ ∈ σs ++ σd, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    -- initial-state assumption: on every machine, the environment does not set `GRPC_BINARY_LOG_FILTER` (gRPC's binary logging off)
    (Hbinlog : ∀ σ ∈ σs ++ σc ++ σn ++ σd ++ [σz], (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    -- the run's `fips140` GODEBUG setting unset or off (raft's `crypto/rand` initializer; `crypto/sha1`, which
    -- the programs' check of the deployment computes the member ids with, panics in `fips140=only`)
    (Hfips : crypto.fips140.godebugFips140 = go!"" ∨
      crypto.fips140.godebugFips140 = go!"off")
    -- initial-state assumption of the launch: `GODEBUG` does not set `httpmuxgo121=1` (#85 S4, 7436961410,
    -- the line approved in 7401319480; net/http's `init` reads it once: under `1` its `ServeMux` routes by Go
    -- 1.21's rules and redirects with `301`, which the models of the members' peer mux do not describe;
    -- `net.http.godebugHttpmuxgo121`, the setting's opaque text)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1"),
    RobustWithAssumption etcdEnvAssumption []
      (servers d σs ++ discoveryServers d σd ++ readlaunch.programs d σc σn plan ++ discoverySize d σz) g (threads := etcdThreads)
      (bound := etcdSteps)

end etcd_dist
end EtcdGrove
end Perennial

end
