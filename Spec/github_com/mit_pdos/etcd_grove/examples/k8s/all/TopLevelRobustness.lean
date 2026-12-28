/- Lean-first (no Rocq counterpart).

# `k8s/all`: the one closed Kubernetes theorem, stated

`k8s_robust_single_process`: the closed theorem of `examples/k8s/all` (`notes/k8s-unified-scope.md`, the user's
decisions of 2026-11-20) as an instance of the generic robustness statement (`Robustness/Statement.lean`,
`Robust crashing stable g threads bound`: in every execution of the machines that may crash and restart and of
those that never crash, each a fresh Go process, of fewer than `bound` steps, no thread is stuck and
none has an unrecovered panic). The program runs, in one process and at once, the Kubernetes etcd3
store's workload on `k₁` etcd members under a partition schedule of `n₁` steps (porcupine checks the
history against the driver's model of the store, and the driver panics if it is not linearizable) and
Kubernetes' compactor run by five API servers and a writer on `k₂` more members under a schedule of
`n₂` steps (each API server panics if its compactor's revision decreases or runs ahead of the cluster):
so no such check fails, for every value of the program's arguments (`MainChecked`, `TopLevelDefs.lean`'s
`k8sProgram`; the pure-assumptions plan's P5, 2026-11-24): it runs both when the member counts and the
workload are in the ranges the proof covers (`ParamsOk`: `1 ≤ k₁ ≤ 1000`, `1 ≤ k₂ ≤ 600`, clients and
watchers nonnegative and fewer than `2^31` together, `clients·ops + watchers·wops < 2^60`), under fault
schedules it draws itself (`cluster3.RandomSchedule`), and otherwise returns at once. Until then those
ranges and the two schedules (lists given to the program) were assumptions; the Go test
`TestMainCheckedRun` (`examples/k8s/all/checked_test.go`) shows the check passes and both drivers run
at `k₁ = 3`, `k₂ = 3` with drawn schedules, and `TestParamsOk` that `ParamsOk` agrees with the former
assumptions on 200 000 boundary draws. It
replaces the two drivers' five separate theorems (retired 2026-11-20); the compactor's cluster has `k₂`
members since 2026-11-20 (`notes/k8s-compactor-n-plan.md`, approved by the user), three before. This file only states it (to audit); the proof
is in `Proof/github_com/mit_pdos/etcd_grove/examples/k8s/all/TopLevelRobustness.lean`.

**The assumptions** are the union of the two drivers' theorems' (`k8s_etcd3_partition_safe`'s and
`k8s_compactor_partition_safe`'s, now retired): each cluster's bootstrap log
(`etcdstart.ClusterBoot`, of the cluster's members and token: `boot` is the node API's bootstrap log of the peers and contexts
Go's `bootstrap` computes, `etcd_robust_nocrash`'s `BootFacts`; the ids' 16 low bits distinct and not `0`, and no id one of raft's
two local message targets, at which `bootstrap` panics: `examples/k8s/all`'s Go test `TestMemberIDs` checks these facts of the ids
for every member in range; they are not proved), the server's four opaque workload and environment assumptions once, the program's addresses and data directories (both
clusters', concatenated), the file system's initial state and the members' WAL areas; two initial-state assumptions, plain conditions on the machine's initial state written in the statement (`HEnv`: `ETCD_VERIFY` unset or empty; `Hbinlog`: `GRPC_BINARY_LOG_FILTER` unset or empty, gRPC's binary logging off); and one new assumption, `Hlow`:
the 16 low bits of the ids of the process's every member (both clusters') are distinct, the precondition of the trusted model of etcd's request-id generator
(`TrustedCode/go_etcd_io/etcd/pkg/v3/idutil.lean`: no two generators of the process issue one id),
checked for every `k₁ ≤ 1000` and `k₂ ≤ 600` by `examples/k8s/all`'s `TestMemberIDs` (the bound on
`k₂`: with the store's 1000 ids fixed, no compactor token keeps 1000 more distinct; the plan's §3).
The proof does not use it: it
states the condition under which that trusted model is faithful (each cluster's own `BootFacts` states
it for that cluster, `BootCore.lowNodup`). The counts are the program's `uint64` arguments, any
value: the assumptions indexed by them (`Hbf`, `Hbf'`, `Hlow`) are stated at `uint.nat kᵢ`,
and the addresses and data directories (`HAs`, `HDs`, `HWal`) are `k8sProgAddrs`/`k8sProgDirs`
(`TopLevelDefs.lean`): the clusters' at counts in range, none outside, where `MainChecked` starts no
member (as leaseexpiryN's `cluster k`, P6).

(2026-11-23, etcd-grove#28, `notes/single-process-restore.md`: retired at the net swap, tag
`single-process-final`, and restored over the net extension, `etcdNetExts`, under the `_single_process`
name; against the tag the statement gains the instance argument `` (dropped since, 2026-11-24, Go-model overlays S6), and its
semantics the net extension; the network's initial state is `Robust`'s own assumption.)

**The environment assumptions** (`etcdEnvAssumption`, `Proof/.../examples/lib/etcdstart/FsExts.lean`, on
every step of the execution; the statement is over each extension's own semantics, `etcdNetExtsReal`, and
an execution that takes a step they exclude is covered up to that step; until 2026-12-04 the file
extension's semantics restricted by them, `etcdFsSem`, #50): no file operation returns an I/O error where
it could succeed (`NoIoErr`), **no file reaches ext4's largest file size**, 16 TiB (`NoFileMax`, 2026-12-05, #50: covered executions
exclude a WAL or bbolt file, or any other, reaching that limit: no `pwrite` at or past `maxBytes` and no
`ftruncate` or `fallocate` past it, on any file; such an execution is covered up to that call, which can
only fail, not after), and no `flock`/`mmap`/`munmap` error (`NoMapLockErr`); the crash conditions
(`etcdCQ`) are vacuous: the machine does not crash. Until 2026-12-28 the
statement also assumed each cluster's `bootstrap` contract (`Hprem₁`, `Hprem₂`, triples of the program logic); `bootstrap`'s
first start is proved since (`Proof/go_etcd_io/etcd/server/v3/etcdserver/bootstrap.lean`), and no assumption is in Iris.

**The `fips140` setting** (an assumption on the machines' initial state, the plain line before the
conclusion): every process is launched with `GODEBUG`'s `fips140` setting unset or `off`
(`crypto.fips140.godebugFips140`, Perennial's opaque text of the setting). The model has one
`godebugFips140` for all machines, which is the same condition on each of them. Go reads the setting
once, at `crypto/internal/fips140`'s `init` (which the program runs: raft imports `crypto/rand`), and it
cannot change afterwards. Any value other than `on`, `only`, `debug`, `off` or `""` panics there;
`on`, `only` and `debug` turn on FIPS 140-3 mode, which the models do not describe.

**The `httpmuxgo121` setting** (#85, approved by Upamanyu, #85 7401319480; an initial-state
assumption of the launch, the plain line after the `fips140` one): every process is launched with
`GODEBUG`'s `httpmuxgo121` setting not `1` (`net.http.godebugHttpmuxgo121`, the opaque text of the
setting as net/http's `init` reads it, from the process's `GODEBUG` and the binary's default GODEBUG;
one constant, so the same condition on every machine). Under `1`, net/http's `ServeMux` routes by Go
1.21's rules and redirects with `301` (`notes/axiom-review/http-handlefunc.md`), which the models of
the members' peer mux (`http.mux_handlerOk_spec`) do not describe.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.all.TopLevelDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.MainDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.WalAreasInit
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.EnvTransfer
public import Robustness.Statement

@[expose] public section

noncomputable section

set_option pp.fullNames true

set_option linter.unusedSectionVars false

set_option synthInstance.maxSize 4096

set_option synthInstance.maxHeartbeats 400000

namespace Perennial

namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section adequacy

attribute [local instance] etcdNetExts etcdNetExtsReal etcdNetExtsInterp etcdNetExtsReal_hasIdIssue
  etcdNetExtsReal_hasFs etcdNetExtsReal_hasNet etcdNetExtsReal_hasClock

variable [go_gctx : GoGlobalContext]

/-- **`k8s_safe_single_process` as a robustness statement** (`Robustness.Robust`, `Robustness/Statement.lean`; see
the file header): the program alone on one machine that never crashes, a fresh Go process (`Robust`'s
assumption), under `k8s_safe_single_process`'s other hypotheses: in every execution of fewer than `2 ^ 48` steps along
which fewer than `2 ^ 28` threads are live and every step satisfies etcd's environment assumptions
(`etcdEnvAssumption`), no thread is stuck and none has an unrecovered panic. -/
def k8s_robust_single_process.spec : Prop :=
  ∀ [lctx : GoLocalContext] [sem : go.Semantics]
    [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.all.Assumptions]
    -- the store's cluster: `k₁` members
    (k₁ : w64) (boot : List LogEntry)
    (Hbf : etcdstart.ClusterBoot (k8s_etcd3N.members (uint.nat k₁)) k8s_etcd3N.token boot)
    -- the compactor's cluster: `k₂` members
    (k₂ : w64) (boot' : List LogEntry)
    (Hbf' : etcdstart.ClusterBoot (k8s_compactorN.members (uint.nat k₂)) k8s_compactorN.token boot')
    -- the process's every member: their ids' 16 low bits distinct (idutil's trusted model)
    (Hlow : (((etcdstart.clusterD (k8s_etcd3N.members (uint.nat k₁)) k8s_etcd3N.token).ids ++
        (etcdstart.clusterD (k8s_compactorN.members (uint.nat k₂)) k8s_compactorN.token).ids).map
      (fun id => uint.Z id % 2 ^ 16)).Nodup)
    (Hbuq : apply.backendUnderQuota) (Hrf : grpcRepliesFit)
    (Hdbo : storage.diskOk)
    -- the store's workload and the two schedules' lengths (any values: `MainChecked` checks them)
    (clients ops watchers wops n₁ n₂ : w64)
    (HAs : addrsUnclaimed (k8sProgram k₁ clients ops watchers wops n₁ k₂ n₂)
      (k8sProgAddrs k₁ k₂))
    (HDs : dataDirsAbsent (k8sProgram k₁ clients ops watchers wops n₁ k₂ n₂)
      (k8sProgDirs k₁ k₂))
    (σ : state) (g : GlobalState) (Hfs : Fs.FsInit (extLocal Fs.fsExt σ.world))
    -- initial-state assumption: `ETCD_VERIFY` unset or empty (its value enables no check)
    (HEnv : (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    -- initial-state assumption: the environment does not set `GRPC_BINARY_LOG_FILTER` (gRPC's binary logging off)
    (Hbinlog : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    -- (wal-link P2) the members' WAL areas exist at start and hold no WAL
    (HWal : etcdWalAreasInit (extLocal Fs.fsExt σ.world) (k8sProgDirs k₁ k₂)),
    (crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") →
    -- initial-state assumption of the launch: `GODEBUG` does not set `httpmuxgo121=1` (#85
    -- 7401319480; net/http's `init` reads it once: under `1` its `ServeMux` routes by Go 1.21's rules and
    -- redirects with `301`, which the models do not describe; `net.http.godebugHttpmuxgo121`, the
    -- setting's opaque text)
    (net.http.godebugHttpmuxgo121 ≠ go!"1") →
    Robustness.RobustWithAssumption etcdEnvAssumption [] [(k8sProgram k₁ clients ops watchers wops n₁ k₂ n₂, σ)] g
      (threads := 2 ^ 28) (bound := 2 ^ 48)

end adequacy
end EtcdGrove
end Perennial

end
