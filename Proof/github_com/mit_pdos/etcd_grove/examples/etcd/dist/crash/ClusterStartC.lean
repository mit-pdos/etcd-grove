/- Lean-first (no Rocq counterpart).

# The crash cluster start (etcd_safe D6 T7; `notes/etcd-crash-t7.md`)

The crash analogue of `clusterStartDC` (`etcd/dist/server/ClusterStartD.lean`), for etcd_safe's `EtcdBootC` and for
k8s's `K8sBootC` (`notes/k8s-crash-scope.md` on `k8s-crash-scope/2026-12-01`, "Interface check": option (a), the
lemma called `clusterStartDCC` there). **Statement only**: its proof is a labeled `sorry` (it composes
`clusterStartDC`, P3's `memberFirst_of_share.law` and P4's `member_crash_boot`, which are not on `lean` yet).

* `memberDistFacts`, `memberClOf`, `memberDirCfg`, `memberClD`, `memberCfgD`, `memberIdD`, `memberPcD`: member `i`'s
  precondition of its generations (design §4.2's `Pc i L`), moved verbatim from `MemberCrashBoot.lean` (branch
  `row3-reader/2026-11-28`) so that the statement needs neither the crash assembly nor the backend's interim
  crash axioms (C-I1) that assembly rests on.
* `clusterStartDCC` (`sorry`): at the first class (auth off, lease mode `.none`, no compaction mode, as
  `etcdBootCOff_holds`), `clusterStartDC`'s post with each member's share `memberShareD` replaced by its crash
  boot: the member program `serverProg d i` safe in every generation from `memberPcD c d boot i`
  (`Net.CrashBootWpGT`, at `EtcdBootC`'s crash premise, crash rest, thread and step bounds), and its first
  generation's `memberPcD` from its machine's file start (`ServerStart`) and the empty package state. Every other
  piece (`c`, `clusterFactsOf c false`, `etcdKV c.γk …`, `clientSvcFacts`, the lessor slots) is global ghost state
  fixed at the start, the same as `clusterStartDC`'s: what k8s's client machines keep.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberGen
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.ClusterStartD
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootSkel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DeploymentClass

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

/-! ## The member's precondition -/

section facts
variable {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
  [GoGlobalContext] [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

/-- **What member `i`'s generations take of the start besides `memberGen`** (persistent):
`memberShareD`'s address facts: every member's peer address set to etcd's peer protocols of the cluster
(`peerAddrFactsAt`) and the member's client address set to serve etcd's table at the cluster's view
(`etcdAddrAt`). Global ghost state: every generation has them. -/
def memberDistFacts (c : ClusterNames) (d : Deployment) (i : Nat) : IProp GF :=
  iprop(peerAddrFactsAt c.γ (cmsD d) ∗
    etcdAddrAt ((d.members.getD i ⟨go!"", go!"", go!""⟩).client) (c.view d.cfg.auth) (d.ids.getD i (W64 0)))

instance memberDistFacts_persistent (c : ClusterNames) (d : Deployment) (i : Nat) :
    Persistent (memberDistFacts (GF := GF) c d i) := by
  unfold memberDistFacts; infer_instance

/-- The member's cluster names (`MemberCl`) from the start's (`ClusterNames`), its peers `ps`, their contexts
and the bootstrap log `boot` (as `memberShareD` reads them). -/
def memberClOf (c : ClusterNames) (ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry) : MemberCl :=
  ⟨c.γ, c.γk, c.issued, c.cnt, c.wn, c.fs, c.gen, ps, ctxs, LogEntry.toEntries boot 0⟩

/-- **The configuration's directories** (what `memberGen` reads of a configuration: `wal.bootRes`'s data and WAL
directories, `memberRestart`'s data directory): member `i`'s data directory `memberDataDir name` and its dedicated
WAL directory, every other field zero. The program's own configuration (`memberCfg`) has the same two fields. -/
def memberDirCfg (dd : GoString) : go_etcd_io.etcd.server.v3.config.ServerConfig :=
  { (zeroValDef : go_etcd_io.etcd.server.v3.config.ServerConfig) with
    DataDir' := dd, DedicatedWALDir' := srvWalDirOf dd }

/-- Member `i`'s cluster names at the deployment's peers and contexts (`memberShareD`'s). -/
abbrev memberClD (c : ClusterNames) (d : Deployment) (boot : List LogEntry) : MemberCl :=
  memberClOf c (distPs d) (distCtxs d) boot

/-- Member `i`'s directories' configuration (`memberDirCfg` at its data directory). -/
abbrev memberCfgD (d : Deployment) (i : Nat) : go_etcd_io.etcd.server.v3.config.ServerConfig :=
  memberDirCfg (memberDataDir (d.members.getD i ⟨go!"", go!"", go!""⟩).name)

/-- Member `i`'s id. -/
abbrev memberIdD (d : Deployment) (i : Nat) : w64 := d.ids.getD i (W64 0)

/-- **Member `i`'s generation `L`, before its boot** (design §4.2's `Pc i L`): `memberPc` at the start's names
`c`, the peers `distPs d`, their contexts `distCtxs d` and the bootstrap log, at member `i`'s id and data
directory, with the start's address facts (`memberDistFacts`). -/
def memberPcD (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (L : GooseLocalGS GF) :
    IProp GF :=
  iprop(memberPc (memberClD c d boot) (memberCfgD d i) (memberIdD d i) L ∗ memberDistFacts c d i)

end facts

/-! ## The crash cluster start -/

section crash
attribute [local instance] etcdNetExts etcdNetExtsSemantics etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSem GooseGlobalGS.gooseInvGS etcdFsSemOk

/-- **The cluster's start with crashing members** (S0 stub, `sorry`; see the file header): for a well-formed
deployment `d` of the first class (auth off, lease mode `.none`, no compaction mode) at the bootstrap log `boot`
(`BootFacts`), in `EtcdBootC`'s environment, from the protocol registry and every member's peer and client
addresses unset: the cluster's names `c` (their KV start log the empty one, lease mode `.none`, no compaction,
their lessor and auth names injective), the cluster's persistent facts (`clusterFactsOf c false`), the client's
`etcdKV` at the boot state, every member's client address fact at the view `c.view false`, every member's lessor
slot (all as `clusterStartDC`'s post at these parameters), and, per member `i` (`m = d.members[i]`), its program
`serverProg d i` safe in every generation from `memberPcD c d boot i` (`EtcdBootC`'s `Net.CrashBootWpGT`) and its
first generation's `memberPcD c d boot i L` from a start state `σ` with `ServerStart m σ`, the machine's file start
resources and the empty package state (`EtcdBootC`'s third conjunct, at the generation's context and thread
bound). -/
theorem clusterStartDCC [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ (cmpOf d).1 = false)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (Hfips : crypto.fips140.GodebugFips140Off)
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (Hrb : receiptBound etcdDistGF ≤ etcdSteps) :
    letI := etcdNetExtsCrashInterpD4b; (⊢ regCtx -∗ ([∗list] a ∈ d.members.flatMap (fun m => [m.peer, m.client]), addrUnset a) ={⊤}=∗
      ∃ c : ClusterNames, ⌜c.γk.log0 = [[], []] ∧ c.γk.lm = .none ∧ c.γk.cmp = false ∧
          c.γk.cret = (cmpOf d).2 ∧ c.NamesInj⌝ ∗
        clusterFactsOf (GF := etcdDistGF) c false ∗
        etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) ∗
        clientSvcFacts (cmsD d) (c.view false) ∗
        ([∗list] id ∈ d.ids, lease.lessorSlot (GF := etcdDistGF) (c.ls id)) ∗
        -- (env80, lean's pin; T7-M3 as lean's `ClusterStartCC.lean`) at any process environment `env` with
        -- `ETCD_VERIFY` and the binary-log filter unset (was the run-wide `HEnv : EtcdVerifyOff`)
        ⌜∀ (i : Nat) (m : Member) (env : GoString → GoString), d.members[i]? = some m →
          env go!"ETCD_VERIFY" = go!"" → env go!"GRPC_BINARY_LOG_FILTER" = go!"" →
          Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
            (serverProg d i) env (memberPcD (GF := etcdDistGF) c d boot i)⌝ ∗
        [∗list] i ↦ m ∈ d.members, ∀ (L : GooseLocalGS etcdDistGF) (σ : state),
          ⌜L.goose_go_local_context = lctx⌝ -∗
          ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
          ⌜ServerStart m σ⌝ -∗
          Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
          ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ memberPcD (GF := etcdDistGF) c d boot i L) := by
  sorry -- S0 stub (T7): clusterStartDC at (.none, false, (cmpOf d).2), then per member P3 and P4

end crash

end etcd_dist
end EtcdGrove
end Perennial

end
