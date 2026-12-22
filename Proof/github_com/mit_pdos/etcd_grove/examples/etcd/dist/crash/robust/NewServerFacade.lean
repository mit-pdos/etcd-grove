/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M0; branch `robust-scaffold-thma/2026-12-09`, not for landing).** The member-disk interface's two
dist-shaped laws and its law bundle, for theorem A's restatement (`ThmA.lean`):
- (1) `MemberDiskI.first.law`: `memberFirst_of_share.law`'s shape (`MemberCrashBoot.lean`), its target the interface's
  `memberPcRD` (in place of `memberPcD`);
- (4) `MemberDiskI.newServer.law`: the one `NewServer` step over `code`. Its post is exactly what the member's crash
  boot uses downstream of `NewServer`: `MainLogger.nsStepC`'s (`MainLoggerRun.lean`), i.e. `memberBuiltLK true … γl`
  at some request names `ρ` whose KV names are `kvCongr` to the cluster view's, or an error with the thread token.
  Its precondition is `NewServer.specCase`'s with every row that the slot, the custody or a proto row fed (the data
  directory `srvMemberDir κ … ds`, `bootContract κ … ds`, `Hsrl`, `srvReqIds`, `kvMember`, the lessor's and auth names,
  the network) replaced by `code γm L ds` and the persistent start facts the realization builds them from (the
  dist server package's initialization, the logger, the configuration's representation, the member's address facts
  `memberDistFacts`, the cluster's facts), and `NewServer`'s own call shape (`nsStepC`'s: the configuration `memberCfg`,
  the cluster map, the URLs, the feature gate, `noProxyEnv`, the thread token);
- `MemberDiskI.Laws`: (1)-(5) for member `i` of a deployment `d` at the start's names `c` and bootstrap log `boot`
  (`MemberDiskI.LawsB`), and (6) `start`.

**Skeleton batch 3 (L8, 2026-12-11).** (4)'s post is `MainLogger.nsStepB` at the interface's built row
`MemberDiskI.built` (the realization's `builtO`, by default the plain-mode `memberBuiltLK true …`, so `I_slot`'s and
`I_comp`'s statements are unchanged up to unfolding), and (6) `MemberDiskI.start.law` is `EtcdServer.Start` from that row
(`MainLogger.startB`), proved for every realization with the default row (`MemberDiskI.start_of_none`, the field's
default). A crash-aware first start (`Skel.ImgR.IB`) names its own row (the crash-aware built rows with the fresh
keep's handover inputs at `Start`) and takes (6) as a hypothesis. The boot-only theorem takes `LawsB` only
(`MainBootOnly` never calls `Start`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseGeneration
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.Facade
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.ClusterStartC
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberBoot
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLoggerRunB
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S5Interim
public import Proof.go_etcd_io.etcd.client.pkg.v3.verify.Env
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLentOk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopCrash

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur)

section defs
variable {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
  [go_gctx : GoGlobalContext] [lctx : GoLocalContext] [go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **Member `i`'s generation `L`, before its boot, over the interface** (`memberPcD`'s shape): `memberPcR` at the
start's names, with the start's address facts. -/
def memberPcRD (I : MemberDiskI GF) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (L : GooseLocalGS GF)
    (Addr : IProp GF := etcdAddrAt ((d.members.getD i ⟨go!"", go!"", go!"", false⟩).client) (c.view d.cfg.auth) (d.ids.getD i (W64 0))) : IProp GF :=
  iprop(memberPcR I (memberClD c d boot) L ∗ memberDistFacts c d boot i Addr)

/-- **The generation slot over the interface** (today's `memberCrash.memberGenSlot`, the keep slot replaced by the
interface's `keep`): allocated at the start of generation `L`'s run with its `memberGenR`; the boot opens it at
`NewServer`'s step, runs (2) and closes it at the booted arm with a later credit, the run's token `γb` and the keep;
the crash handler opens it with its token `γh` and `crashed`, and leaves both. -/
def memberGenSlotR (I : MemberDiskI GF) (C : MemberCl) (γh γb : GName) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  inv memberRobustN iprop(memberGenR I C L ∨
    (£ crashCredits ∗ token (GF := GF) γb ∗ ∃ γm : GName, I.keep γm L) ∨
    (crashed (hC := L.goose_crashGS) ∗ token (GF := GF) γh))

def serveCongrAt (c : ClusterNames) (au withRaft : Bool) (ρ : ReqNames) : Prop :=
  bif withRaft then server.kvServeCongr au ρ (c.view au) ∧
    { ρ.rd.raft with raft := { ρ.rd.raft.raft with reg := c.γ.reg } } = ⟨c.γ, [], W64 0⟩
  else server.kvServeCongr au ρ (c.view au)

theorem serveCongrAt.basic {c : ClusterNames} {au withRaft : Bool} {ρ : ReqNames}
    (h : serveCongrAt c au withRaft ρ) : server.kvServeCongr au ρ (c.view au) := by
  cases withRaft
  · exact h
  · exact h.1

theorem serveCongrAt.of_reg (c : ClusterNames) (au withRaft : Bool) (ρ : ReqNames)
    (h : server.kvServeCongr au ρ (c.view au))
    (hr : { ρ.rd.raft with raft := { ρ.rd.raft.raft with reg := c.γ.reg } } = ⟨c.γ, [], W64 0⟩) :
    serveCongrAt c au withRaft ρ := by
  cases withRaft
  · exact h
  · exact ⟨h, hr⟩

/-- **The `NewServer` step's request names at the interface** (#99 boot9, 2026-12-19): `serveCongrAt`, and the member's read
names are the cluster history's (`v3rpc.memberOf`), which the peer hashKV route's answer source needs
(`hkvAnsSrc_member`; the producers have it: `hmemOf`). -/
def serveMemberAt (c : ClusterNames) (au withRaft : Bool) (ρ : ReqNames) : Prop :=
  serveCongrAt c au withRaft ρ ∧ v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk ρ.rd

theorem serveMemberAt.congr {c : ClusterNames} {au withRaft : Bool} {ρ : ReqNames}
    (h : serveMemberAt c au withRaft ρ) : serveCongrAt c au withRaft ρ := h.1

end defs

section built
variable {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp]
  [go_gctx : GoGlobalContext] [lctx : GoLocalContext] [go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC GF]

/-- **The built member's row over the interface** (skeleton batch 3, L8; I-F, I-R; `examples/etcd/dist/server/server.go`
`MainLogger`: what `NewServer(cfg)` returns and `s.Start()`, `etcdserver/server.go:531`, consumes): the realization's
`builtO`, and by default (`none`) the plain-mode row `memberBuiltLK true … (2^48-1) false …` at the generation taken at
the statement's Go context (`atCtx L`, as (4) is). -/
def MemberDiskI.built (I : MemberDiskI GF) (γm : GName) (L : GooseLocalGS GF) (ds : MemberDur) (srv : Loc)
    (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF) (idm : w64) (lm : lease.Mode) (γl : GName) :
    IProp GF :=
  match I.builtO with
  | some b => b γm L ds srv ρ E₀ lg γn idm lm γl
  | none =>
    letI : HeapGS .hasLC GF := ⟨G, atCtx L⟩
    memberBuiltLK true srv ρ E₀ lg γn idm (2 ^ 48 - 1) false lm γl

end built

section ns0
variable {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
  [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go_gctx : GoGlobalContext] [hG : HeapGS HasLC.hasLC GF]
  [sem : go.Semantics] [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions] [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open Perennial.EtcdGrove.etcd_dist.server in
/-- **The `NewServer` step without `wal.Exist`** (#99 boot9, 2026-12-20; the lead's ruling (b) for the boot-only
program): `MainBootOnly` (`examples/etcd/dist/server/server.go:116`) calls `etcdserver.NewServer(cfg)` directly, with no
`restart := wal.Exist(...)` before it, so it runs no initial check. `MainLogger.nsStepB` with its `Exist` wrapper removed
and its post at `rb = false` (the post's left disjunct is available; producers may prove either). -/
def nsStepB0 (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (Pl : GName → Prop)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config)
    (lg : Loc) (pl : List github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Peer) (Γ : DistView) (au : Bool := false)
    (ReqOK : ReqNames → Prop := fun ρ => kvServeCongr au ρ Γ) : IProp GF :=
  iprop(∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cluster : Loc) (M : GMap GoString GoSlice)
      (pu cu : GoSlice) (fgp : Loc) (bch : Bool) (Φ : val → IProp GF),
    (⌜cfg = memberCfg cv lg cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) ∧ fgp ≠ null ∧
        (∀ n, (M.lookup n).isSome ↔ n ∈ pl.map (·.Name')) ∧ 0 ≤ sint.Z cv.CorruptCheckTime'⌝ ∗
      cluster ↦$□ M ∗ ([∗map] n ↦ sl ∈ M, sl ↦*□ iuP pl n) ∗
      pu ↦*□ [httpURL cv.Peer'] ∗ cu ↦*□ [httpURL cv.Client'] ∗
      isFeatureGate (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) ∗
      featureIs (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) go!"CompactHashCheck" bch ∗
      featureIs (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) go!"LeaseCheckpoint" false ∗
      noProxyEnv (hG := hG) ∗ threadTok) -∗
    (∀ (srv : Loc) (err : GoInterface),
        ((⌜err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
          (⌜err = GoInterface.nil⌝ ∗ threadTok ∗
            ∃ (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl : GName),
              ⌜ReqOK ρ ∧ Pl γl⌝ ∗
              ((⌜false = false⌝ ∗ Bt srv ρ E₀ γl) ∨ srvInitCheckOk srv (Bt srv ρ E₀ γl)))) -∗
          Φ (PairV #srv #err)) -∗
      WP (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.NewServer)) (Val #cfg)) {{ Φ }})

end ns0

section laws

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

/-- **(1) first**: the start's share of member `i`, its machine's file start resources and the empty package state
give the first generation's `memberPcRD` (`memberFirst_of_share.law`'s shape; P3). -/
abbrev MemberDiskI.first.law [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [go_etcd_io.etcd.client.v3.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (I : MemberDiskI etcdDistGF) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (lm : lease.Mode := .none)
    (Addr : IProp etcdDistGF := etcdAddrAt ((d.members.getD i ⟨go!"", go!"", go!"", false⟩).client) (c.view d.cfg.auth) (d.ids.getD i (W64 0))) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (m : Member) (σ : state),
    L.goose_go_local_context = lctx → d.members[i]? = some m → ServerStart m σ →
    ⊢ memberShareD c lm d (distPs d) (distCtxs d) boot i Addr -∗
      Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
      ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗
      memberPcRD I c d boot i L Addr

/-- The first generation also returns the original address's store names. -/
abbrev MemberDiskI.firstNames.law [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [go_etcd_io.etcd.client.v3.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (I : MemberDiskI etcdDistGF) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (lm : lease.Mode := .none)
    (Addr : IProp etcdDistGF := etcdAddrAt ((d.members.getD i ⟨go!"", go!"", go!"", false⟩).client) (c.view d.cfg.auth) (d.ids.getD i (W64 0))) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (m : Member) (σ : state),
    L.goose_go_local_context = lctx → d.members[i]? = some m → ServerStart m σ →
    ⊢ memberShareD c lm d (distPs d) (distCtxs d) boot i Addr -∗
      Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
      ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗
      (memberNamesShare (c.ls (memberIdD d i)) (c.au (memberIdD d i)) ∗ spRight c.γk (memberIdD d i)) ∗ memberPcRD I c d boot i L Addr

/-- **(4) newServer**: in generation `L` (at the statement's Go context, its thread bound `etcdThreads`, `ETCD_VERIFY`
off), from the dist server package's initialization, the logger, member `i`'s configuration `cv`, its address facts,
the cluster's facts and the boot program's side `code γm L ds`, the `NewServer` step of `MainLogger`'s run at keep mode
`true`, any lessor name, the start's network names `memberNet c.net (dirD d) c.γ c.γk`, member `i`'s id, lease mode `.none`
and the cluster's view (`MainLogger.nsStepB`: `NewServer(cfg)` at the member's configuration either fails with the
thread token or builds the member at the interface's row `I.built γm L ds … γl` (batch 3, L8: by default `memberBuiltLK
true … γl`, `MainLogger.nsStepC`'s), at request names `kvCongr` to the view's). The generation's local state is
shadowed by `atCtx L` (`letI`), so that no instance argument of the statement resolves to the binder `L` (the
local-instance hazard: a `GooseLocalGS` binder is itself a local instance). -/
abbrev MemberDiskI.newServer.law [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (I : MemberDiskI etcdDistGF) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (lm : lease.Mode := .none) (au : Bool := false)
    (Addr : IProp etcdDistGF := etcdAddrAt ((d.members.getD i ⟨go!"", go!"", go!"", false⟩).client) (c.view d.cfg.auth) (d.ids.getD i (W64 0)))
    (withRaft : Bool := false) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (γm : GName) (ds : MemberDur)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc),
    L.goose_go_local_context = lctx →
    @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
    letI : GooseLocalGS etcdDistGF := atCtx L;
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗
      memberDistFacts c d boot i Addr -∗
      etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
        (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen -∗
      (if lm = .revocable then iprop(I.code γm L ds ∗
          spenderRun ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i))) else I.code γm L ds) -∗
      server.MainLogger.nsStepB
        (fun srv ρ E₀ γl => I.built γm L ds srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) lm γl)
        (fun _ => True) cv lg (d.members.map peerOf) (c.view au) au (serveMemberAt c au withRaft))

/-- **(4) without `wal.Exist`** (#99 boot9, 2026-12-20, for the boot-only program `MainBootOnly`, which calls
`NewServer` directly): `newServer.law` with `nsStepB0` in place of `MainLogger.nsStepB`. -/
abbrev MemberDiskI.newServer0.law [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (I : MemberDiskI etcdDistGF) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (lm : lease.Mode := .none) (au : Bool := false)
    (Addr : IProp etcdDistGF := etcdAddrAt ((d.members.getD i ⟨go!"", go!"", go!"", false⟩).client) (c.view d.cfg.auth) (d.ids.getD i (W64 0)))
    (withRaft : Bool := false) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (γm : GName) (ds : MemberDur)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc),
    L.goose_go_local_context = lctx →
    @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
    letI : GooseLocalGS etcdDistGF := atCtx L;
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗
      memberDistFacts c d boot i Addr -∗
      etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
        (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen -∗
      (if lm = .revocable then iprop(I.code γm L ds ∗
          spenderRun ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i))) else I.code γm L ds) -∗
      nsStepB0
        (fun srv ρ E₀ γl => I.built γm L ds srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) lm γl)
        (fun _ => True) cv lg (d.members.map peerOf) (c.view au) au (serveMemberAt c au withRaft))

/-- **(4) at the plain row** (`MainLogger.nsStepC`, the statement before batch 3; no `atCtx` shadow): what a
realization with the default row (`builtO = none`) proves; `MemberDiskI.newServer.law_of_none` turns it into (4). -/
abbrev MemberDiskI.newServerC.law [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (I : MemberDiskI etcdDistGF) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (γm : GName) (ds : MemberDur)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc),
    L.goose_go_local_context = lctx →
    @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗
      memberDistFacts c d boot i -∗
      etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
        (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen -∗
      I.code γm L ds -∗
      server.MainLogger.nsStepC true (fun _ => True) cv lg (d.members.map peerOf)
        (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) .none (c.view false)
        (fun ρ => kvCongr ρ.rd.kv (c.view false).kv ∧ v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk ρ.rd))

/-- (4) from its plain-row form, at a realization with the default row (definitional). -/
theorem MemberDiskI.newServer.law_of_none [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (I : MemberDiskI etcdDistGF) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (h : I.builtO = none) (hC : MemberDiskI.newServerC.law I c d boot i) : MemberDiskI.newServer.law I c d boot i := by
  obtain ⟨disk, proto, keep, code, builtO⟩ := I
  dsimp only at h
  subst h
  exact hC

/-- **(4) without `wal.Exist` at the plain row** (#99 boot9): `newServerC.law`'s `nsStepB0` twin. -/
abbrev MemberDiskI.newServerC0.law [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (I : MemberDiskI etcdDistGF) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (γm : GName) (ds : MemberDur)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc),
    L.goose_go_local_context = lctx →
    @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗
      memberDistFacts c d boot i -∗
      etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
        (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen -∗
      I.code γm L ds -∗
      nsStepB0 (fun srv ρ E₀ γl => memberBuiltLK true srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i)
          (2 ^ 48 - 1) false .none γl) (fun _ => True) cv lg (d.members.map peerOf) (c.view false) false
        (fun ρ => kvCongr ρ.rd.kv (c.view false).kv ∧ v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk ρ.rd))

/-- (4) without `wal.Exist` from its plain-row form, at a realization with the default row (definitional). -/
theorem MemberDiskI.newServer0.law_of_none [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (I : MemberDiskI etcdDistGF) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (h : I.builtO = none) (hC : MemberDiskI.newServerC0.law I c d boot i) : MemberDiskI.newServer0.law I c d boot i := by
  obtain ⟨disk, proto, keep, code, builtO⟩ := I
  dsimp only at h
  subst h
  exact hC

/-- **(6) start** (skeleton batch 3, L8; I-F, I-R; `etcdserver/server.go:531` `EtcdServer.Start`, called by
`MainLogger` right after `NewServer`): in generation `L`, at `EtcdServer.Start`'s spec and the receipt bound, from the
row (4) gives (`I.built … γl`, at the start's network names, member `i`'s id and lease mode `.none`) and the thread
token, `s.Start()` gives the started member `memberUpLK true …` and the ready channel's receiver share, the member's
network entry and the peer handler's serving resources (`MainLogger.startB`). At the default row it is
`wp_Start_builtLK` after `memberBuiltLK_split` (`MemberDiskI.start_of_none`). `wt` is `lent.isNone` of the start
(`memberUpLK`'s): `true` at the default row, `false` at a realization whose `NewServer` is lent. -/
abbrev MemberDiskI.start.law [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (I : MemberDiskI etcdDistGF) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (au : Bool := false) (lm : lease.Mode := .none)
    (df : Option (GooseLocalGS etcdDistGF → Loc → apply.AEnv etcdDistGF → IProp etcdDistGF) := none)
    (wt : Bool) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (γm : GName) (ds : MemberDur) (lg : Loc),
    L.goose_go_local_context = lctx →
    letI : GooseLocalGS etcdDistGF := atCtx L;
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdServer.Start.spec (GF := etcdDistGF) (hG := hG) (pool := true) →
    -- (ledger 2026-12-12 (b), approved #92 7658340491) `Start` at every crash mode whose facts hold (`SrvLent.startOk`:
    -- the image arm's row `builtRFc` is at its restart seam's mode)
    (∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] (ℓ : SrvLent etcdDistGF),
      SrvLent.startOk (hG := hG) ℓ → EtcdServer.Start.spec (GF := etcdDistGF) (hG := hG) (some ℓ) srvStopLeft (pool := true)) →
    receiptBound etcdDistGF ≤ 2 ^ 48 →
    ∀ high : List EntryModel,
    server.MainLogger.startBAt au
      (fun srv ρ E₀ γl => iprop(I.built γm L ds srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) lm γl ∗
        monoListLbOwn ρ.kv.rlog high ∗ authExpiryCap au ρ.kv))
      true lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) lm high (df := df.map (fun f => f L)) (wt := wt)

/-- **(6) at the default row** (every realization with `builtO = none`): `MainLogger.startB_builtLK`. -/
theorem MemberDiskI.start_of_none [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (I : MemberDiskI etcdDistGF) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (h : I.builtO = none) : MemberDiskI.start.law I c d boot i (wt := true) := by
  obtain ⟨disk, proto, keep, code, builtO⟩ := I
  dsimp only at h
  subst h
  intro L γm ds lg _ wpS _ hrb
  apply server.MainLogger.startBAt_of_off (hG := ⟨G, atCtx L⟩)
  exact server.MainLogger.startB_builtLK (hG := ⟨G, atCtx L⟩) wpS true lg _ _ _ hrb

/-- **What the start gives of the names** the laws are required at (item 6, `SlotRealize.lean` R4): the member's
cluster names' pure relations (`memberClOk`) and the cluster's bootstrap log and conf-change rule. `clusterStartDCC`
derives both from the start (`ClusterOk`); today's boot (`memberGen_boot.law`) and `NewServer`'s first arm take them, so
the laws are asked only at names that have them. (F8, C3) And the bootstrap log's facts `BootFacts d boot` (a persistent,
protocol-level premise the caller already holds: `clusterStartDCC_R` takes it, and A's `BootPremises` gives it), which
`NewServer`'s step reads at the law's `boot` (`bootstrap`'s first-start contract's log, the crash contract's deployment
facts `crashLawFacts_dist`). -/
def MemberDiskI.StartOk (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (au : Bool := false) (lm : lease.Mode := .none) : Prop :=
  memberClOk (memberClD c d boot) au lm ∧ (c.γ.boot = LogEntry.toEntries boot 0 ∧ c.γ.rule = srvRule (W64 0) c.γ.boot) ∧
    BootFacts d boot

/-- **The interface's laws for member `i` before `Start`** of a deployment `d` at the start's names `c` and bootstrap
log `boot`: (1) `first`, (2) `boot`, (3) `crash` and (5) `restCrash` at the deployment's crash premise `etcdCQ`, (4)
`newServer` (what the boot-only theorem needs: `MainBootOnly` returns after `NewServer`). -/
structure MemberDiskI.LawsB [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (I : MemberDiskI etcdDistGF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (lm : lease.Mode := .none) (au : Bool := false)
    (Addr : IProp etcdDistGF := etcdAddrAt ((d.members.getD i ⟨go!"", go!"", go!"", false⟩).client) (c.view d.cfg.auth) (d.ids.getD i (W64 0)))
    (withRaft : Bool := false) : Prop where
  first : MemberDiskI.first.law I c d bl i lm Addr
  boot : MemberDiskI.boot.law I (memberClD c d bl) (memberIdD d i)
  crash : MemberDiskI.crash.law I etcdCQ
  restCrash : MemberDiskI.restCrash.law I (memberClD c d bl) etcdCQ
  newServer : MemberDiskI.newServer.law I c d bl i lm au Addr withRaft

/-- **The interface's laws for the boot-only program** (#99 boot9, 2026-12-20): `LawsB` with (4) `newServer0` (no
`wal.Exist`: `MainBootOnly` calls `NewServer` directly) in place of `newServer`. The boot-only theorem takes it. -/
structure MemberDiskI.LawsB0 [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (I : MemberDiskI etcdDistGF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (lm : lease.Mode := .none) (au : Bool := false)
    (Addr : IProp etcdDistGF := etcdAddrAt ((d.members.getD i ⟨go!"", go!"", go!"", false⟩).client) (c.view d.cfg.auth) (d.ids.getD i (W64 0)))
    (withRaft : Bool := false) : Prop where
  first : MemberDiskI.first.law I c d bl i lm Addr
  boot : MemberDiskI.boot.law I (memberClD c d bl) (memberIdD d i)
  crash : MemberDiskI.crash.law I etcdCQ
  restCrash : MemberDiskI.restCrash.law I (memberClD c d bl) etcdCQ
  newServer0 : MemberDiskI.newServer0.law I c d bl i lm au Addr withRaft

/-- **The interface's laws for member `i`**: `LawsB` and (6) `start` (skeleton batch 3, L8), by default
`MemberDiskI.start_of_none` (a realization with the default built row). -/
structure MemberDiskI.Laws [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (I : MemberDiskI etcdDistGF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (au : Bool := false) (lm : lease.Mode := .none)
    (Addr : IProp etcdDistGF := etcdAddrAt ((d.members.getD i ⟨go!"", go!"", go!"", false⟩).client) (c.view d.cfg.auth) (d.ids.getD i (W64 0)))
    (df : Option (GooseLocalGS etcdDistGF → Loc → apply.AEnv etcdDistGF → IProp etcdDistGF) := none)
    (wt : Bool) : Prop
    extends MemberDiskI.LawsB I c d bl i lm au Addr df.isSome where
  /-- Server generations allocate their own local stores. The original names
  belong to the client-visible histories and survive every generation. -/
  firstNames : (au = true ∨ lm ≠ .none) → MemberDiskI.firstNames.law I c d bl i lm Addr := by
    intro h
    rcases h with h | h
    · cases h
    exact (h rfl).elim
  /-- (#102 item 6, 2026-12-22) At `wt` (`memberUpAt`'s): the default row's start is at `true` (its stop takes the WAL's
  claim from the request), a lent start's at `false`. -/
  start : MemberDiskI.start.law I c d bl i au lm df wt := by exact MemberDiskI.start_of_none _ _ _ _ _ rfl

end laws

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
