/- Lean-first (no Rocq counterpart).

# `EtcdBootC`'s member part (etcd_safe §5.2, S0 statements)

`plans/etcd-safe-restart-design.md` §4.2-4.5: the first generation's law (`memberFirst_of_share.law`), the statement of
a class's crash boot (`EtcdBootCAt`), and lemmas the member's crash boot takes (`lessorSlot_allocH`,
`crashLawFacts_dist`). The member's crash boot itself is `member_crash_boot_R` (`robust/ThmA.lean`).

(Ported to `lean` 2026-12-01, `notes/etcd-crash-t7.md`: `memberDistFacts`, `memberPcD` and their pieces moved
verbatim to `ClusterStartC.lean`, so that the crash cluster start's statement imports no crash law; listed here
for the reading order.)

* `memberDistFacts c d i` (persistent): what a member's generations take of the start besides `memberGen`: every
  member's peer address set to the cluster's raft protocol (`peerAddrFactsAt`, from which the member builds
  `NewServer`'s `netHttpOk`, `netHttpOk_of_facts`, #84 S4) and the member's client address set to serve etcd's table at the cluster's view
  (`etcdAddrAt`, `Serve_dist`'s and `Serve_distR`'s). Global ghost state: every generation has them.
* `memberPcD c d boot i L` (design §4.2's `Pc i L`): `memberPc` at the start's names and the member's data
  directory, with `memberDistFacts`.
* `memberFirst_of_share.law` (P3): the start's share of member `i`, the file extension's start resources of its
  machine and the empty package state give the first generation's `memberPcD`.
* `EtcdBootCAt P`: `EtcdBootC` at the deployments of a class.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.DiscoveryStart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.featureGate
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__OverrideDefault
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberBoot
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.ClusterStartC
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DeploymentClass
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberKeepSlot
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberSlotAlloc
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerArm
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MemberDirLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CrashInterim
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootFirstK
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDistCanonical
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.AdequacyMember
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeploymentRun
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ExistBeforeGenFreshLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptRows
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.HashKVMemberSrc

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

/-- (hNS H7, G-C1) The WAL invariant's namespace is in the boot's mask (`srvKeepFirst_alloc`'s raise of the WAL
row's view). -/
theorem walN_sub_bootMask :
    (↑WalFs.walN : CoPset) ⊆ ⊤ \ ↑memberCrash.memberGenN := by
  unfold WalFs.walN memberCrash.memberGenN
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h' => ndot_ne_disjoint nroot
    (by decide : "walfs" ≠ "memberGenSlot") p ⟨hp, h'⟩⟩

section lessorAlloc
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [GoLocalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- `lease.lessorSlot_alloc` at a heap's update (P4-18): stated outside `section crash`, whose local instance
`GooseGlobalGS.gooseInvGS` makes the lemma's update not match a `HeapGS`'s goal there. -/
theorem lessorSlot_allocH :
    ⊢ |={⊤}=> ∃ γl : GName, ⌜γl ∉ ([] : List GName)⌝ ∗
      ghostMapAuth (GF := GF) γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗
      lease.lessorSlot (Gg := hG.goose_globalGS) γl :=
  lease.lessorSlot_alloc (Gg := hG.goose_globalGS) ⊤ []

end lessorAlloc

/-! ## The first generation, the member's crash boot, and `EtcdBootC` by class -/

section crash

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

open BootGoD in
/-- (P4-34) **The deployment's facts `bootstrap.specCrashContract` takes** (with `BootGoD.go`'s), at the cluster's peers `distPs d`, its
bootstrap log and the directory `dirD d`, for a member id `id` of the deployment. -/
theorem crashLawFacts_dist {d : Deployment} (Hd : d.WellFormed) (boot : List LogEntry) (Hbf : BootFacts d boot)
    (id : w64) (hid : id ∈ d.ids) :
    distPs d ≠ [] ∧ (distPs d).Nodup ∧ W64 0 ∉ distPs d ∧ id ∈ distPs d ∧
      srvBootLogOk (distPs d) (LogEntry.toEntries boot 0) ∧
      (∀ f ∈ distPs d, ((memBoot (LogEntry.toEntries boot 0)).lookup f).map apply.MemberM.peerURLs =
        some (dirD d f)) := by
  have hp := distPs_perm Hd
  have hid' : id ∈ distPs d := hp.mem_iff.2 hid
  have hU := distURLs_initOf d
  refine ⟨List.ne_nil_of_mem hid', hp.nodup_iff.2 Hd.idsNodup.1, fun h0 => ?_, hid',
    srvBootLogOk_of_BootLog _ _ _ Hbf.boot, fun f hf => ?_⟩
  · exact (initMapOk Hd hU).2.1 ((entryIds_perm Hd hU).mem_iff.2 (hp.mem_iff.1 h0))
  · have hbl : BootLog (bootGo.ps (distURLs d) d.token) (bootGo.ctxs (distURLs d) d.token) boot := by
      rw [ps_eq Hd hU, ctxs_eq Hd hU]; exact Hbf.boot
    rw [memBoot_bootLog _ _ boot (urlsPlain Hd hU) (namesPlain Hd hU) hbl, ← dir_eq Hd hU]
    rw [← ps_eq Hd hU] at hf
    unfold bootGo.ps at hf
    obtain ⟨mm, hmm, rfl⟩ := List.mem_map.1 hf
    have hnd : (bootGo.ps (distURLs d) d.token).Nodup := members_ids_nodup Hd hU
    rw [show (bootGo.memMap (distURLs d) d.token).lookup mm.id = some mm from
      bootGo.memMap_lookup _ _ hnd mm hmm]
    unfold bootGo.dir
    rw [find?_id _ (members_ids_nodup Hd hU) mm hmm mm.id rfl]
    rfl

/-- **P3: the first generation from the start's share** (design §4.3, row "start → gen 1"): at the class's lease
mode `.none`, member `i`'s share of the start (`memberShareD`), its machine's file start resources
(`fsStartResG` of a machine with `ServerStart`'s files: the data directory and the WAL area empty) and the empty
package state give the first generation's `memberPcD`: `memberGen`'s first case (`memberFirst`: the slice, and
the WAL area fresh from `walAreasFresh_boot`, `etcdstart/WalAreas.lean:125`) and the address facts.
**Note for P3:** `memberShareD`'s `memberNamesShare` (the lessor's and auth names' slots, which
`NewServer_dist`'s `Hlslot` takes) is dropped here, since `memberFirst` has no row for it: `memberFirst` (or
`memberPcD`) must gain it before P4 can call `NewServer_dist` on a first start, and B4 (a crash inside the
first `NewServer`) must then give it back (see `notes/etcd-dist-restart-axioms.md`, "Design findings"). -/
abbrev memberFirst_of_share.law [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [go_etcd_io.etcd.client.v3.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (m : Member) (σ : state),
    L.goose_go_local_context = lctx → d.members[i]? = some m → ServerStart m σ →
    ⊢ memberShareD c .none d (distPs d) (distCtxs d) boot i -∗
      Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
      ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗
      memberPcD c d boot i L

/-- **`EtcdBootC` at the well-formed deployments of a class `P`** (as `EtcdBootNCAt`, `TopLevelRobustness.lean`):
`EtcdBootC`'s body with `P d` one more hypothesis, at a deployment with or without a discovery service (`discAt`). -/
def EtcdBootCAt (P : Deployment → Prop) : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions] [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (_Hd : d.WellFormed) (_HP : P d) (σs σc σn : List state)
    (_Hp : BootPremisesAt d σs σc σn)
    (_Hfips : crypto.fips140.GodebugFips140Off) (_Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1"),
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS], receiptBound etcdDistGF ≤ etcdSteps →
      ⊢ regCtx -∗ discAt d -∗ ([∗list] a ∈ d.addrs, Net.addrUnset a) ={⊤}=∗
        ∃ (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF) (Ps : Nat → IProp etcdDistGF),
          ⌜∀ (i : Nat) (m : Expr × state), (servers d σs)[i]? = some m →
            Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
              m.1 (extLocal Fs.fsExt m.2.world).env (Pc i)⌝ ∗
          ⌜∀ (j : Nat) (m : Expr × state), (clients d σc ++ nodeMachines d σn)[j]? = some m →
            Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (Ps j)⌝ ∗
          ([∗list] i ↦ m ∈ servers d σs, ∀ L : GooseLocalGS etcdDistGF,
            ⌜L.goose_go_local_context = lctx⌝ -∗
            ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
            Net.fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
            ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ∗
          [∗list] j ↦ _m ∈ clients d σc ++ nodeMachines d σn, Ps j

end crash

end etcd_dist
end EtcdGrove
end Perennial
