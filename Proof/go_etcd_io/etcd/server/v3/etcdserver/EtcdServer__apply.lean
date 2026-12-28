/-
Proof of `Spec/EtcdServer__apply.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVChainAt
public import Proof.AbstractBullets
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkCloseQ
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__apply
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SDRun
public import Spec.go_uber_org.zap.Logger__Debug
public import Spec.go_uber_org.zap.Int
public import Spec.go_uber_org.zap.Uint64
public import Spec.go_uber_org.zap.Stringer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__ConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetConsistentApplyingIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetConsistentIndex
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__GetIndex
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__GetTerm
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__GetType
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__applyEntryNormal
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyNormalF
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__setAppliedIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__setTerm
public import Spec.go_etcd_io.etcd.pkg.v3.pbutil.MustUnmarshalMessage
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__applyConfChange
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestMemId
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestLeased
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVApply
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChange__GetId
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__Members
public import Proof.go_etcd_io.raft.v3.FrameH
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvUber
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyRDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootApplyCC
public import Proof.ReceiptTactics
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EntryLinkOps
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.ApiLaws

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -10% of this module's CPU (2026-12-21; notes/STATUS.md, "Build performance (2026-12-21)").
set_option abstractBullets 20

-- Build speed: the unused-variables linter cost 1.0s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.etcdserver

/-- **A replayed entry keeps the KV** (`v3 = false`; `Results.lean`'s `entryStep_no_v3`). -/
theorem entryStep_false_eq [GooseExts] (m : EntryModel) {cl : w64} (y y' : apply.ApplyKV) (out : apply.ApplyOut)
    (h : entryStep cl m false y y' out) : y' = y := by
  unfold entryStep at h
  split at h
  · exact h.1
  · obtain ⟨rq, -, -, -, h⟩ := h
    rw [apply.applyStepCl_v3false] at h
    exact EtcdGrove.apply.apply_no_v3_no_write rq y y' out h

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

-- The tactic macros come before the proofs: a `macro` command waits for every proof above it
-- in the file (it compiles its expansion), so one placed between two proofs serializes them.

set_option hygiene false in
/-- A conf change's response (both conf-change branches, either value of the loop's
`shouldStop`): `GetId`, the cluster's members, the `Trigger` of the wait (no waiter), the next
iteration up to its witnesses. -/
local macro "cc_respond" : tactic => `(tactic| (
    (try wp_auto)
    wp_apply (wp_ownCCV1_GetId hId cc_ptr DFrac.discard cm' (ccIdOf m.data)
      (by rw [hIdEq, ccIdOf_of_decode Hdec])) $$ [Hcc] as Hcc
    · iframe Hcc
    (try wp_auto)
    wp_apply (membership.RaftCluster.Members.spec_static hMem sv.cluster) $$ [] as %msl -
    · iframe #
    (try wp_auto)
    wp_alloc rsp as Hrsp
    (try wp_auto)
    ihave #Hwok2 := Hwok
    iunfold waitInv at Hwok2
    icases Hwok2 with ⟨⟨%RD0, Hwok2⟩, -⟩
    iunfold isWait at Hwok2
    icases Hwok2 with ⟨%wi, %hw, -, #Htrig, -⟩
    simp only [hw]
    (try wp_auto)
    wp_apply Htrig
    · iright; iright
      iunfold waitTrig
      iintro %Ψ HR
      iexfalso
      iapply Hccf $$ HR
    (try wp_auto)
    wp_apply hGI $$ [He] as -
    · iframe He
    wp_apply hGT $$ [He] as -
    · iframe He
    (try wp_auto)
    wp_for_post
    iframe
  ))

set_option hygiene false in
/-- A conf change, after `applyConfChange` (`xj` unchanged: no KV effect): the KV model's step,
the applied index (`setAppliedIndex`) and term (both conf-change branches: applied, or
skipped by the consistent index). -/
local macro "cc_kv_appliedOn" : tactic => `(tactic| (
    (try wp_auto)
    wp_apply hGI $$ [He] as -
    · iframe He
    imod srvApplyKVOn_writer hPers hReach s E γr ρ.wait xj saj (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) $$ Hkvi HKV with
      ⟨HKV, #Hcert, -, -, %Hwf⟩
    have Hlxj : xj.log.length < 2 ^ 63 := by obtain ⟨_, _, hw⟩ := Hwf; omega
    have hcc0 : kvEntryOn γr.kv.c0 xj.chain (saj, xj.log, kvLeases γr.kv (A ++ ms.take (sint.nat j))) m =
        (saj, xj.log, kvLeases γr.kv (A ++ ms.take (sint.nat j))) :=
      kvEntryOn_cc _ _ _ m (by rw [h1]; decide)
    imod kv_applied_step_on_ns E γr (A ++ ms.take (sint.nat j)) m xj saj _
      (by rw [hcc0]; exact Hlxj)
      (fun h => (by rw [h1]; decide : m.typ ≠ W32 0) h.1) $$ Hkvi Hka HlbJ with ⟨%Hpe, Hka⟩
    ihave Hka : kvAppliedLOn γr.raft γr.kv (A ++ ms.take (sint.nat j) ++ [m])
        (saj, xj.log, kvLeases γr.kv (A ++ ms.take (sint.nat j))) $$ [Hka]
    · irevert Hka; rw [hcc0]; iintro Hka; iexact Hka
    ihave ⟨Hka, #HkL⟩ := kvApplied_nextOn γr (A ++ ms.take (sint.nat j)) m xj saj _ m.index hiA
      (Hpe.2.2.1.trans (kvChainAt_snoc_noAlarm _ _ _ (fun ht => absurd ht (by rw [h1]; decide))).symm)
      (by rw [crevOf_snoc_nonNormal γr.kv _ m (by rw [h1]; decide)]; exact Hpe.2.2.2.2) $$ Hka
    -- (#90 S7b, pg35) T3′'s floor at `m.index`: the apply thread's `¼` of `γcl` lent by `srvRestM_floor`
    imod applied_predepositM s E γr aw m.index xj.log xj.log (by omega) (List.prefix_refl _) _
      $$ Hainv Hao Hlog HkL Hcq Hnf with ⟨Hpre, Hcq⟩
    ihave HRS := HRSw $$ Hcq
    -- (E3u) the auth state at the log through `m.index` published, for the applied index
    imod srvApplyKVOn_appliedPub hPers s E ρ.wait xj saj γa hM γr _ m.index
      (by have := hiA; simp only [List.length_append, List.length_singleton] at this ⊢; omega) (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) $$
          Hkvi HKV Hka
      with ⟨HKV, Hka, #HpubI⟩
    wp_apply (hSet1 s E γr aw m.index xj.log) $$ [Hpre] as ⟨Hao, -, #Hlog'⟩
    · (try rw [hAuthOn]); iframe #; iframe Hpre
    (try wp_auto)
    wp_apply hGT $$ [He] as -
    · iframe He
    wp_apply hSet2 $$ [$(frameH `HatM)]
    (try wp_auto)
  ))

set_option hygiene false in
/-- A conf change's response (both conf-change branches, either value of the loop's
`shouldStop`): `GetId`, the cluster's members, the `Trigger` of the wait (no waiter), the next
iteration up to its witnesses. -/
local macro "cc_respondOn" : tactic => `(tactic| (
    (try wp_auto)
    wp_apply (wp_ownCCV1_GetId hId cc_ptr DFrac.discard cm' (ccIdOf m.data)
      (by rw [hIdEq, ccIdOf_of_decode Hdec])) $$ [Hcc] as Hcc
    · iframe Hcc
    (try wp_auto)
    wp_apply (membership.RaftCluster.Members.spec_static hMem sv.cluster) $$ [] as %msl -
    · iframe #
    (try wp_auto)
    wp_alloc rsp as Hrsp
    (try wp_auto)
    ihave #Hwok2 := Hwok
    iunfold waitInvM at Hwok2
    icases Hwok2 with ⟨⟨%RD0, Hwok2⟩, -⟩
    iunfold isWait at Hwok2
    icases Hwok2 with ⟨%wi, %hw, -, #Htrig, -⟩
    simp only [hw]
    (try wp_auto)
    wp_apply Htrig
    · iright; iright
      iunfold waitTrig
      iintro %Ψ HR
      iexfalso
      iapply HccfM $$ HR
    (try wp_auto)
    wp_apply hGI $$ [He] as -
    · iframe He
    wp_apply hGT $$ [He] as -
    · iframe He
    (try wp_auto)
    wp_for_post
    iframe
  ))

/-- Loading `ci` changes only `k`, and not `ciEff`. -/
theorem stLoaded_facts (γ : ApplyNames) (st : ApplyState) :
    (stLoaded γ st).pending = st.pending ∧ (stLoaded γ st).p = st.p ∧
      (stLoaded γ st).eff = st.eff ∧ ciEff γ (stLoaded γ st).k = ciEff γ st.k := by
  unfold stLoaded
  split
  · rename_i h
    refine ⟨rfl, rfl, rfl, ?_⟩
    unfold ciEff
    rw [ite_eq_left h]
    split <;> rfl
  · exact ⟨rfl, rfl, rfl, rfl⟩


/-- `srvApplyKVOn_ua_rt_pool` with the apply thread's link halves (`srvBeOwnLent_poolL`): the lend flag's half and the
unbumped witness, which the conf change's hook triple and close take (d6 round (B) B2, layer C). -/
theorem srvApplyKVOn_ua_rt_poolL (s : Loc) (E : apply.AEnv GF) (γw : GName) (x : apply.ApplyKV)
    (st : auth.AuthState) (Ch : apply.KChan GF := srvApi.srvChan γA lw) :
    srvApplyKVOn (GF := GF) s E γw γA lw x st (srvBeOwnLent s E lw) Ch ⊢ ∃ (ua : GoInterface) (d : mvcc.KBReal),
      ⌜E.BkTie = srvBkTie d⌝ ∗
      srvUberApplyAddr s ↦ ua ∗ apply.applierFor ua E Ch ∗ apply.bkRT d ∗
      backend.bkRPool d.γB d.P d.be ∗ srvBeRO d ∗ lendRead lw false ∗ unbumpWit lw ∗ srvAuthApplyResB s E st ∗
      (srvUberApplyAddr s ↦ ua -∗ apply.bkRT d -∗ backend.bkRPool d.γB d.P d.be -∗ lendRead lw false -∗
        unbumpWit lw -∗ srvAuthApplyResB s E st -∗ srvApplyKVOn s E γw γA lw x st (srvBeOwnLent s E lw) Ch) := by
  iintro H
  iunfold srvApplyKVOn at H
  icases H with ⟨%ua, Hua, #Hb, #Hap, Hkv, Hbo, Hrev, Hau, Hrest⟩
  icases srvBeOwnLent_poolL s E $$ Hbo with ⟨%d, %Hd, #Hbro, Hpl, Hrt, Hlh, Hub, Hbo⟩
  iexists ua, d
  iframe Hua Hrt Hpl Hbro Hlh Hub Hau
  isplitr
  · ipureintro; exact Hd
  isplitr
  · iexact Hap
  iintro Hua Hrt Hpl Hlh Hub Hau
  ihave Hbo := Hbo $$ Hpl Hrt Hlh Hub
  iunfold srvApplyKVOn
  iexists ua
  isplitl [Hua]
  · iexact Hua
  isplitr
  · iexact Hb
  isplitr
  · iexact Hap
  isplitl [Hkv]
  · iexact Hkv
  isplitl [Hbo]
  · iexact Hbo
  iframe Hrev Hau
  iexact Hrest

/-- I-L (zeldovich-4, the qo port). `EntryLinkOps.srv` at any share `qo` of `cur` (the `Opt` skip and close). -/
theorem EntryLinkOps.srvOpt (qo : Option Qp) (loan : Bool := false) :
    EntryLinkOps (GF := GF) (fun γr _ lw => srvLink γr.raft.raft lw) (fun _ _ _ _ => iprop(True)) qo loan where
  move γ γr _ lw := lkMoveK_srvLink γ γr.raft.raft lw
  advance γ γr _ lw := lkStep_srvLink_advance γ γr.raft.raft lw
  skip γ s i γr γw E _ A m hp hi hlt hlen hid _ ht _ _ _ := by
    iintro #Hinv #Hp - #Hlb Hst
    iapply skip_done_srvOpt qo γ s i γr γw E A m hp hi hlt hlen hid
      (by rw [kvClaim_snoc, (claimStep_of_noop (Or.inr ht)).1]) $$ Hinv Hp Hlb Hst
  close γ TM γr γw E _ _ A m st ci b rt hlen hpre hid _ ht _ s γa hm d hb f bk bk' hbk hbk' _ _ := by
    iintro ⟨#Hinv, #Hp, -, #Hlb⟩
    iunfold backend.rbCloseS
    iintro %v0 %v1 %_ %_ %_ ⟨Hhd, Hst, Happ, Hrtm, Hbe, Hl, Hu, Ha, Hr⟩ Hpr Hv
    have hi : uint.Z m.index = uint.Z st.p + 1 := by
      have h1 := hpre.2.1; have h2 := hpre.2.2.1; rw [h1] at h2 ⊢; word
    imod (closeId_srvOpt qo γ { st with k := m.index, pending := true } γr γw E A m rfl hi hlen.symm hid
      (by rw [kvClaim_snoc, (claimStep_of_noop (Or.inr ht)).1]))
      $$ Hinv Hp Hlb Hu Hst with ⟨Hst, Htok, Hu⟩
    iunfold hookDone at Hhd
    icases Hhd with ⟨%mm, Hmt, HTM, #Hreg⟩
    imodintro
    iframe Hst Happ Hrtm Hbe Hl Hu Ha Hr Hpr Hv
    iunfold batchLockInv
    iexists mm
    iframe
    iexact Hreg

/-- I-L. The ordinary server has no additional raw-map obligation at entry close. -/
theorem EntryLinkOps.srv :
    EntryLinkOps (GF := GF) (fun γr _ lw => srvLink γr.raft.raft lw) (fun _ _ _ _ => iprop(True)) :=
  EntryLinkOps.srvOpt none

/-- I-L. Validation of the member change establishes the new cluster slice of the image. -/
theorem memberBuckets_after (γr : ReadNames) (k0 : Nat) (A : List EntryModel)
    (m : EntryModel) (cm : ConfChangeM) (ht : m.typ ≠ W32 0) (hd : ccDecodeV1 m.data = some cm)
    (hpos : uint.Z γr.kv.c0 < uint.Z m.index) (hty : cm.type = W32 0)
    (f : w64 → w64) (ids : List w64) (r : apply.RestM)
    (hr : r = apply.restLeasesWith f ids
      (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)))
    (hvalid : membership.ccValidOn r.bk cm = true) (hnp : membership.ccIsPromote cm.context = false) :
    ∀ n, membership.clusterBkts n →
      (apply.bkPut r.bk go!"members" (apply.memberKey (membership.ccMemberAt cm).id)
        (apply.memberEnc (membership.ccMemberAt cm))).lookup n =
      (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ (A ++ [m]))).bk.lookup n := by
  intro n hn
  have hlease : mvcc.leaseName ≠ n := by rcases hn with ((rfl | rfl) | rfl) <;> decide
  rw [← List.append_assoc, restModelAt_append, restEntry_cc _ _ cm _ ht hd, decide_eq_true hpos,
    ← restLeasesWith_lookup_other f ids _ _ hlease, ← ccRest_restLeasesWith, ← hr,
    ccRest_add cm r (Or.inl hty) hnp hvalid]
  rfl

set_option maxHeartbeats 2600000 in
/-- **`apply.specAt` with auth on** (R2d'a swap batch 3, 2026-11-06: the restart form, until then
`ApplyROn.lean`'s `wp_proofROn`; the first-start `wp_proofOn` deleted): over the replays' specs. -/
theorem EtcdServer.apply.wp_proofOnAtTicket (tk : Option (ApplyLeaseTicket GF))
    (links : ReadNames → Nat → GName → TLink GF)
    (bucketPred : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF)
    {qo : Option Qp} {loan : Bool} (ops : EntryLinkOps links bucketPred qo loan)
    {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF}
    {Tripc : Cluster → w64 → w64 → w64 → IProp GF}
    {HkSp : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF}
    {TMsc : Cluster → TMFam GF} {TMsch : Cluster → ApplyNames → TMFam GF}
    {Chan : ApplyNames → GName → apply.KChan GF}
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkSp γ ci cl TM lw f)]
    (hDebug : zap.Logger.Debug.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hStr : zap.Stringer.spec (GF := GF) (hG := hG))
    (hCI : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hSAI : consistentIndex.SetConsistentApplyingIndex.spec (GF := GF) (hG := hG))
    (hSCI : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (hGI : raftpb.Entry.GetIndex.spec (GF := GF) (hG := hG))
    (hGT : raftpb.Entry.GetTerm.spec (GF := GF) (hG := hG))
    (hGTy : raftpb.Entry.GetType.spec (GF := GF) (hG := hG))
    (hAEN : EtcdServer.applyEntryNormal.specOnF (GF := GF) (hG := hG) (tk := tk) links bucketPred (fun _ => True) (fun _ _ => True) qo CIPc Tripc HkSp (TMsc := TMsc) (TMsch := TMsch) (Chan := Chan))
    (hSet1 : EtcdServer.setAppliedIndex.spec (GF := GF) (hG := hG))
    (hSet2 : EtcdServer.setTerm.spec (GF := GF) (hG := hG))
    (hMU : pbutil.MustUnmarshalMessage.spec (GF := GF) (hG := hG))
    (hACC : EtcdServer.applyConfChange.spec (GF := GF) (hG := hG))
    (hId : raftpb.ConfChange.GetId.spec (GF := GF) (hG := hG))
    (hMem : membership.RaftCluster.Members.spec (GF := GF) (hG := hG))
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hPers : mvcc.api.persistent.law (GF := GF) (hG := hG))
    (hReach : mvcc.api.mvccState_reachable.law (GF := GF) (hG := hG))
    (hCIK : ciKitOk (qo.getD (1 : Qp).half) CIPc Tripc HkSp := by exact ciKitOk_default _)
    -- (2026-12-14, #92 7709613090) the live lock's last-write accessor for a lending membership close (`ops.close`)
    (haccess : ∀ γ ci cl TM lw f, HkSp γ ci cl TM lw f ⊢
      ⌜loan = true → ∀ mm, TM mm ⊢ batchWrites lw γ.ph.q γ.ph.m0.1 ∗ (batchWrites lw γ.ph.q γ.ph.m0.1 -∗ TM mm)⌝
      := by intros; iintro -; ipureintro; intro h; cases h) :
    EtcdServer.apply.specTicketAt (GF := GF) (hG := hG) tk (fun m => ∃ γa, m = .on γa) links bucketPred qo CIPc Tripc HkSp (TMsc := TMsc) (TMsch := TMsch) (Chan := Chan) := by
  -- (R2d') `setAppliedIndex`'s replay case, for the window's replays
  have hSet1R := fun s E γr v v' L => hSet1 s E γr v v' L true
  simp only [↓reduceIte] at hSet1R
  -- (R2d-4) `setAppliedIndex`'s first case: not a replay
  have hSet1 := fun s E γr v v' L => hSet1 s E γr v v' L false
  simp only [Bool.false_eq_true, ↓reduceIte] at hSet1
  -- (R2d'a, Q23 (a)) `applyEntryNormal.spec`'s two cases: the replay (`v3 = false`) inside the
  -- window, the application (`v3`) past it
  have hAENR := fun s γ ci TM E ρ b e m st x γr k0 A₀ r γa sa rt h hr hbt =>
    hAEN s γ ci TM E ρ b e m st false x γr k0 none (W64 0) [] γa sa A₀ r rt h hr hbt trivial trivial
  simp only [Bool.false_eq_true, ↓reduceIte] at hAENR
  have hAEN := fun s γ ci TM E ρ b e m st x γr k0 ot v A γa sa A₀ r rt h hr hbt =>
    hAEN s γ ci TM E ρ b e m st true x γr k0 ot v A γa sa A₀ r rt h hr hbt trivial trivial
  simp only [↓reduceIte] at hAEN
  -- (R2d'a, swap batch 1) `applyConfChange.spec`'s replay case (`v3 = false`), for the window's
  -- replayed conf changes (the binders only the `v3` case reads at placeholders)
  have hACCR := fun (secured : Bool) s cc ep m cs E γs γB cl rs d al st lp lg bh ix lgh tl lid prs lgc cid (k0 : Nat)
      (A : List EntryModel) (U : w64 → Option (List GoString))
      (e : LogEntry) (hok : ccApplyOkM γs m)
      (hro : E.RO = srvRestOwnAtH secured E.authMode γB cl (srvObjsOn al st lp cl d.be U)) (hp : m.nodeId ≠ lid → m.nodeId ∈ prs)
      (hsz : GMap.size (GMap.insert m.nodeId (membership.ccMemberAt m) rs.mem) ≤ 2 ^ 62)
      (hcfg : GMap.size γs.raft.cfg ≤ 2 ^ 20) =>
    hACC secured (fun _ => iprop(True)) s cc ep m cs false null GoInterface.nil E apply.KChan.triv γs iprop(True) iprop(True) iprop(True)
      iprop(True) (W64 0) (W64 0) γB cl rs d al st lp none [] ⟨0, Membership.empty⟩ 0 Membership.empty e lg bh ix
      lgh tl lid prs lgc cid k0 A (U := U) hok (fun h => absurd h Bool.false_ne_true) hro (fun _ _ h => hp h)
      (fun h => absurd (hok.1.symm.trans h) (by decide : ¬ (W32 0 : w32) = W32 1)) (fun _ => hsz)
      (fun h => absurd h Bool.false_ne_true) hcfg (fun h => absurd h Bool.false_ne_true)
  simp only [Bool.false_eq_true, ↓reduceIte] at hACCR
  -- (swap batch 1) `applyConfChange.spec`'s `v3` case
  have hACC := fun secured PrW s cc ep m cs => hACC secured PrW s cc ep m cs true
  simp only [↓reduceIte] at hACC
  have hGI := wp_entryAt_GetIndex hGI
  have hGT := wp_entryAt_GetTerm hGT
  have hGTy := wp_entryAt_GetType hGTy
  intro s γ ci TM E ρ b es ents ms f0 ep cs rac st a at0 x γr k0 kv rp A γp dv w g sa rt hP hRB hne hfrom
    hok hciF hEok hEpk hdv hrt0 hbt
  obtain ⟨γa, hM⟩ := hP
  have hAuthOn : E.authOn = true := by rw [apply.AEnv.authOn_eq, hM]; rfl
  -- the mode on: the rows at `true` (`srvApplyKVOn`, `kvAppliedOn`)
  try rw [hAuthOn] at hEok
  try rw [logShapeM_true] at hEok
  try rw [hAuthOn]
  simp only [srvApplyKVM_true, kvAppliedM_true, srvRunH_apply_spec]
  wp_start as ⟨Hrtm, #Hsrv, #Hbw, #Hes, #Hents, Hst, Hbe, Happ, Hcs, #Hcv0, Hlr, Hgr, Hrdk, HKV, Hao, #Hlog0, #Hbc,
    #HWP, #HWA0, Hfs, Hka, HRS, #Hkb, %Hg0, Hdv, #Hdvr, Hrun, HAR, HtokR, #Hsup, #HtS⟩
  icases srvApRes_cfg_size s γr (ghostOf rp A) $$ HAR with ⟨HAR, %hsz20⟩
  ihave #Hsrv0 := Hsrv
  ihave #Pmem : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  iunfold isServerM at Hsrv
  icases Hsrv with ⟨%Hrd, #Hsci, #Hlp, ⟨%sv, #Hfl⟩, #Hat, -, #Hrn, -⟩
  ihave #Hat' := Hat
  iunfold srvAtomicsM at Hat'
  icases Hat' with ⟨#Hainv, -, #Hkvi⟩
  ihave #HatM : srvAtomicsM s E γr $$ []
  · (try rw [hAuthOn]); iexact Hat
  ihave #Hkvi : srvKVInvs E γr $$ []
  · iapply srvKVInvsM_true; iexact Hkvi
  ihave #Hkvi2 := Hkvi
  iunfold srvKVInvs at Hkvi2
  icases Hkvi2 with ⟨-, -, #Hrli, -⟩
  ihave %Hai0 := srvRaftLogInv_facts _ $$ Hrli
  iunfold kvBatchR at Hkb
  icases Hkb with ⟨#HlbB, #HlbA0, %HkB⟩
  iunfold batchCommittedIdx at Hbc
  ihave #Hsci' := Hsci
  iunfold isServerCI at Hsci'
  icases Hsci' with ⟨#Hcif, #Hci, #Hinv, -⟩
  iunfold srvFieldsAtM at Hfl
  icases Hfl with ⟨#Hlg, #Hlgnn, #Hw, #Hwok, %HE, %HEo, #Hhook, #Hls, #Hlok, #Hfc, #Hals,
    #Hcl, #Hrc, #Hq, #Hlgmu, #Hmid, #Hlead, #Het, #Htm, #Hnot, #Halm⟩
  obtain ⟨γB, Hobj, ⟨secured, HROeq, -⟩, -, dB, alB, stB, lpB, hkbB, hgbB, hHB, hmbB, -⟩ := HEo.2.2.2
  subst hHB
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave %Hesl := ownSlice_len _ _ _ $$ Hes
  ihave #Hents2 := Hents
  iunfold entriesAt at Hents2
  icases Hents2 with ⟨%Hel, #Hent⟩
  have Hlen : ms.length = sint.nat es.len := by rw [← Hel]; exact Hesl.1
  wp_auto
  wp_apply hInt as %fl1 -
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [fl1]
  isplitr
  · ipureintro; rfl
  iintro %fsl1 ⟨-, -⟩
  wp_auto
  wp_apply hDebug $$ []
  · iexact Hlgnn
  irename i => cnt
  irename i => iv
  rename_i ivp
  ipersist s
  ipersist raftAdvancedC
  ipersist ep
  ipersist es
  obtain ⟨Hf0pos, Hf0n, Hms⟩ := hfrom
  obtain ⟨Hpend, Hp0⟩ := hok
  have Hf0m1 : uint.Z (f0 - 1) = uint.Z f0 - 1 := by word
  rw [Hf0m1] at Hp0
  ihave HI : (∃ (j : w64) (st' : ApplyState) (a' t' : w64) (csl : Loc) (sb : Bool)
        (ai at' ivv : w64) (xj : apply.ApplyKV) (saj : auth.AuthState) (aw : w64) (Γ : List EntryModel),
      "cnt" ∷ i_ptr ↦ j ∗ "iv" ∷ ivp ↦ ivv ∗ "shouldStop" ∷ shouldStop_ptr ↦ sb ∗
      "appliedi" ∷ appliedi_ptr ↦ ai ∗ "appliedt" ∷ appliedt_ptr ↦ at' ∗
      "Hst" ∷ applyThreadOpt γ qo st' ∗ "Hbe" ∷ applyBackend γ ci b ∗ "Happ" ∷ ciApplying ci a' t' ∗
      "Hrtm" ∷ ciRaftTerm γ.ci rt ∗
      "Hcs" ∷ epConfState ep csl ∗ "#Hcv" ∷ epCsAt ρ.raft kv Γ csl ∗ "Hlr" ∷ srvLgReader s ∗ "Hgr" ∷ srvGoResLp s ρ.kv E ∗ "Hrdk" ∷ mvcc.api.mvccReaders E.γ 1 ∗ "Hfs" ∷ srvFS s ∗
      "HKV" ∷ srvApplyKVOn s E ρ.wait γ ρ.lw xj saj (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) ∗
      "HtokR" ∷ applyRights tk s γ E γr aw (ciEff γ st'.k) ∗
      "Hao" ∷ srvAppliedOwn γr aw ∗
      "#Hlog" ∷ appliedLogAt γr aw xj.log ∗
      -- (D22 J5) the write tokens taken, one per entry
      "#HWA" ∷ srvWTTaken γp.cnt (w + sint.nat j) ∗
      -- (AR-9) the consistent index's load supply
      "#Hld" ∷ ciLoadSupC (CIPc γr.raft.raft.cl γ.reg γ.dn) γr.raft.raft.cl γ st' rt ∗
      "Hka" ∷ kvAppliedOn γr.raft γr.kv Γ xj saj (kvLeases γr.kv Γ) ∗
      "HRS" ∷ srvRestRM E γr k0 rp (A ++ ms.take (sint.nat j)) ∗
      "HAR" ∷ srvApRes s γr k0 Γ ∗
      "Hdv" ∷ dvView ρ.raft kv dv Γ ∗
      "Hrun" ∷ srvRunH ρ.raft dv ∗
      "%Hxs" ∷ ⌜entriesStep (ciEff γ st.k) (srvClaimsM γr A) (ms.take (sint.nat j)) x xj⌝ ∗
      "Hphi" ∷ (∀ (appliedt appliedi : w64) (shouldStop : Bool),
        srvFS s ∗ ciRaftTerm γ.ci rt ∗ dvView ρ.raft kv dv (ghostOf rp (A ++ ms)) ∗ srvRunH ρ.raft dv ∗
        srvApRes s γr k0 (ghostOf rp (A ++ ms)) ∗
        (∃ (st' : ApplyState) (a' at' : w64) (csl : Loc) (g' : w64),
          applyThreadOpt γ qo st' ∗ applyRights tk s γ E γr g' (ciEff γ st'.k) ∗ applyBackend γ ci b ∗
          ciApplying ci a' at' ∗
          epConfState ep csl ∗ epCsAt ρ.raft kv (ghostOf rp (A ++ ms)) csl ∗ srvLgReader s ∗
          srvGoResLp s ρ.kv E ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvAppliedOwn γr g' ∗
          srvWTTaken γp.cnt (w + ms.length) ∗
          (∃ (x' : apply.ApplyKV) (sa' : auth.AuthState), srvApplyKVOn s E ρ.wait γ ρ.lw x' sa' (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) ∗
            ⌜entriesStep (ciEff γ st.k) (srvClaimsM γr A) ms x x'⌝ ∗ appliedLogAt γr g' x'.log ∗
            kvAppliedOn γr.raft γr.kv (ghostOf rp (A ++ ms)) x' sa'
              (kvLeases γr.kv (ghostOf rp (A ++ ms))) ∗
            srvRestRM E γr k0 rp (A ++ ms)) ∗ ciLoadSupC (CIPc γr.raft.raft.cl γ.reg γ.dn) γr.raft.raft.cl γ st' rt ∗
          ⌜uint.Z g' = uint.Z γr.raft.ai0 + (ghostOf rp (A ++ ms)).length ∧
            (ms.getLast?).map EntryModel.index = some appliedi ∧
            (ms.getLast?).map EntryModel.term = some appliedt ∧
            loopOk γ st' appliedi ∧
            uint.Z (ciEff γ st'.k) = max (uint.Z (ciEff γ st.k)) (uint.Z appliedi) ∧
            shouldStop = false⌝) -∗
        Φ (PairV (PairV #appliedt #appliedi) #shouldStop)) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z es.len⌝ ∗
      "%Hstj" ∷ ⌜st'.pending = false ∧
        uint.Z st'.p = max (uint.Z (ciEff γ st.k)) (uint.Z f0 - 1 + sint.Z j) ∧
        uint.Z (ciEff γ st'.k) = (if sint.Z j = 0 then uint.Z (ciEff γ st.k)
          else max (uint.Z (ciEff γ st.k)) (uint.Z f0 - 1 + sint.Z j))⌝ ∗
      "%Hlast" ∷ ⌜∀ m : EntryModel, 0 < sint.nat j → ms[sint.nat j - 1]? = some m →
        m.index = ai ∧ m.term = at'⌝ ∗
      "%Haw" ∷ ⌜uint.Z aw = uint.Z γr.raft.ai0 + Γ.length⌝ ∗
      "%HΓ" ∷ ⌜Γ = ghostOf rp (A ++ ms.take (sint.nat j))⌝ ∗ "%Hsb" ∷ ⌜sb = false⌝ : IProp GF)
    $$ [cnt iv shouldStop appliedi appliedt Hst Hbe Happ Hrtm Hcs Hlr Hgr Hrdk Hfs HKV Hao HΦ Hka HRS Hdv Hrun HAR HtokR]
  · iexists (W64 0), st, a, at0, cs, false, (W64 0), (W64 0), (W64 0), x, sa, g, ghostOf rp A
    simp only [named, show sint.nat (W64 0) = 0 from rfl, List.take_zero,
      List.append_nil]
    iframe
    iframe Hlog0 Hcv0
    isplitr
    · iexact HWA0
    isplitr
    · iexact Hsup
    ipureintro
    refine ⟨rfl, by word, ⟨Hpend, ?_, ?_⟩, fun m h => absurd h (by simp), Hg0, by simp, by simp⟩
    · rw [Hp0]; simp
    · simp
  wp_for HI
  wp_if_destruct
  · -- the `j`-th entry
    have hjl : sint.nat j < ms.length := by rw [Hlen]; (try simp at Hif); word
    list_elem ents (sint.nat j) as e
    list_elem ms (sint.nat j) as m
    -- (S5) the first entry applied is the first boot entry
    ihave %Hfb := srv_first_entry γr.raft A ms (sint.nat j) m Hm_lookup $$ [Hrli HlbB]
    · iframe Hrli HlbB
    ihave #He := Hent $$ %(sint.nat j) %e %m %He_lookup %Hm_lookup
    obtain ⟨hmidx, hmtyp⟩ := Hms (sint.nat j) m Hm_lookup
    -- the KV model (unit T1): the entry is the next of the committed raft log
    have hmem : m ∈ ms := List.mem_of_getElem? Hm_lookup
    -- the entry's premise at the KV's log, from its shape and the log's smallness (D19c's move)
    imod srvApplyKVOn_small hPers hReach hRB s E γr ρ.wait xj saj (Chan γ ρ.lw) $$ Hkvi HKV with ⟨%Hsmall, HKV⟩
    icases srvApplyKVOn_authOn s E ρ.wait xj saj (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) $$ HKV with ⟨HKV, %HaOnj⟩
    have hOk1 : m.typ = W32 0 → entryOkOn E.lm xj m := fun ht =>
      entryOkOn_of_shape xj m (hEok m hmem) ht Hsmall.1 Hsmall.2 (HaOnj.trans hAuthOn) (hEpk m hmem)
    have hjn' : ((sint.nat j : Nat) : Int) = sint.Z j := by
      unfold sint.nat; exact Int.toNat_of_nonneg Hj.1
    have hlenA : (A ++ ms.take (sint.nat j)).length = A.length + sint.nat j := by
      rw [List.length_append, List.length_take]; omega
    have hiA : uint.Z m.index = uint.Z γr.raft.ai0 + (A ++ ms.take (sint.nat j)).length + 1 := by
      have := HkB.1; rw [hlenA]; push_cast; omega
    have htk : A ++ ms.take (sint.nat j + 1) = A ++ ms.take (sint.nat j) ++ [m] := by
      rw [List.append_assoc, List.take_add_one, Hm_lookup]; rfl
    have hpfx : A ++ ms.take (sint.nat j) ++ [m] <+: A ++ ms := by
      rw [← htk]; exact (List.prefix_append_right_inj A).mpr (List.take_prefix _ _)
    ihave #HlbJ : iprop(srvRLogLb γr.raft (A ++ ms.take (sint.nat j) ++ [m])) $$ []
    · iapply srvRLogLb_mono γr.raft _ _ hpfx $$ HlbB
    ihave #Hewo : iprop(entryWaitOk ρ E m) $$ []
    · iunfold batchWaitOk at Hbw
      iapply Hbw
      ipureintro; exact List.mem_of_getElem? Hm_lookup
    ihave #Hcm : iprop(committedAtLeast γr m.index) $$ []
    · iapply Hbc
      ipureintro; exact List.mem_of_getElem? Hm_lookup
    have hjs : sint.nat (j + W64 1) = sint.nat j + 1 := by
      show (sint.Z (j + W64 1)).toNat = (sint.Z j).toNat + 1
      have : sint.Z (j + W64 1) = sint.Z j + 1 := by word
      rw [this]; omega
    have htk2 : A ++ ms.take (sint.nat (j + W64 1)) = A ++ ms.take (sint.nat j) ++ [m] := by
      rw [hjs]; exact htk
    have hconf : m.typ ≠ W32 0 → batchStep (ciEff γ st.k) (srvClaimsM γr A (ms.take (sint.nat j))) m xj xj := by
      intro hn; unfold batchStep; rw [ite_eq_right hn]
    have Hlt : sint.Z j < sint.Z es.len := by
      first | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
    (try wp_auto)
    simp only [show (0 ≤ sint.Z j ∧ sint.Z j < sint.Z es.len) from ⟨Hj.1, Hlt⟩, _root_.and_self,
      ↓reduceIte]
    wp_apply wp_load_slice_index es (sint.Z j) ents DFrac.discard e Hj.1 $$ [] as -
    · iframe Hes; ipureintro; exact He_lookup
    (try wp_auto)
    simp only [show (0 ≤ sint.Z j ∧ sint.Z j < sint.Z es.len) from ⟨Hj.1, Hlt⟩, _root_.and_self,
      ↓reduceIte]
    wp_apply wp_load_slice_index es (sint.Z j) ents DFrac.discard e Hj.1 $$ [] as -
    · iframe Hes; ipureintro; exact He_lookup
    (try wp_auto)
    -- `index := s.consistIndex.ConsistentIndex()`
    ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
    · iPkgInit
    ihave #Hrpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
    · iPkgInit
    wp_apply_core (wp_ci_getOpt (qo := qo) (Rw := TRow.triv) hCI _ γ ci b rt st' Hstj.1
        (links γr k0 ρ.lw) (ops.move γ γr k0 ρ.lw)) $$ [Hst Hbe Hrtm]
      [cnt iv shouldStop appliedi appliedt Happ Hcs Hlr Hgr Hrdk Hfs HKV Hao Hphi e Hka HRS Hdv Hrun HAR HtokR]
    · iframe Hcipkg Hci Hinv Hst Hbe Hrtm
      iapply ciLoadSupC_get; iexact Hld
    iintro ⟨Hst, Hbe, Hrtm⟩
    obtain ⟨hlp, hlpp, hlpe, hlc⟩ := stLoaded_facts γ st'
    wp_pure
    wp_pure
    -- (E3p) a second receipt, for the entry's admin step (`applyEntryNormal.specOn`'s `⧗ 1`)
    wp_bind (App (Val (GoInstruction (GoZeroVal _))) (Val _))
    iapply wp_go_step_receipt'
    case hv => exact isPanic_intoVal _
    inext
    iintro Hr2 -
    iapply wp_value'
    wp_alloc index_ptr as index
    wp_pure
    wp_pure
    wp_pure
    wp_store
    wp_pure
    wp_pure
    wp_pure
    wp_pure
    wp_pure
    wp_pure
    wp_pure
    wp_pure
    wp_load
    wp_pure
    wp_pure
    -- the Go step resolving `zap.Uint64` gives a time receipt (D19b), for which the budget gives
    -- the entry's write token
    wp_bind (App (Val (GoInstruction (FuncResolve _ _))) (Val _))
    iapply wp_go_step_receipt'
    case hv => exact isPanic_intoVal _
    inext
    iintro Hr Hlc
    iapply wp_value'
    -- (2026-10-19, D21 M3) the token's count, past the entry's index
    imod srvWTPool_take_nOn s E γp ρ.wait xj saj (w + sint.nat j) (Chan γ ρ.lw) $$ HWP Hr Hlc HWA HKV
      with ⟨Hwt, #HWA1, HKV⟩
    ihave #HWA2 : srvWTTaken γp.cnt (w + sint.nat (j + W64 1)) $$ []
    · rw [hjs, ← Nat.add_assoc]
      iexact HWA1
    (try wp_auto)
    -- the `Debug` log; (auth-schema-fix F1) three more receipts, at the resolutions of `GetTerm`,
    -- the third `zap.Uint64` and `GetType`, for an admin entry's three write tokens
    -- (`applyEntryNormal.specOn`'s `apply.adminWTs E`)
    wp_apply hU64 as %fl2 -
    wp_apply hGI $$ [He] as -
    · iframe He
    wp_apply +noauto hU64 as %fl3 -
    wp_to_resolve
    first
      | wp_bind (App (Val (GoInstruction (FuncResolve _ _))) (Val _))
      | wp_bind (App (Val (GoInstruction (MethodResolve _ _))) (Val _))
    iapply wp_go_step_receipt'
    case hv => exact isPanic_intoVal _
    inext
    iintro Hrx1 Hlx1
    iapply wp_value'
    imod srvWTPool_take_extraOn s E γp ρ.wait xj saj (Chan γ ρ.lw) $$ HWP Hrx1 Hlx1 HKV with ⟨Hwx1, HKV⟩
    wp_apply +noauto hGT $$ [He] as -
    · iframe He
    wp_to_resolve
    first
      | wp_bind (App (Val (GoInstruction (FuncResolve _ _))) (Val _))
      | wp_bind (App (Val (GoInstruction (MethodResolve _ _))) (Val _))
    iapply wp_go_step_receipt'
    case hv => exact isPanic_intoVal _
    inext
    iintro Hrx2 Hlx2
    iapply wp_value'
    imod srvWTPool_take_extraOn s E γp ρ.wait xj saj (Chan γ ρ.lw) $$ HWP Hrx2 Hlx2 HKV with ⟨Hwx2, HKV⟩
    wp_apply +noauto hU64 as %fl4 -
    wp_to_resolve
    first
      | wp_bind (App (Val (GoInstruction (FuncResolve _ _))) (Val _))
      | wp_bind (App (Val (GoInstruction (MethodResolve _ _))) (Val _))
    iapply wp_go_step_receipt'
    case hv => exact isPanic_intoVal _
    inext
    iintro Hrx3 Hlx3
    iapply wp_value'
    imod srvWTPool_take_extraOn s E γp ρ.wait xj saj (Chan γ ρ.lw) $$ HWP Hrx3 Hlx3 HKV with ⟨Hwx3, HKV⟩
    wp_apply hGTy $$ [He] as -
    · iframe He
    ihave Hawt : apply.adminWTs E $$ [Hwx1 Hwx2 Hwx3]
    · iunfold apply.adminWTs
      isplitl [Hwx1]; · iapply srvWT_bkWTFor; iexact Hwx1
      isplitl [Hwx2]; · iapply srvWT_bkWTFor; iexact Hwx2
      iapply srvWT_bkWTFor; iexact Hwx3
    (try wp_auto)
    wp_apply hStr as %fl5 -
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [fl2, fl3, fl4, fl5]
    isplitr
    · ipureintro; rfl
    iintro %fsl2 ⟨-, -⟩
    (try wp_auto)
    wp_apply hDebug $$ []
    · iexact Hlgnn
    (try wp_auto)
    try simp only [api.membership.ApplyV2storeOnly, api.membership.ApplyBoth]
    (try wp_auto)
    wp_apply hGI $$ [He] as -
    · iframe He
    (try wp_auto)
    wp_if_destruct
    · -- above `ci`: `ApplyBoth`
      have hgt : uint.Z (ciEff γ st'.k) < uint.Z m.index := by
        first | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif) | word
      have hpast : rp.A₀.length ≤ (A ++ ms.take (sint.nat j)).length := by
        have hce0' : uint.Z (ciEff γ st.k) ≤ uint.Z (ciEff γ st'.k) := by
          rw [Hstj.2.2]; split <;> omega
        have := HkB.2.2.1; omega
      -- (R2d') past the window: the ghost log is Go's
      have hΓe : Γ = A ++ ms.take (sint.nat j) := by rw [HΓ]; exact ghostOf_past _ _ hpast
      subst hΓe
      ihave HRS : srvRestM E γr k0 (A ++ ms.take (sint.nat j)) $$ [HRS]
      · rw [← srvRestRM_past E γr rp _ hpast]; iexact HRS
      have hawA : uint.Z aw = uint.Z γr.raft.ai0 + (A ++ ms.take (sint.nat j)).length := Haw
      have hkbm : (uint.Z (ciEff γ st.k) < uint.Z m.index ↔ uint.Z γr.kv.c0 < uint.Z m.index) :=
        HkB.2.2.2.2.2 m hmem (by omega)
      wp_apply hGI $$ [He] as -
      · iframe He
      wp_apply hGT $$ [He] as -
      · iframe He
      (try wp_auto)
      wp_apply hSAI $$ [Happ] as Happ
      · iframe Happ
      (try wp_auto)
      wp_apply hGTy $$ [He] as -
      · iframe He
      (try wp_auto)
      -- the arithmetic: the entry is the next to process
      obtain ⟨hpend', hp', hc'⟩ := Hstj
      have hjnat : (sint.nat j : Int) = sint.Z j := by
        unfold sint.nat; exact Int.toNat_of_nonneg Hj.1
      have hidxZ : uint.Z m.index = uint.Z f0 + sint.Z j := by rw [hmidx, hjnat]
      have hjlt : sint.Z j < (ms.length : Int) := by
        have := hjl; unfold sint.nat at this; omega
      have hce0 : uint.Z (ciEff γ st.k) ≤ uint.Z (ciEff γ st'.k) := by
        rw [hc']; split <;> omega
      have hpZ : uint.Z st'.p = uint.Z f0 - 1 + sint.Z j := by
        rw [hp']; omega
      have hip : m.index = st'.p + 1 := by
        apply BitVec.eq_of_toNat_eq
        have h1 := hidxZ; have h2 := hpZ
        simp only [uint.Z] at h1 h2 ⊢
        rw [BitVec.toNat_add]; simp; omega
      have hj1 : sint.Z (j + W64 1) = sint.Z j + 1 := by word
      rcases hmtyp with h0 | ⟨h1, hcc⟩
      · -- a normal entry
        simp only [h0, _root_.decide_true]
        (try wp_auto)
        -- (linkv-txn stage B1) the entry's registration, for the member's own ids
        ihave ⟨%ot, #Hreg⟩ := entryRegd_of_wait ρ E m h0 $$ [Hewo]
        · iframe Hewo; iapply isServerM_waitIs _ _ _ _ _ _ _ (links γr k0 ρ.lw) (bucketPred γr k0 γ.ph.ls)
            (CIP := CIPc γr.raft.raft.cl) (HkS := HkSp) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ Hsrv0
        ihave HtokR : applyRights tk s γ E γr m.index (ciEff γ (stLoaded γ st').k) $$ [HtokR]
        · rw [hlc]; iapply applyRights_mono tk s γ E γr aw m.index _ _ (by omega) (Int.le_refl _) $$ HtokR
        icases srvApRes_cover s γr (A ++ ms.take (sint.nat j)) $$ HAR with ⟨HAR, %Hmc⟩
        ihave #Hsup := ciTripSup_at _ _ _ ms m hmem $$ HtS
        wp_apply (hAEN s γ ci TM E ρ b e m (stLoaded γ st') xj γr k0 ot aw
            (A ++ ms.take (sint.nat j)) γa saj [] (restModel γr.kv.c0 γr.raft.raft.boot []) rt hM hrt0 hbt)
            $$ [Hst Hbe Hrtm Happ Hlr Hgr Hrdk Hfs HKV Hwt Hao Hka HRS Hr2 Hawt HtokR]
          as ⟨Hbe, Hrtm, Hlr, Hgr, Hrdk, Hfs, ⟨%x1, %out1, %sa1, HKV, %Hstep1, -, Hpre, Hka, HRS⟩, Hpost, HtokR⟩
        · (try rw [ite_eq_left rfl])
          iframe Hsup Hsrv0 Hewo He Hst Hbe Hrtm Happ Hlr Hgr Hrdk Hfs HKV Hwt Hr2 Hawt Hao Hlog Hcm Hka HRS %Hmc HlbJ HtokR
          isplitr
          · iexact Hreg
          isplitr
          · ipureintro
            exact ⟨hawA, hkbm.1 (by omega)⟩
          isplitr
          · ipureintro; omega
          -- (authnPos P1, 2026-12-08) the consistent index is the entry's index - 1, and positive: below it
          -- the loop's invariant (P2's `hciF` at the batch's first entry), above it `hgt`; at 0 the entry
          -- would be the log's first, a boot conf change (`Hfb`), not a normal entry
          have hf1 : uint.Z (f0 - 1) = uint.Z f0 - 1 := by have := Hf0pos; word
          have hlow : uint.Z f0 - 1 + sint.Z j ≤ uint.Z (ciEff γ st'.k) := by
            rw [hc']; split <;> omega
          have hceq : uint.Z (ciEff γ st'.k) + 1 = uint.Z m.index := by omega
          have hcpos : 1 ≤ uint.Z (ciEff γ st'.k) := by
            have hai0 : 0 ≤ uint.Z γr.raft.ai0 := by word
            have hidxw : uint.Z m.index = uint.Z aw + 1 := by omega
            by_cases hc0 : 1 ≤ uint.Z (ciEff γ st'.k)
            · exact hc0
            · have hAj : A ++ ms.take (sint.nat j) = [] :=
                List.eq_nil_of_length_eq_zero (by omega)
              exact absurd (Hfb hAj).2.1 (by rw [h0]; decide)
          ipureintro
          refine ⟨⟨hlp ▸ hpend', hOk1 h0, h0, hRB⟩, ?_⟩
          rw [hlpp, hlc]
          exact ⟨⟨hip, by omega, hgt, stLoaded_idem γ st'⟩, hceq, hcpos⟩
        have hb1 : batchStep (ciEff γ st.k) (srvClaimsM γr A (ms.take (sint.nat j))) m xj x1 := by
          unfold batchStep; rw [ite_eq_left h0]
          refine ⟨out1, ?_⟩
          rw [decide_eq_true (show uint.Z (ciEff γ st.k) < uint.Z m.index by omega)]
          exact Hstep1
        (try rw [ite_eq_left rfl])
        icases Hpost with ⟨Happ, %eff', Hst⟩
        (try wp_auto)
        wp_apply hGI $$ [He] as -
        · iframe He
        imod srvApplyKVOn_writer hPers hReach s E γr ρ.wait x1 sa1 (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) $$ Hkvi HKV with
          ⟨HKV, #Hcert, -, -, -⟩
        -- (E3u) the auth state at the log through `m.index` published, for the applied index
        imod srvApplyKVOn_appliedPub hPers s E ρ.wait x1 sa1 γa hM γr _ m.index
          (by have := hiA; simp only [List.length_append, List.length_singleton] at this ⊢; omega) (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) $$
          Hkvi HKV Hka
          with ⟨HKV, Hka, #HpubI⟩
        wp_apply (hSet1 s E γr aw m.index x1.log) $$ [Hpre] as ⟨Hao, -, #Hlog'⟩
        · (try rw [hAuthOn]); iframe #; iframe Hpre
        (try wp_auto)
        wp_apply hGT $$ [He] as -
        · iframe He
        wp_apply hSet2 $$ [$HatM]
        (try wp_auto)
        wp_apply hGI $$ [He] as -
        · iframe He
        wp_apply hGT $$ [He] as -
        · iframe He
        (try wp_auto)
        ihave Hdv := dvView_normal ρ.raft kv dv _ m h0 $$ Hdv
        -- (2026-12-12, ledger ae1048086e) a normal entry comes after the boot log
        ihave %HGn := srvBootPast_normal_inv γr.raft k0 (A ++ ms.take (sint.nat j)) m h0 $$ [Hrli HlbJ]
        · iframe Hrli HlbJ
        ihave HAR := srvApRes_normal s γr _ m h0 HGn $$ HAR
        -- (I-N; member-start lead 15) a normal entry keeps the applied members
        ihave #Hcv1 : epCsAt ρ.raft kv (A ++ ms.take (sint.nat j) ++ [m]) csl $$ []
        · iapply epCsAt_snoc_same ρ.raft kv (A ++ ms.take (sint.nat j)) m csl
            (fun hA0 => absurd (Hfb hA0).2.1 (by rw [h0]; decide))
            (by rw [← List.append_assoc]; exact srvMemIds_snoc_normal _ _ _ _ m h0)
          iexact Hcv
        ihave HtokR : applyRights tk s γ E γr m.index (ciEff γ m.index) $$ [HtokR]
        · have hci0 : ciEff γ m.index = m.index := by
            unfold ciEff; rw [ite_eq_right (by intro h; rw [h] at hgt; revert hgt; word)]
          rw [hci0]; iexact HtokR
        ihave HRS : srvRestRM E γr k0 rp (A ++ ms.take (sint.nat j) ++ [m]) $$ [HRS]
        · rw [srvRestRM_past E γr rp _ (by have := hpast; simp only [List.length_append, List.length_singleton] at this ⊢; omega)]
          iexact HRS
        wp_for_post
        iframe
        iexists j + W64 1, ⟨m.index, m.index, eff', false⟩, m.index, m.term, csl, sb,
          m.index, m.term, j, x1, sa1, m.index, A ++ ms.take (sint.nat j) ++ [m]
        simp only [named]
        rw [htk2]
        iframe
        iframe Hcv1
        isplitr
        · iexact Hlog'
        isplitr
        · iexact HWA2
        have hidx0 : m.index ≠ W64 0 := by
          intro h
          have h' : uint.Z m.index = 0 := by rw [h]; rfl
          omega
        isplitr
        · iapply (ciLoadSupC_of_loaded _ _ γ ⟨m.index, m.index, eff', false⟩ rt
            (stLoaded_self_of_k0 γ _ (fun h => absurd h hidx0)))
        ipureintro
        refine ⟨by rw [hjs]; exact entriesStep_take_succ _ _ ms _ m x xj x1 Hm_lookup Hxs hb1,
          by omega, ⟨by simp, ?_, ?_⟩, ?_, by have := hiA; simp only [List.length_append, List.length_singleton] at this ⊢; omega,
          (ghostOf_past _ _ (by have := hpast; simp only [List.length_append, List.length_singleton] at this ⊢; omega)).symm,
          by first | exact Hsb | simp⟩
        · rw [hj1]; omega
        · rw [ite_eq_right (by omega), hj1]
          have hce : ciEff γ m.index = m.index := by unfold ciEff; rw [ite_eq_right hidx0]
          rw [hce]; omega
        · intro m' _ hm'
          have : sint.nat (j + W64 1) - 1 = sint.nat j := by
            show (sint.Z (j + W64 1)).toNat - 1 = (sint.Z j).toNat
            rw [hj1]; omega
          rw [this, Hm_lookup] at hm'
          cases hm'
          exact ⟨rfl, rfl⟩
      · -- a conf change
        have hne0 : decide (m.typ = W32 0) = false := by rw [h1]; decide
        simp only [h1]
        ihave ⟨%Hnn, %d, #Hd, #Hds⟩ := entryAt_fields _ _ $$ He
        (try wp_auto)
        wp_apply (hMU.1 cc_ptr _ d m.data DFrac.discard hcc) $$ [cc] as ⟨⟨%cm, Hcc, %Hdec⟩, -⟩
        · iframe cc Hds
        ihave #Hccw : iprop((□ ∀ Ψ, reqWaitR ρ E (ccIdOf m.data) Ψ -∗ False) ∗
            ⌜ccPolOk ρ.raft.raft m.data⌝) $$ []
        · have he : entryWaitOk ρ E m =
              iprop(reqWaitNone ρ (ccIdOf m.data) ∗
                ⌜ccPolOk ρ.raft.raft m.data⌝) := by
            unfold entryWaitOk; rw [ite_eq_right (by rw [h1]; decide)]
          rw [he]
          icases Hewo with ⟨#Hn, %Hp⟩
          iframe %Hp
          iapply reqWaitNone_none $$ Hn
        icases Hccw with ⟨#Hccf, %Hcb⟩
        ihave #HccfM := reqWaitRM_none ρ E (ccIdOf m.data) $$ Hccf
        (try wp_auto)
        have hpre : (stLoaded γ st').pending = false ∧ m.index = (stLoaded γ st').p + 1 ∧
            uint.Z (stLoaded γ st').p < uint.Z m.index ∧
            uint.Z (ciEff γ (stLoaded γ st').k) < uint.Z m.index ∧
            stLoaded γ (stLoaded γ st') = stLoaded γ st' := by
          rw [hlp, hlpp, hlc]; exact ⟨hpend', hip, by omega, hgt, stLoaded_idem γ st'⟩
        -- (d6 round (B) B2, layer C) a conf change is a KV identity (the close's and the skip's identity row)
        have hidC : kvModel γr.kv (A ++ ms.take (sint.nat j) ++ [m]) = kvModel γr.kv (A ++ ms.take (sint.nat j)) :=
          kvModel_snoc_nonwrite γr.kv _ m (Or.inr (Or.inl (by rw [h1]; decide)))
        -- (keepfix (c) step 1) the entry's triple at the mirror (the hook's, the skip's store)
        ihave #HcpM := isServerM_ciPair _ _ _ _ _ _ _ (A ++ ms.take (sint.nat j)) m (links γr k0 ρ.lw)
          (bucketPred γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl) (HkS := HkSp) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ Hsrv0 HlbJ
        ihave #HtA := ciTripSup_at _ _ _ ms m hmem $$ HtS
        ihave #HcpT : □ Tripc γr.raft.raft.cl m.index m.term rt $$ []
        · imodintro; iunfold ciTripAt at HtA; iapply HtA; iexact HcpM
        obtain ⟨HEP, HEf, HEnn⟩ := HE
        -- (R8, 2026-11-07) the backend at the batch lock `E.Pk dB` (`srvBeHooked`, in `Halm`) and its
        -- frozen hook (the KV resources'), for `applyConfChange`'s restated member writes
        ihave ⟨HKV, #HplhB⟩ := srvApplyKVOn_hookRO s E ρ.wait xj saj dB hkbB (Chan γ ρ.lw) $$ HKV
        ihave #HbhB : srvBeHooked s γ ci γr.raft.raft.cl E (PrW := bucketPred γr k0 γ.ph.ls) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ []
        · icases Halm with ⟨-, #Hbh, -⟩; iexact Hbh
        iunfold srvBeHooked at HbhB
        icases HbhB with ⟨%Bh, %bhh, %lghh, %gxh, %Hbhp, -, -, -, #HisBh, -⟩
        obtain ⟨HtieB, -, -, HPkB, -, -, -, -, hbnB, hbPB, -⟩ := Hbhp
        have hBh : Bh = dB := (srvBkTie_inj dB Bh (hkbB.symm.trans HtieB)).symm
        subst Bh
        ihave #HisBkE : backend.isBackend dB.γB dB.P (mvcc.api.mvccW gxh) (E.Pk dB) dB.be (bucketPred γr k0 γ.ph.ls) $$ []
        · rw [HPkB]; iapply (srvHookLock_backend γ _ _ _ _ _ (bucketPred γr k0 γ.ph.ls) _); iexact HisBh
        icases srvApplyKVOn_ua_rt_poolL s E ρ.wait xj saj (Chan γ ρ.lw) $$ HKV with
          ⟨%ua, %dP, %HdP, Hua, #Happlier, Hrt, HplP, #HbeRO, HlhB, HubB, Hauth, HKVk⟩
        ihave ⟨Hka, %hsaJ⟩ := kvAppliedOn_sa γr (A ++ ms.take (sint.nat j)) xj saj $$ Hka
        -- (2026-11-02, the backend-auth-split stage) the current backend's reader pool, for
        -- `applyConfChange`, and the apply thread's token (`srvGoRes`'s)
        have hPB : dB = dP := srvBkTie_inj dB dP (hkbB.symm.trans HdP)
        subst dP
        ihave Hwt := srvWT_at E dB hkbB $$ Hwt
        iunfold srvGoResLp at Hgr
        icases Hgr with ⟨Hgr, HgrR, HgrC, #HgrA⟩
        iunfold srvGoRes at Hgr
        icases Hgr with ⟨HgrW, HthT⟩
        -- (D43 M3) the driver's view: the entry is the next conf entry of the batch's log
        have hrest : A ++ ms = A ++ ms.take (sint.nat j) ++ m :: ms.drop (sint.nat j + 1) := by
          have hdj : ms.drop (sint.nat j) = m :: ms.drop (sint.nat j + 1) := by
            rw [List.drop_eq_getElem_cons hjl]
            obtain ⟨_, hm⟩ := List.getElem?_eq_some_iff.1 Hm_lookup
            rw [hm]
          rw [List.append_assoc, ← hdj, List.take_append_drop]
        ihave #Hdvr' : iprop(dvRes s ρ.raft dv ((A ++ ms.take (sint.nat j)) ++
            m :: ms.drop (sint.nat j + 1))) $$ []
        · rw [List.append_assoc, ← hrest]; iexact Hdvr
        ihave %HidxJ := srvRLogLb_idx _ _ $$ HlbJ
        -- (D43 M5e) the apply thread's membership resource around the conf change
        have hidxA : uint.Z m.index = (γr.raft.pre ++ (A ++ ms.take (sint.nat j))).length + 1 := by
          rw [hiA, Hai0]; simp
        have hρr : ρ.raft = γr.raft := by rw [← Hrd]
        -- (2026-12-12, ledger d8152dcf9a) the entry ends the boot log only with every boot member after it
        ihave %Hcross := restModelAt_cross_inv γr k0 (A ++ ms.take (sint.nat j)) m HkB.2.2.2.1 $$ [Hrli HlbJ]
        · iframe Hrli HlbJ
        -- (2026-10-30, the repair) no `RemoveNode` committed before the entry (static membership)
        ihave #HlbL : iprop(srvRLogLb γr.raft (A ++ ms.take (sint.nat j))) $$ []
        · iapply srvRLogLb_mono γr.raft _ _ (List.prefix_append _ _) $$ HlbJ
        -- (I-N; member-start lead 14, codex-1's `srvMemIds_cc_inv`) the applied members hold the first voters, and at a
        -- bootstrap position the entry's change is that voter's, validated: what raft's boot-pending law takes
        imod srvMemIds_cc_inv γr.raft kv (A ++ ms.take (sint.nat j)) m cm Hdec $$ [$Hrli $HlbJ] with %HccBoot
        -- (I-N; member-start lead 24a) the applied members' ids before and after the entry, `vs.take (max kv n)`
        imod srvMemIds_rlog γr.raft kv (A ++ ms.take (sint.nat j)) $$ [$Hrli $HlbL] with %HWJ
        imod srvMemIds_rlog γr.raft kv (A ++ ms.take (sint.nat j) ++ [m]) $$ [$Hrli $HlbJ] with %HWJ'
        -- (T4 of `notes/ttlhttp-plan.md`) with a view, a fresh start (`dvOk`: `pre = []`, `c0 = 0`), and the
        -- members' peer URLs the same before and after the entry (`committed_peerURLs_eq`)
        have hfr : ∀ γn, dv = some γn → γr.raft.pre = [] ∧ γr.kv.c0 = W64 0 := fun γn h => by
          obtain ⟨-, -, hpre, -, hkc⟩ := hdv.2 γn h
          exact ⟨by rw [← hρr]; exact hpre, hkc⟩
        ihave HpeW : iprop(|={⊤}=> ⌜(∃ γn, dv = some γn) → ∀ f,
            ((restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ (A ++ ms.take (sint.nat j) ++ [m]))).mem !! f).map
              apply.MemberM.peerURLs =
            ((restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ (A ++ ms.take (sint.nat j)))).mem !! f).map
              apply.MemberM.peerURLs⌝) $$ []
        · rcases hdvc : dv with _ | γn
          · imodintro; ipureintro; rintro ⟨_, h⟩; cases h
          · obtain ⟨hpre, hkc⟩ := hfr γn hdvc
            imod committed_peerURLs_eq γr.raft _ _ hpre $$ Hrli HlbL HlbJ with %Hpe
            imodintro; ipureintro; intro _
            rw [hpre, hkc, List.nil_append, List.nil_append]; exact Hpe
        imod HpeW with %Hpe
        -- (k0) the bucket part at `k0` the model's (`restModelAt_bk_inv`, `c0 ≤ ai0` from `kvBatchR`)
        ihave %hbkJ := restModelAt_bk_inv γr k0 (A ++ ms.take (sint.nat j)) HkB.2.2.2.1 $$ [$Hrli $HlbL]
        -- (I-N; member-start lead 15) and at the view's `kv`
        ihave %hbkV := restModelAt_bk_inv γr kv (A ++ ms.take (sint.nat j)) HkB.2.2.2.1 $$ [$Hrli $HlbL]
        -- (k0, 2026-12-12) raft's voters members of the applied members (`ccMembRes_cfg_mem`), the boot members
        -- voters and the applied members' peer URLs the boot's (`restModelAt_bootUrls_inv`); with a view, the
        -- applied log's members' peer URLs the boot's (`committed_peerURLs`)
        imod restModelAt_bootUrls_inv γr k0 (A ++ ms.take (sint.nat j)) HkB.2.2.2.1 $$ Hrli HlbL with %HbU
        obtain ⟨HuJ, HbCJ, -⟩ := HbU
        ihave HpbW : iprop(|={⊤}=> ⌜(∃ γn, dv = some γn) → ∀ f,
            ((restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ (A ++ ms.take (sint.nat j)))).mem !! f).map
              apply.MemberM.peerURLs = ((memBoot γr.raft.raft.boot) !! f).map apply.MemberM.peerURLs⌝) $$ []
        · rcases hdvc : dv with _ | γn
          · imodintro; ipureintro; rintro ⟨_, h⟩; cases h
          · obtain ⟨hpre, hkc⟩ := hfr γn hdvc
            imod committed_peerURLs γr.raft _ hpre $$ Hrli HlbL with %Hpb
            imodintro; ipureintro; intro _
            rw [hpre, hkc, List.nil_append]; exact Hpb
        imod HpbW with %Hpb
        iunfold srvRLogLb at HlbL
        icases HlbL with ⟨#HlbL, %HidxL⟩
        imod srv_noRemovedIn γr.raft (A ++ ms.take (sint.nat j)) ⊤ CoPset.subseteq_top
          $$ [$Hrli $HlbL] with %Hnr
        -- (route B) no promotion validates on the applied log's rest model
        imod srv_promote_novalid γr.raft (A ++ ms.take (sint.nat j)) γr.kv.c0 ⊤ CoPset.subseteq_top
          HidxL $$ [$Hrli $HlbL] with %Hnpv
        icases srvApRes_cc s γr (A ++ ms.take (sint.nat j)) m cm ρ.raft hρr (by rw [h1]; decide) Hdec
          (by rw [← hρr]; exact Hcb cm Hdec) hidxA Hcross
          (fun hp => by rw [hbkJ]; exact Hnpv cm (Hcb cm Hdec).1 hp) $$ [HAR HlbJ] with
          ⟨%bh, %ix, %lgh, %tl, %lid, %cl', %lgc, %cid, %prs, #Hbh, #Hbhi, #Htr, #Hmid, #Hcl', #Hclg,
            #Hlgcnn, #Hcid, Hmr, %Hprem, HARk⟩
        · iframe HAR HlbJ
        ihave %Hcleq := typedPointsto_agree_wand _ _ _ _ _ $$ Hcl' Hcl
        subst Hcleq
        obtain ⟨Hloc, Hsz, Hlid⟩ := Hprem
        icases dvView_ccR s ρ.raft kv dv γr.kv.c0 lid (A ++ ms.take (sint.nat j)) (ms.drop (sint.nat j + 1))
          m cm h1 Hdec (fun γn h => by
            obtain ⟨-, -, hpre, hai, -⟩ := hdv.2 γn h
            obtain ⟨-, hkc⟩ := hfr γn h
            refine ⟨Hcb cm Hdec, by rw [hρr]; exact Hlid, ?_,
              by rw [hρr, ← HWJ.2.1]; exact HWJ.1,
              by rw [hρr, ← HWJ'.2.1]; exact HWJ'.1,
              by rw [hρr, hkc]; exact HccBoot.2⟩
            · apply withIdx_toLE
              rw [hpre, List.nil_append]
              have := srvIdxOkW_prefix _ _ _ HidxJ (List.prefix_append _ _)
              rw [← hρr, hai] at this
              exact this) $$ [Hdv Hrun] with
          ⟨%v, %m', Hdvp, %Hdvf, Hdvc⟩
        · iframe Hdv Hdvr' Hrun
        iunfold srvRestM at HRS
        icases HRS with ⟨HRS, Hclh, Htag⟩
        ihave Htag := srvTag_mono E γr _ (A ++ ms.take (sint.nat j) ++ [m]) (List.prefix_append _ _) $$ Htag
        ihave ⟨%f, %Hfbt, HRS, HLt, #HGI, #HRq, HEv⟩ := srvRestMB_open E γr (A ++ ms.take (sint.nat j)) $$ HRS
        have hmm := restModel_members γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ (A ++ ms.take (sint.nat j)))
        -- (2026-12-11) `ccMembRes` at the leased rest state's members (the same)
        ihave Hmr := ccMembRes_mono _ _ _ _ _ _ (apply.restLeasesWith f (srvIds E (appliedTableM γr
            (A ++ ms.take (sint.nat j))).ids) (restModelAt γr.kv.c0 γr.raft.raft.boot k0
            (γr.raft.pre ++ (A ++ ms.take (sint.nat j))))).mem
          (fun ps dir hd => by rw [apply.restLeasesWith_mem]; exact hd) $$ Hmr
        wp_apply (hACC secured (bucketPred γr k0 γ.ph.ls) s cc_ptr ep cm csl ci ua E (Chan γ ρ.lw) ρ.raft
          iprop(applyThreadOpt γ qo (stLoaded γ st') ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
            applyBackend γ ci b ∗ lendRead ρ.lw false ∗
            ⌜(stLoaded γ st').pending = false ∧ m.index = (stLoaded γ st').p + 1 ∧
              uint.Z (stLoaded γ st').p < uint.Z m.index ∧
              uint.Z (ciEff γ (stLoaded γ st').k) < uint.Z m.index ∧
              stLoaded γ (stLoaded γ st') = stLoaded γ st'⌝ ∗ □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw ∗ srvAuthApplyResB s E saj)
          iprop(hookDone γ TM ∗ applyThreadOpt γ qo { stLoaded γ st' with k := m.index, pending := true } ∗
            ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw ∗ srvAuthApplyResB s E saj)
          iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
            applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw ∗ srvAuthApplyResB s E saj)
          iprop(applyThreadOpt γ qo { { stLoaded γ st' with p := m.index } with k := m.index } ∗
            ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw ∗ srvAuthApplyResB s E saj)
          m.index m.term γB sv.cluster
          (apply.restLeasesWith f (srvIds E (appliedTableM γr (A ++ ms.take (sint.nat j))).ids)
            (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ (A ++ ms.take (sint.nat j)))))
          dB alB stB lpB dv
          (srvLE ρ.raft ((A ++ ms.take (sint.nat j)) ++ m :: ms.drop (sint.nat j + 1))) v
          (ρ.raft.pre ++ (A ++ ms.take (sint.nat j))).length m' m.toLE
          sv.lg bh ix lgh tl lid prs lgc cid k0 (A ++ ms.take (sint.nat j))
          (Hcb cm Hdec)
          (fun _ hp => by rw [ccValidOn_restLeasesWith, hbkJ]; exact Hnpv cm (Hcb cm Hdec).1 hp)
          HROeq (fun h => by simp at h) Hloc (by rw [apply.restLeasesWith_mem]; exact Hsz)
          (fun _ hty hval => by
            -- (T4) a validated `AddNode` re-adds a member with its peer URLs (`committed_peerURLs_eq`)
            obtain ⟨γn, hγ⟩ : ∃ γn, dv = some γn := by
              cases hd : dv with
              | none => exact absurd h1 (hdv.1 hd m hmem)
              | some γn => exact ⟨γn, rfl⟩
            obtain ⟨-, hkc⟩ := hfr γn hγ
            rw [ccValidOn_restLeasesWith, hbkJ] at hval
            -- the applied log's model re-adds it (`committed_peerURLs_eq`), so it is a boot member
            have hR : ((restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ (A ++ ms.take (sint.nat j)))).mem !!
                cm.nodeId).map apply.MemberM.peerURLs = some (membership.ccMemberAt cm).peerURLs := by
              rw [← Hpe ⟨γn, hγ⟩ cm.nodeId, ← List.append_assoc,
                restModel_append, restEntry_cc _ _ cm _ (by rw [h1]; decide) Hdec]
              have hpos : decide (uint.Z γr.kv.c0 < uint.Z m.index) = true := by
                rw [hkc]; simp only [decide_eq_true_eq]; rw [hidxA]; word
              rw [hpos]
              have hnp : membership.ccIsPromote cm.context = false := by
                cases hp : membership.ccIsPromote cm.context
                · rfl
                · rw [Hnpv cm hty hp] at hval; cases hval
              rw [ccRest_add cm _ (Or.inl hty) hnp hval, apply.RestM.putIn_mem]
              simp
            rw [Hpb ⟨γn, hγ⟩ cm.nodeId] at hR
            -- (2026-12-12, ledger 4d3ef33b1ec) the boot member's URLs, which the lock's URL map gives it
            refine ⟨?_, ?_⟩
            · first | exact hR | (rw [hρr]; exact hR)
            · simp only [membership.memUrls]
              first | exact hR | (rw [hρr]; exact hR))
          (by first | exact hsz20 | (rw [hρr]; exact hsz20) | (rw [← hρr]; exact hsz20))
          (fun _ => ⟨hkbB, hgbB, fun h => hdv.1 h m hmem h1,
            fun γn h => (by
              obtain ⟨-, hrule, -, -, -⟩ := hdv.2 γn h
              obtain ⟨hp1, hp2, hp3, hp4⟩ := Hdvf γn h
              rw [ccRaftEff_restLeasesWith, hrule, hbkJ]
              simp only [hρr] at hp1 hp2 hp3 hp4 ⊢
              exact ⟨hp1, hp2, _, hp3, Nat.le_trans (GMap.subseteq_size hp4) hsz20⟩),
            (by rw [restLeasesWith_lookup_other _ _ _ _ (by decide), hbkJ]; exact hmm.1),
            (by rw [restLeasesWith_lookup_other _ _ _ _ (by decide), hbkJ]; exact hmm.2), hmbB⟩))
          $$ [Hcc Hcs Hst Happ Hrtm Hbe HRS Hua Hdvp Hlr Hmr Hrt HplP HthT Hwt HlhB HubB Hauth]
          as %removed %err ⟨%Hrem, Hlr, Hua, ⟨%cm', %cs', Hcc, %hIdEq, Hcs, Hcsv⟩, HRS, Hpost, Hdvq, Hmr,
            Hrt, HplP, HthT⟩
        · rw [HEP, HEf]
          iframe Hcif Hua Happlier Hrn Hcc Hcs Hcl HRS Hdvp Hlg Hlr Hbh Hbhi Htr Hmid Hmr Hrt Hclg Hcid
            HplP HthT HbeRO
          isplitr
          · iexact Hlgnn
          isplitr
          · iexact Hlgcnn
          isplitr
          · ipureintro
            refine membersDecode_restLeasesWith _ _ _ ?_
            rw [hbkJ]
            exact membersDecode_restModel γr.kv.c0 γr.raft.raft.boot
              (γr.raft.pre ++ (A ++ ms.take (sint.nat j)))
          iframe Hwt
          isplitr
          · iexists _; iexact HisBkE
          isplitr
          · iexact HplhB
          isplitr
          · ipureintro; exact HEnn
          isplitr
          · -- (I-R; D67 layer 4b, lead 9) the hook's run at the names' mode (`hookSpec_run`), at the member save's lent
            -- read of the server's backend `dB` (`srvBeHooked`'s pins, the tie `srvBeTie`)
            iapply (hookAt_runOpt (Tripc γr.raft.raft.cl) _ qo rfl γ ci γr.raft.raft.cl TM ρ.lw E.f dB (stLoaded γ st')
              m.index m.term rt b _ (apply.bkRd dB) HEnn (fun _ => ⟨hbnB, hbPB, hbt dB hkbB, rfl⟩))
            iapply (hCIK.1 _ _ _ _ _ _); rw [← HEf]; iexact Hhook
          isplitr
          · iintro %hv
            have hnp : membership.ccIsPromote cm.context = false := by
              cases hp : membership.ccIsPromote cm.context
              · rfl
              · have hv' := hv
                rw [ccValidOn_restLeasesWith, hbkJ, Hnpv cm (Hcb cm Hdec).1 hp] at hv'
                cases hv'
            have hnext := memberBuckets_after γr k0 (A ++ ms.take (sint.nat j)) m cm (by rw [h1]; decide) Hdec
              (hkbm.1 (by omega)) (Hcb cm Hdec).1 f (srvIds E (appliedTableM γr (A ++ ms.take (sint.nat j))).ids) _ rfl hv hnp
            ihave %hTM := haccess γ ci γr.raft.raft.cl TM ρ.lw _ $$ Hhook
            ihave Hclose := ops.close γ TM γr ρ.lw E k0 secured (A ++ ms.take (sint.nat j)) m
              (stLoaded γ st') ci b rt hiA hpre hidC cm (by rw [h1]; decide) Hdec s γa hM dB hkbB f _ _ rfl hnext
              HkB.2.2.2.1 hTM
              $$ [$Hinv $Hlp $Hrli $HlbJ]
            iunfold backend.rbCloseS at Hclose
            iunfold backend.rbCloseS
            iintro %v0 %v1 %h0 %h2 %hoff ⟨⟨Hhd, Hst, Happ, Hrtm, Hbe, Hl, Hu, Hauth⟩, Hnc⟩ Hpr Hv
            rw [hsaJ]
            imod Hclose $$ %v0 %v1 %h0 %h2 %hoff [Hhd Hst Happ Hrtm Hbe Hl Hu Hauth Hnc] Hpr Hv
              with ⟨HPk, ⟨Hst, Happ, Hrtm, Hbe, Hl, Hu, Hauth, Hnc⟩, Hpr, Hv⟩
            · iframe Hhd Hst Happ Hrtm Hbe Hl Hu Hauth Hnc
            imodintro
            iframe HPk Hst Happ Hrtm Hbe Hl Hu Hauth Hnc Hpr Hv
          isplitr
          · iintro ⟨Hst, Happ, Hrtm, Hbe, Hl, %Hp, #Hct, Hu, Hauth⟩
            iframe Happ
            iintro Happ
            iframe Hst Hbe Happ Hrtm Hct Hl Hu Hauth
            ipureintro; exact Hp
          isplitr
          · iintro ⟨Hst, Happ, Hrtm, Hbe, Hl, -, -, Hu, Hauth⟩ %_Hcv
            rw [ccValidOn_restLeasesWith] at _Hcv
            imod (ops.skip γ (stLoaded γ st') m.index γr ρ.lw E k0 (A ++ ms.take (sint.nat j)) m hpre.1 hpre.2.1
              hpre.2.2.1 hiA.symm hidC cm (by rw [h1]; decide) Hdec _Hcv HkB.2.2.2.1) $$ Hinv Hlp Hrli HlbJ Hst with Hst
            wp_apply_core (wp_ci_advanceOpt (qo := qo) (Rw := TRow.triv) hSCI _ γ ci { stLoaded γ st' with p := m.index } m.index m.term rt
              hpre.1 (Int.le_refl _) hpre.2.2.2.1 (links γr k0 ρ.lw)
              (ops.advance γ γr k0 ρ.lw _ _)) $$ [Hst Hrtm] [Happ Hbe Hl Hu Hauth]
            · iframe Hcipkg Hci Hinv Hst Hrtm
              iright; imodintro; iapply (hCIK.2 _ _ _ _ _ _); iexact HcpT
            iintro Hst Hrtm
            iframe
            ipureintro; rfl
          iframe Hst Happ Hrtm Hbe HcpT HlhB HubB Hauth
          ipureintro; exact hpre
        have hpa : ∀ (g : w64 → w64) (T : List w64) (r : apply.RestM),
            ccPeersAfter true lid cm (apply.restLeasesWith g T r).bk prs = ccPeersAfter true lid cm r.bk prs :=
          fun g T r => by unfold ccPeersAfter; rw [ccValidOn_restLeasesWith]
        rw [hpa]
        -- (2026-12-11) the members after the change: the rest model's after the entry
        ihave Hmr := ccMembRes_mono _ _ _ _ _ _ (restModelAt γr.kv.c0 γr.raft.raft.boot k0
            (γr.raft.pre ++ (A ++ ms.take (sint.nat j) ++ [m]))).mem (fun ps dir hd => by
          rw [ccRest_restLeasesWith_mem] at hd
          rw [← List.append_assoc, restModelAt_append, restEntry_cc _ _ cm _ (by rw [h1]; decide) Hdec,
            decide_eq_true (hkbm.1 (by omega))]
          exact hd) $$ Hmr
        ihave HAR := HARk $$ %true Hmr
        -- (S5) `ep.confState` after the change: raft's answer, or, on a failed validation, as
        -- before, which reports the voters (the first entry validates on a fresh backend)
        ihave #Hcv1 : epCsAt ρ.raft kv (A ++ ms.take (sint.nat j) ++ [m]) cs' $$ [Hcsv]
        · obtain ⟨γn, hγ⟩ : ∃ γn, dv = some γn := by
            cases hd : dv with
            | none => exact absurd h1 (hdv.1 hd m hmem)
            | some γn => exact ⟨γn, rfl⟩
          icases Hcsv with (#Hv | %Hf)
          · -- (I-N; member-start lead 15) raft's answer reports `m'`, the applied members' after the entry
            -- (`dvView_ccR`'s)
            iapply epCsAt_of_is ρ.raft kv _ cs' m' (by rw [(Hdvf γn hγ).2.2.1]) $$ Hv
          · obtain ⟨hf, rfl⟩ := Hf
            have hA : A ++ ms.take (sint.nat j) ≠ [] := by
              intro hA0
              obtain ⟨hpre0, -, cm0, hcm0, hct0, hnp0⟩ := Hfb hA0
              obtain rfl : cm0 = cm := Option.some.inj (hcm0.symm.trans Hdec)
              have hbk : (restModel γr.kv.c0 γr.raft.raft.boot
                  (γr.raft.pre ++ (A ++ ms.take (sint.nat j)))).bk = restBootBk := by
                rw [hA0, hpre0]; rfl
              rw [ccValidOn_restLeasesWith, hbkJ, hbk, ccValidOn_boot cm0 hct0
                (membership.ccIsPromote_of _ _ _ hnp0)] at hf
              cases hf
            -- (I-N; member-start lead 15) a refused change keeps the applied members (`srvMemIds_snoc_cc`)
            obtain ⟨-, -, -, -, hkc0⟩ := hdv.2 γn hγ
            have hfv := hf
            rw [ccValidOn_restLeasesWith, hbkJ, ← hbkV, hkc0] at hfv
            have hv3 : uint.Z (W64 0) < uint.Z m.index := by rw [← hkc0]; exact hkbm.1 (by omega)
            have hids : srvMemIds (W64 0) ρ.raft.raft.boot kv (ρ.raft.pre ++ (A ++ ms.take (sint.nat j) ++ [m])) =
                srvMemIds (W64 0) ρ.raft.raft.boot kv (ρ.raft.pre ++ (A ++ ms.take (sint.nat j))) := by
              rw [hρr, ← List.append_assoc, srvMemIds_snoc_cc _ _ _ _ m cm (by rw [h1]; decide) Hdec hv3
                (Hcb cm Hdec : ccApplyOk _ cm).1 (fun h => by rw [hfv] at h; cases h), hfv]
              simp
            iapply epCsAt_snoc_same ρ.raft kv _ m _ hA hids $$ Hcv
        ihave Hgr : srvGoResLp s ρ.kv E $$ [HgrW HthT HgrR HgrC]
        · iunfold srvGoResLp; iunfold srvGoRes; iframe HgrW HthT HgrR HgrC HgrA
        icases Hdvc $$ Hdvq with ⟨Hdv, Hrun⟩
        (try rw [ite_eq_left rfl])
        ihave Hpost' : iprop(∃ eff : w64, applyThreadOpt γ qo ⟨m.index, m.index, eff, false⟩ ∗
            ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
            unbumpWit ρ.lw ∗ srvAuthApplyResB s E saj) $$ [Hpost]
        · icases Hpost with (⟨Hst, Happ, Hrtm, Hbe, Hlh, Hub, Hauth⟩ | ⟨Hst, Happ, Hrtm, Hbe, Hlh, Hub, Hauth⟩)
          · iexists m.index; iframe
          · iexists (stLoaded γ st').eff
            have hrec : ({ { stLoaded γ st' with p := m.index } with k := m.index } : ApplyState) =
                ⟨m.index, m.index, (stLoaded γ st').eff, false⟩ := by
              rw [← hpre.1]
            rw [hrec]
            iframe
        icases Hpost' with ⟨%eff', Hst, Happ, Hrtm, Hbe, Hlh, Hub, Hauth⟩
        ihave HKV := HKVk $$ Hua Hrt HplP Hlh Hub Hauth
        -- (D22, 2026-10-23) the rest buckets: the conf change's effect, `v3` the entry's
        ihave HRS : iprop(srvRestM E γr k0 (A ++ ms.take (sint.nat j) ++ [m])) $$ [HRS HLt HEv Hclh Htag]
        · iunfold srvRestM
          rw [srvClaimM_snoc_noop γr _ m (Or.inr (by rw [h1]; decide))]
          iframe Hclh Htag
          iapply srvRestMB_snoc _ _ _ _ (appliedTableM_cc _ _ _ (by rw [h1]; decide))
          iframe HEv
          rw [restEntry_cc _ _ cm _ (by rw [h1]; decide) Hdec,
            decide_eq_true (hkbm.1 (by omega))]
          iapply (srvRestAt_open E _ _).2
          iexists f
          rw [← ccRest_restLeasesWith]
          iframe HRS HLt HGI HRq
          ipureintro; exact Hfbt
        icases srvRestM_floor E γr (A ++ ms.take (sint.nat j) ++ [m]) m.index
            (by have := hiA; simp only [List.length_append, List.length_singleton] at this ⊢; omega)
          $$ [HRS HlbJ] with ⟨Hcq, #Hnf, HRSw⟩
        · iframe HRS HlbJ
        cc_kv_appliedOn
        ihave HRS : srvRestRM E γr k0 rp (A ++ ms.take (sint.nat j) ++ [m]) $$ [HRS]
        · rw [srvRestRM_past E γr rp _ (by have := hpast; simp only [List.length_append, List.length_singleton] at this ⊢; omega)]
          iexact HRS
        subst Hsb Hrem
        (
        ihave HtokR : applyRights tk s γ E γr m.index (ciEff γ m.index) $$ [HtokR]
        · have hci0 : ciEff γ m.index = m.index := by
            unfold ciEff; rw [ite_eq_right (by intro h; rw [h] at hgt; revert hgt; word)]
          iapply applyRights_mono tk s γ E γr aw m.index _ _ (by omega) (by rw [hci0]; exact Int.le_of_lt hgt) $$ HtokR
        cc_respondOn
        iexists j + W64 1, ⟨m.index, m.index, eff', false⟩, m.index, m.term, cs', _,
          m.index, m.term, j, xj, saj, m.index, A ++ ms.take (sint.nat j) ++ [m]
        simp only [named]
        rw [htk2]
        iframe
        iframe Hcv1
        isplitr
        · iexact Hlog'
        isplitr
        · iexact HWA2
        have hidx0 : m.index ≠ W64 0 := by
          intro h
          have h' : uint.Z m.index = 0 := by rw [h]; rfl
          omega
        isplitr
        · iapply (ciLoadSupC_of_loaded _ _ γ ⟨m.index, m.index, eff', false⟩ rt
            (stLoaded_self_of_k0 γ _ (fun h => absurd h hidx0)))
        ipureintro
        have hb1 := hconf (by rw [h1]; decide)
        refine ⟨by rw [hjs]; exact entriesStep_take_succ _ _ ms _ m x xj xj Hm_lookup Hxs hb1,
          by omega, ⟨by simp, ?_, ?_⟩, ?_, by have := hiA; simp only [List.length_append, List.length_singleton] at this ⊢; omega,
          (ghostOf_past _ _ (by have := hpast; simp only [List.length_append, List.length_singleton] at this ⊢; omega)).symm,
          by first | exact Hsb | simp⟩
        · rw [hj1]; omega
        · rw [ite_eq_right (by omega), hj1]
          have hce : ciEff γ m.index = m.index := by unfold ciEff; rw [ite_eq_right hidx0]
          rw [hce]; omega
        · intro m' _ hm'
          have : sint.nat (j + W64 1) - 1 = sint.nat j := by
            show (sint.Z (j + W64 1)).toNat - 1 = (sint.Z j).toNat
            rw [hj1]; omega
          rw [this, Hm_lookup] at hm'
          cases hm'
          exact ⟨rfl, rfl⟩)
    · -- at or below `ci`: `ApplyV2storeOnly`
      have hle : uint.Z m.index ≤ uint.Z (ciEff γ st'.k) := by
        first | omega | exact Int.not_lt.mp Hif | word
      obtain ⟨hpend', hp', hc'⟩ := Hstj
      have hjnat : (sint.nat j : Int) = sint.Z j := by
        unfold sint.nat; exact Int.toNat_of_nonneg Hj.1
      have hidxZ : uint.Z m.index = uint.Z f0 + sint.Z j := by rw [hmidx, hjnat]
      have hj1 : sint.Z (j + W64 1) = sint.Z j + 1 := by word
      have hc0 : uint.Z f0 + sint.Z j ≤ uint.Z (ciEff γ st.k) ∧
          uint.Z (ciEff γ st'.k) = uint.Z (ciEff γ st.k) := by
        by_cases hj0 : sint.Z j = 0
        · rw [ite_eq_left hj0] at hc'; omega
        · rw [ite_eq_right hj0] at hc'; omega
      have hpend'' : (stLoaded γ st').pending = false := by rw [hlp]; exact hpend'
      have hidx0 : m.index ≠ W64 0 := by
        intro h
        have h' : uint.Z m.index = 0 := by rw [h]; rfl
        omega
      have hlast' : ∀ (m' : EntryModel), 0 < sint.nat (j + W64 1) →
          ms[sint.nat (j + W64 1) - 1]? = some m' → m'.index = m.index ∧ m'.term = m.term := by
        intro m' _ hm'
        have : sint.nat (j + W64 1) - 1 = sint.nat j := by
          show (sint.Z (j + W64 1)).toNat - 1 = (sint.Z j).toNat
          rw [hj1]; omega
        rw [this, Hm_lookup] at hm'
        cases hm'
        exact ⟨rfl, rfl⟩
      have hstj' : uint.Z (stLoaded γ st').p = max (uint.Z (ciEff γ st.k)) (uint.Z f0 - 1 + sint.Z (j + W64 1)) ∧
          uint.Z (ciEff γ (stLoaded γ st').k) = (if sint.Z (j + W64 1) = 0 then uint.Z (ciEff γ st.k)
            else max (uint.Z (ciEff γ st.k)) (uint.Z f0 - 1 + sint.Z (j + W64 1))) := by
        rw [hlpp, hlc, ite_eq_right (by omega), hj1]; omega
      (try wp_auto)
      wp_apply hGTy $$ [He] as -
      · iframe He
      (try wp_auto)
      by_cases hW : (A ++ ms.take (sint.nat j)).length < rp.A₀.length
      · -- (R2d') a replay: Go's log inside the window, the entry the backend's next
        ihave %HpA := srvRLogLb_prefix γr.raft (A ++ ms.take (sint.nat j) ++ [m]) rp.A₀ $$ [HlbJ HlbA0]
        · iframe HlbJ HlbA0
        have hpA : A ++ ms.take (sint.nat j) ++ [m] <+: rp.A₀ := by
          rcases HpA with h | h
          · exact h
          · rw [h.eq_of_length (by
              have := h.length_le
              have hW' := hW
              simp only [List.length_append, List.length_singleton] at this hW' ⊢; omega)]
            exact List.prefix_refl _
        have hpA0 : A ++ ms.take (sint.nat j) <+: rp.A₀ := (List.prefix_append _ _).trans hpA
        have hΓe : Γ = rp.A₀ := by rw [HΓ]; exact ghostOf_in _ _ hpA0
        subst hΓe
        have hmA : uint.Z m.index ≤ uint.Z aw := by omega
        have hbG : rp.b ≤ (A ++ ms.take (sint.nat j)).length := by
          have := HkB.2.1; rw [hlenA]; omega
        ihave HRS : srvRestRpM E γr rp.A₀ (restReplay γr k0 rp (A ++ ms.take (sint.nat j))) $$ [HRS]
        · rw [← srvRestRM_in E γr rp _ hW]; iexact HRS
        imod restReplay_closeI γr rp ⊤ CoPset.subseteq_top HkB.2.2.2.1 $$ [$Hrli $HlbA0]
          with %Hclose
        -- the rest buckets after the replay: inside the window, or closed (`restReplay_close`)
        have hRS : srvRestRpM (GF := GF) E γr rp.A₀
            (restEntryV2 m (restReplay γr k0 rp (A ++ ms.take (sint.nat j)))) =
            srvRestRM E γr k0 rp (A ++ ms.take (sint.nat j) ++ [m]) := by
          by_cases hlt : (A ++ ms.take (sint.nat j) ++ [m]).length < rp.A₀.length
          · rw [srvRestRM_in _ _ _ _ hlt, restReplay_snoc _ _ _ _ hbG]
          · have heq : A ++ ms.take (sint.nat j) ++ [m] = rp.A₀ :=
              hpA.eq_of_length (by have := hpA.length_le; omega)
            have hR : restEntryV2 m (restReplay γr k0 rp (A ++ ms.take (sint.nat j))) =
                restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ rp.A₀) := by
              rw [← restReplay_snoc _ _ _ _ hbG, heq, Hclose]
            rw [srvRestRM_past _ _ _ _ (Nat.le_of_eq (by rw [heq])), heq, ← srvRestRpM_model, hR]
        have hΓ' : rp.A₀ = ghostOf rp (A ++ ms.take (sint.nat j) ++ [m]) := (ghostOf_in _ _ hpA).symm
        ihave HtokR : applyRights tk s γ E γr aw (ciEff γ (stLoaded γ st').k) $$ [HtokR]
        · rw [hlc]; iexact HtokR
        rcases hmtyp with h0 | ⟨h1, hcc⟩
        · -- a normal entry, replayed (`applyEntryNormal(e, false)`)
          (try simp only [h0, _root_.decide_true])
          (try wp_auto)
          icases srvApRes_cover s γr rp.A₀ $$ HAR with ⟨HAR, %Hmc⟩
          -- (2026-12-12, ledger ae1048086e) the replayed log holds the boot log: a normal entry comes after it
          ihave %HGr := srvBootPast_normal_inv γr.raft k0 (A ++ ms.take (sint.nat j)) m h0 $$ [Hrli HlbJ]
          · iframe Hrli HlbJ
          have HGA : srvBootPast γr.raft k0 rp.A₀ := by
            have := hpA.length_le
            unfold srvBootPast at HGr ⊢
            simp only [List.length_append, List.length_singleton] at HGr this ⊢
            omega
          -- (R2d'a) the chain the start's (`kvAppliedOn`'s), for an admin request's steps
          iunfold kvAppliedOn at Hka
          icases Hka with ⟨HkaL, %Hxch⟩
          ihave Hka : kvAppliedOn γr.raft γr.kv rp.A₀ xj saj (kvLeases γr.kv rp.A₀) $$ [HkaL]
          · iunfold kvAppliedOn; iframe HkaL; ipureintro; exact Hxch
          ihave #Hsup := ciTripSup_at _ _ _ ms m hmem $$ HtS
          wp_apply (hAENR s γ ci TM E ρ b e m (stLoaded γ st') xj γr k0 rp.A₀
              (restReplay γr k0 rp (A ++ ms.take (sint.nat j))) γa saj rt hM hrt0 hbt)
              $$ [Hst Hbe Hrtm Hlr Hgr Hrdk Hfs HKV Hwt HRS Hr2 Hawt]
            as ⟨Hbe, Hrtm, Hlr, Hgr, Hrdk, Hfs, ⟨%x1, %out1, HKV, %Hstep1⟩, HRS, Hst⟩
          · iframe Hsup Hsrv0 Hewo He Hst Hbe Hrtm Hlr Hgr Hrdk Hfs HKV Hwt Hr2 Hawt Hcm HRS HlbA0
            isplitr
            · ipureintro; exact hpA.subset (List.mem_append_right _ (List.mem_singleton_self m))
            ipureintro
            refine ⟨hpend'', hOk1 h0, h0, by rw [hlc]; omega, hRB,
              ?_, fun k hk => ?_, fun hd rq v hrq hv => ?_⟩
            · -- (#89 piece E) the chain the log's alarms give: the start's, or it capped
              rw [Hxch.1]; unfold kvChainAt; split
              · exact .inr rfl
              · exact .inl rfl
            · rw [restReplay_memKeys]; exact Hmc HGA k hk
            · rw [restReplay_bk]
              exact (clusterVerIn_restModel γr.kv.c0 (γr.raft.raft.boot.take k0) _).2 ⟨m,
                List.mem_append_right _ (hpA.subset (List.mem_append_right _ (List.mem_singleton_self m))),
                h0, hd, by have := HkB.2.2.2.1; omega, rq, v, hrq, hv⟩
          have hx1 : x1 = xj := entryStep_false_eq m xj x1 out1 Hstep1
          have hS : entryStep (W64 0) m false xj xj out1 := hx1 ▸ Hstep1
          ihave HKV : srvApplyKVOn s E ρ.wait γ ρ.lw xj saj (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) $$ [HKV]
          · rw [← hx1]; iexact HKV
          have hb1 : batchStep (ciEff γ st.k) (srvClaimsM γr A (ms.take (sint.nat j))) m xj xj := by
            unfold batchStep; rw [ite_eq_left h0]
            refine ⟨out1, ?_⟩
            rw [decide_eq_false (show ¬ uint.Z (ciEff γ st.k) < uint.Z m.index by omega)]
            exact entryStep_false_cl _ _ m xj xj out1 hS
          (try simp only [Bool.false_eq_true, ↓reduceIte])
          (try wp_auto)
          wp_apply hGI $$ [He] as -
          · iframe He
          wp_apply (hSet1R s E γr aw m.index xj.log) $$ [Hao] as Hao
          · (try rw [hAuthOn]); iframe #; iframe Hao; ipureintro; exact hmA
          (try wp_auto)
          wp_apply hGT $$ [He] as -
          · iframe He
          wp_apply hSet2 $$ [$HatM]
          (try wp_auto)
          wp_apply hGI $$ [He] as -
          · iframe He
          wp_apply hGT $$ [He] as -
          · iframe He
          (try wp_auto)
          ihave HRS : srvRestRM E γr k0 rp (A ++ ms.take (sint.nat j) ++ [m]) $$ [HRS]
          · rw [← hRS]; iexact HRS
          wp_for_post
          iframe
          iexists j + W64 1, stLoaded γ st', a', t', csl, sb, m.index, m.term, j, xj, saj, aw, rp.A₀
          simp only [named]
          rw [htk2]
          iframe
          iframe Hcv Hlog HWA2
          isplitr
          · iapply (ciLoadSupC_of_loaded _ _ γ (stLoaded γ st') rt (stLoaded_idem γ st'))
          ipureintro
          exact ⟨by rw [hjs]; exact entriesStep_take_succ _ _ ms _ m x xj xj Hm_lookup Hxs hb1,
            by omega, ⟨hpend'', hstj'.1, hstj'.2⟩, hlast', Haw, hΓ', by first | exact Hsb | simp⟩
        · -- a conf change, replayed (`applyConfChange(cc, ep, false)`): no raft call, the ghost
          -- rows kept
          (try simp only [h1])
          ihave ⟨%Hnn, %d, #Hd, #Hds⟩ := entryAt_fields _ _ $$ He
          (try wp_auto)
          wp_apply (hMU.1 cc_ptr _ d m.data DFrac.discard hcc) $$ [cc] as ⟨⟨%cm, Hcc, %Hdec⟩, -⟩
          · iframe cc Hds
          ihave #Hccw : iprop((□ ∀ Ψ, reqWaitR ρ E (ccIdOf m.data) Ψ -∗ False) ∗
              ⌜ccPolOk ρ.raft.raft m.data⌝) $$ []
          · have he : entryWaitOk ρ E m =
                iprop(reqWaitNone ρ (ccIdOf m.data) ∗
                  ⌜ccPolOk ρ.raft.raft m.data⌝) := by
              unfold entryWaitOk; rw [ite_eq_right (by rw [h1]; decide)]
            rw [he]
            icases Hewo with ⟨#Hn, %Hp⟩
            iframe %Hp
            iapply reqWaitNone_none $$ Hn
          icases Hccw with ⟨#Hccf, %Hcb⟩
          ihave #HccfM := reqWaitRM_none ρ E (ccIdOf m.data) $$ Hccf
          (try wp_auto)
          have hρr : ρ.raft = γr.raft := by rw [← Hrd]
          have hokc : ccApplyOkM γr.raft cm := by rw [← hρr]; exact Hcb cm Hdec
          -- (2026-12-12, member-start lead 10) the replayed node an applied member (`replay_cc_member_inv`)
          icases srvApRes_cover s γr rp.A₀ $$ HAR with ⟨HAR, %HmcR⟩
          ihave %HmemR := replay_cc_member_inv γr k0 rp.A₀ (A ++ ms.take (sint.nat j)) m cm HkB.2.2.2.1 hW Hdec
            hokc.2.1 HmcR $$ [Hrli HlbJ HlbA0]
          · iframe Hrli HlbJ HlbA0
          icases srvApRes_ccRep s γr rp.A₀ cm hokc HmemR $$ HAR with
            ⟨%bh, %ix, %lgh, %tl, %lid, %cl', %lgc, %cid, %prs, #Hbh, #Hbhi, #Htr, #Hmid, #Hcl', #Hclg,
              #Hlgcnn, #Hcid, Hmr, %Hpeer, HARk⟩
          obtain ⟨Hpeer, Hszk⟩ := Hpeer
          ihave %Hcleq := typedPointsto_agree_wand _ _ _ _ _ $$ Hcl' Hcl
          subst Hcleq
          -- (A4's DRAFT fix) the rest resource, at the replayed image's members
          iunfold srvRestRpM at HRS
          icases HRS with ⟨HRS, Hclh⟩
          icases srvRestRpMB_ro E γr rp.A₀ (restReplay γr k0 rp (A ++ ms.take (sint.nat j))) $$ HRS with
            ⟨%rsR, HRO, %HrsR, HRSk⟩
          -- (2026-12-11) the members `applyConfChange` holds: the replayed ones (same ids and peer URLs)
          ihave Hmr := ccMembRes_mono _ _ _ _ _ _ rsR.mem (fun ps dir hd => by
            rw [HrsR]; exact (membersDirOk_restReplay γr rp _ ps dir).2 hd) $$ Hmr
          wp_apply (hACCR secured s cc_ptr ep cm csl E γr.raft γB sv.cluster rsR dB alB stB lpB
              sv.lg bh ix lgh tl lid prs lgc cid k0 rp.A₀ _ m.toLE hokc HROeq Hpeer
              (Hszk rsR.mem (fun k => by rw [HrsR]; exact restReplay_memKeys γr rp _ k)) hsz20)
              $$ [Hcc Hcs Hlr Hmr HRO]
            as %removed %err ⟨%Hrem, Hlr, ⟨%cm', Hcc, %hIdEq⟩, Hcs, Hmr, HRO⟩
          · iframe Hlg Hlr Hcl Hclg Hcid Hcc Hcs Hbh Hbhi Htr Hmid Hmr HRO
            isplitr
            · iexact Hlgnn
            iexact Hlgcnn
          ihave HRS := HRSk $$ HRO
          ihave HRS : srvRestRpM E γr rp.A₀ (restReplay γr k0 rp (A ++ ms.take (sint.nat j))) $$ [HRS Hclh]
          · iunfold srvRestRpM; iframe HRS Hclh
          ihave Hmr := ccMembRes_mono _ _ _ _ _ _
            (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ rp.A₀)).mem (fun ps dir hd => by
              rw [HrsR] at hd; exact (membersDirOk_restReplay γr rp _ ps dir).1 hd) $$ Hmr
          ihave HAR := HARk $$ Hmr
          (try wp_auto)
          wp_apply hGI $$ [He] as -
          · iframe He
          wp_apply (hSet1R s E γr aw m.index xj.log) $$ [Hao] as Hao
          · (try rw [hAuthOn]); iframe #; iframe Hao; ipureintro; exact hmA
          (try wp_auto)
          wp_apply hGT $$ [He] as -
          · iframe He
          wp_apply hSet2 $$ [$HatM]
          (try wp_auto)
          ihave HRS : srvRestRM E γr k0 rp (A ++ ms.take (sint.nat j) ++ [m]) $$ [HRS]
          · rw [← hRS, restEntryV2_conf m _ (by rw [h1]; decide)]; iexact HRS
          subst Hsb Hrem
          (
          cc_respondOn
          iexists j + W64 1, stLoaded γ st', a', t', csl, _, m.index, m.term, j, xj, saj, aw, rp.A₀
          simp only [named]
          rw [htk2]
          iframe
          iframe Hcv Hlog HWA2
          isplitr
          · iapply (ciLoadSupC_of_loaded _ _ γ (stLoaded γ st') rt (stLoaded_idem γ st'))
          ipureintro
          have hb1 := hconf (by rw [h1]; decide)
          exact ⟨by rw [hjs]; exact entriesStep_take_succ _ _ ms _ m x xj xj Hm_lookup Hxs hb1,
            by omega, ⟨hpend'', hstj'.1, hstj'.2⟩, hlast', Haw, hΓ', by first | exact Hsb | simp⟩)
      have hpast : rp.A₀.length ≤ (A ++ ms.take (sint.nat j)).length := Nat.le_of_not_lt hW
      -- (R2d') past the window (`hW` false): the ghost log is Go's
      have hΓe : Γ = A ++ ms.take (sint.nat j) := by rw [HΓ]; exact ghostOf_past _ _ hpast
      subst hΓe
      ihave HRS : srvRestM E γr k0 (A ++ ms.take (sint.nat j)) $$ [HRS]
      · rw [← srvRestRM_past E γr rp _ hpast]; iexact HRS
      have hawA : uint.Z aw = uint.Z γr.raft.ai0 + (A ++ ms.take (sint.nat j)).length := Haw
      have hkbm : (uint.Z (ciEff γ st.k) < uint.Z m.index ↔ uint.Z γr.kv.c0 < uint.Z m.index) :=
        HkB.2.2.2.2.2 m hmem (by omega)
      -- (R2d'a, Q23 (a)) dead: past the window the entry is above `ai0 ≥ c0` (`kvBatchR`), so
      -- above the consistent index
      exfalso
      have hlt := hkbm.2 (by have := HkB.2.2.2.1; omega)
      omega
  · -- the loop is done
    have Hif' : ¬ sint.Z j < sint.Z es.len := by first | exact Hif | simpa using Hif
    (try rw [if_pos (by simp [Hif'])])
    (try wp_auto)
    have hjn : sint.nat j = ms.length := by rw [Hlen]; (try simp at Hif); word
    have hjZ : sint.Z j = (ms.length : Int) := by
      rw [← hjn]; unfold sint.nat; rw [Int.toNat_of_nonneg Hj.1]
    have hnpos : 0 < ms.length := List.length_pos_iff.mpr hne
    obtain ⟨mlast, hml⟩ : ∃ m, ms[ms.length - 1]? = some m :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hgl : ms.getLast? = some mlast := by
      rw [List.getLast?_eq_getElem?]; exact hml
    obtain ⟨hmi, hmt⟩ := Hlast mlast (by omega) (by rw [hjn]; exact hml)
    have hidx := (Hms (ms.length - 1) mlast hml).1
    ihave #Hlogf := Hlog
    have htkF : ms.take (sint.nat j) = ms := by rw [hjn, List.take_of_length_le (Nat.le_refl _)]
    have hΓF : Γ = ghostOf rp (A ++ ms) := by rw [HΓ, htkF]
    subst hΓF
    ihave HRS : srvRestRM E γr k0 rp (A ++ ms) $$ [HRS]
    · rw [show A ++ ms = A ++ ms.take (sint.nat j) by rw [htkF]]; iexact HRS
    iapply Hphi
    iframe Hfs Hrtm
    isplitl [Hdv]
    · iexact Hdv
    isplitl [Hrun]
    · iexact Hrun
    isplitl [HAR]
    · iexact HAR
    iexists st', a', t', csl, aw
    rw [hjn, List.take_of_length_le (Nat.le_refl _)] at Hxs
    iframe Hst HtokR Hbe Happ Hcs Hcv Hlr Hgr Hrdk Hao
    isplitr
    · rw [← hjn]; iexact HWA
    isplitl [HKV Hka HRS]
    · iexists xj, saj; iframe HKV Hlogf Hka HRS
      ipureintro; exact Hxs
    isplitr
    · iexact Hld
    ipureintro
    have hne0 : sint.Z j ≠ 0 := by omega
    rw [ite_eq_right hne0] at Hstj
    obtain ⟨hpend', hp', hc'⟩ := Hstj
    refine ⟨Haw, by rw [hgl]; simp [hmi], by rw [hgl]; simp [hmt], ⟨hpend', ?_⟩, ?_, Hsb⟩
    · rw [hp', hc', ← hmi, hidx, hjZ]; omega
    · rw [hc', ← hmi, hidx, hjZ]; omega

/-- **`apply.spec`**, the loop in the environment's auth mode, at a restart point (R2d'a swap batch 3,
2026-11-06: `wp_proofOnAt` with auth on, the restart form; no-mode N3 m5a, 2026-12-06: an off mode excluded
by the server's view, `isServerM_off`, until then `wp_proofOff`). -/
theorem EtcdServer.apply.wp_proofAtTicket (tk : Option (ApplyLeaseTicket GF))
    (links : ReadNames → Nat → GName → TLink GF)
    (bucketPred : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF)
    {qo : Option Qp} {loan : Bool} (ops : EntryLinkOps links bucketPred qo loan)
    {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF}
    {Tripc : Cluster → w64 → w64 → w64 → IProp GF}
    {HkSp : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF}
    {TMsc : Cluster → TMFam GF} {TMsch : Cluster → ApplyNames → TMFam GF}
    {Chan : ApplyNames → GName → apply.KChan GF}
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkSp γ ci cl TM lw f)]
    (hDebug : zap.Logger.Debug.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hStr : zap.Stringer.spec (GF := GF) (hG := hG))
    (hCI : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hSAI : consistentIndex.SetConsistentApplyingIndex.spec (GF := GF) (hG := hG))
    (hSCI : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (hGI : raftpb.Entry.GetIndex.spec (GF := GF) (hG := hG))
    (hGT : raftpb.Entry.GetTerm.spec (GF := GF) (hG := hG))
    (hGTy : raftpb.Entry.GetType.spec (GF := GF) (hG := hG))
    (hAEN : EtcdServer.applyEntryNormal.specOnF (GF := GF) (hG := hG) (tk := tk) links bucketPred (fun _ => True) (fun _ _ => True) qo CIPc Tripc HkSp (TMsc := TMsc) (TMsch := TMsch) (Chan := Chan))
    (hSet1 : EtcdServer.setAppliedIndex.spec (GF := GF) (hG := hG))
    (hSet2 : EtcdServer.setTerm.spec (GF := GF) (hG := hG))
    (hMU : pbutil.MustUnmarshalMessage.spec (GF := GF) (hG := hG))
    (hACC : EtcdServer.applyConfChange.spec (GF := GF) (hG := hG))
    (hId : raftpb.ConfChange.GetId.spec (GF := GF) (hG := hG))
    (hMem : membership.RaftCluster.Members.spec (GF := GF) (hG := hG))
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hPers : mvcc.api.persistent.law (GF := GF) (hG := hG))
    (hReach : mvcc.api.mvccState_reachable.law (GF := GF) (hG := hG))
    (hCIK : ciKitOk (qo.getD (1 : Qp).half) CIPc Tripc HkSp := by exact ciKitOk_default _)
    -- (2026-12-14, #92 7709613090) the live lock's last-write accessor for a lending membership close (`ops.close`)
    (haccess : ∀ γ ci cl TM lw f, HkSp γ ci cl TM lw f ⊢
      ⌜loan = true → ∀ mm, TM mm ⊢ batchWrites lw γ.ph.q γ.ph.m0.1 ∗ (batchWrites lw γ.ph.q γ.ph.m0.1 -∗ TM mm)⌝
      := by intros; iintro -; ipureintro; intro h; cases h) :
    EtcdServer.apply.specTicket (GF := GF) (hG := hG) tk links bucketPred qo CIPc Tripc HkSp (TMsc := TMsc) (TMsch := TMsch) (Chan := Chan) := by
  have hOn := EtcdServer.apply.wp_proofOnAtTicket tk links bucketPred ops hDebug hInt hU64 hStr hCI hSAI hSCI hGI hGT hGTy hAEN hSet1 hSet2 hMU hACC hId hMem hPers hReach hCIK haccess
  intro s γ ci TM E ρ b es ents ms f0 ep cs rac st a at0 x γr k0 kv rp A γp dv w g sa rt hany
  cases hm : E.authMode with
  | any => exact absurd hm hany
  | offN γo =>
    -- (no-mode N3 m5a) every server runs its store (`isServerM`'s `E.authMode.isOn`)
    have hio : E.authMode.isOn = false := by rw [hm]; rfl
    intro _ _ _ _ _ _ _ _ _ _
    iintro %Φ ⟨-, -, #Hsrv, -⟩ -
    iapply (isServerM_off s γ ci TM E ρ γr _ hio (links γr k0 ρ.lw) (bucketPred γr k0 γ.ph.ls)
      (CIP := CIPc γr.raft.raft.cl) (HkS := HkSp) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl)) $$ Hsrv
  | on γa => exact hOn s γ ci TM E ρ b es ents ms f0 ep cs rac st a at0 x γr k0 kv rp A γp dv w g sa rt ⟨γa, hm⟩

theorem EtcdServer.apply.wp_proofOnAt
    (links : ReadNames → Nat → GName → TLink GF)
    (bucketPred : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF)
    {qo : Option Qp} {loan : Bool} (ops : EntryLinkOps links bucketPred qo loan)
    {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF}
    {Tripc : Cluster → w64 → w64 → w64 → IProp GF}
    {HkSp : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF}
    {TMsc : Cluster → TMFam GF} {TMsch : Cluster → ApplyNames → TMFam GF}
    {Chan : ApplyNames → GName → apply.KChan GF}
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkSp γ ci cl TM lw f)]
    (hDebug : zap.Logger.Debug.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hStr : zap.Stringer.spec (GF := GF) (hG := hG))
    (hCI : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hSAI : consistentIndex.SetConsistentApplyingIndex.spec (GF := GF) (hG := hG))
    (hSCI : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (hGI : raftpb.Entry.GetIndex.spec (GF := GF) (hG := hG))
    (hGT : raftpb.Entry.GetTerm.spec (GF := GF) (hG := hG))
    (hGTy : raftpb.Entry.GetType.spec (GF := GF) (hG := hG))
    (hAEN : EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG) links bucketPred qo CIPc Tripc HkSp (TMsc := TMsc) (TMsch := TMsch) (Chan := Chan))
    (hSet1 : EtcdServer.setAppliedIndex.spec (GF := GF) (hG := hG))
    (hSet2 : EtcdServer.setTerm.spec (GF := GF) (hG := hG))
    (hMU : pbutil.MustUnmarshalMessage.spec (GF := GF) (hG := hG))
    (hACC : EtcdServer.applyConfChange.spec (GF := GF) (hG := hG))
    (hId : raftpb.ConfChange.GetId.spec (GF := GF) (hG := hG))
    (hMem : membership.RaftCluster.Members.spec (GF := GF) (hG := hG))
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hPers : mvcc.api.persistent.law (GF := GF) (hG := hG))
    (hReach : mvcc.api.mvccState_reachable.law (GF := GF) (hG := hG))
    (hCIK : ciKitOk (qo.getD (1 : Qp).half) CIPc Tripc HkSp := by exact ciKitOk_default _)
    -- (2026-12-14, #92 7709613090) the live lock's last-write accessor for a lending membership close (`ops.close`)
    (haccess : ∀ γ ci cl TM lw f, HkSp γ ci cl TM lw f ⊢
      ⌜loan = true → ∀ mm, TM mm ⊢ batchWrites lw γ.ph.q γ.ph.m0.1 ∗ (batchWrites lw γ.ph.q γ.ph.m0.1 -∗ TM mm)⌝
      := by intros; iintro -; ipureintro; intro h; cases h) :
    EtcdServer.apply.specAt (GF := GF) (hG := hG) (fun m => ∃ γa, m = .on γa) links bucketPred qo CIPc Tripc HkSp (TMsc := TMsc) (TMsch := TMsch) (Chan := Chan) := by
  apply EtcdServer.apply.wp_proofOnAtTicket none links bucketPred ops hDebug hInt hU64 hStr hCI hSAI hSCI hGI hGT hGTy _ hSet1 hSet2 hMU hACC hId hMem hPers hReach hCIK haccess
  intro s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt _ _
  exact hAEN s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt

theorem EtcdServer.apply.wp_proofAt
    (links : ReadNames → Nat → GName → TLink GF)
    (bucketPred : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF)
    {qo : Option Qp} {loan : Bool} (ops : EntryLinkOps links bucketPred qo loan)
    {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF}
    {Tripc : Cluster → w64 → w64 → w64 → IProp GF}
    {HkSp : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF}
    {TMsc : Cluster → TMFam GF} {TMsch : Cluster → ApplyNames → TMFam GF}
    {Chan : ApplyNames → GName → apply.KChan GF}
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkSp γ ci cl TM lw f)]
    (hDebug : zap.Logger.Debug.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hStr : zap.Stringer.spec (GF := GF) (hG := hG))
    (hCI : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hSAI : consistentIndex.SetConsistentApplyingIndex.spec (GF := GF) (hG := hG))
    (hSCI : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (hGI : raftpb.Entry.GetIndex.spec (GF := GF) (hG := hG))
    (hGT : raftpb.Entry.GetTerm.spec (GF := GF) (hG := hG))
    (hGTy : raftpb.Entry.GetType.spec (GF := GF) (hG := hG))
    (hAEN : EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG) links bucketPred qo CIPc Tripc HkSp (TMsc := TMsc) (TMsch := TMsch) (Chan := Chan))
    (hSet1 : EtcdServer.setAppliedIndex.spec (GF := GF) (hG := hG))
    (hSet2 : EtcdServer.setTerm.spec (GF := GF) (hG := hG))
    (hMU : pbutil.MustUnmarshalMessage.spec (GF := GF) (hG := hG))
    (hACC : EtcdServer.applyConfChange.spec (GF := GF) (hG := hG))
    (hId : raftpb.ConfChange.GetId.spec (GF := GF) (hG := hG))
    (hMem : membership.RaftCluster.Members.spec (GF := GF) (hG := hG))
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hPers : mvcc.api.persistent.law (GF := GF) (hG := hG))
    (hReach : mvcc.api.mvccState_reachable.law (GF := GF) (hG := hG))
    (hCIK : ciKitOk (qo.getD (1 : Qp).half) CIPc Tripc HkSp := by exact ciKitOk_default _)
    -- (2026-12-14, #92 7709613090) the live lock's last-write accessor for a lending membership close (`ops.close`)
    (haccess : ∀ γ ci cl TM lw f, HkSp γ ci cl TM lw f ⊢
      ⌜loan = true → ∀ mm, TM mm ⊢ batchWrites lw γ.ph.q γ.ph.m0.1 ∗ (batchWrites lw γ.ph.q γ.ph.m0.1 -∗ TM mm)⌝
      := by intros; iintro -; ipureintro; intro h; cases h) :
    EtcdServer.apply.spec (GF := GF) (hG := hG) links bucketPred qo CIPc Tripc HkSp (TMsc := TMsc) (TMsch := TMsch) (Chan := Chan) := by
  apply EtcdServer.apply.wp_proofAtTicket none links bucketPred ops hDebug hInt hU64 hStr hCI hSAI hSCI hGI hGT hGTy _ hSet1 hSet2 hMU hACC hId hMem hPers hReach hCIK haccess
  intro s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt _ _
  exact hAEN s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt

/-- I-L. Original apply contract for the ordinary server. -/
theorem EtcdServer.apply.wp_proof
    (hDebug : zap.Logger.Debug.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hStr : zap.Stringer.spec (GF := GF) (hG := hG))
    (hCI : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hSAI : consistentIndex.SetConsistentApplyingIndex.spec (GF := GF) (hG := hG))
    (hSCI : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (hGI : raftpb.Entry.GetIndex.spec (GF := GF) (hG := hG))
    (hGT : raftpb.Entry.GetTerm.spec (GF := GF) (hG := hG))
    (hGTy : raftpb.Entry.GetType.spec (GF := GF) (hG := hG))
    (hAEN : EtcdServer.applyEntryNormal.spec (GF := GF) (hG := hG))
    (hSet1 : EtcdServer.setAppliedIndex.spec (GF := GF) (hG := hG))
    (hSet2 : EtcdServer.setTerm.spec (GF := GF) (hG := hG))
    (hMU : pbutil.MustUnmarshalMessage.spec (GF := GF) (hG := hG))
    (hACC : EtcdServer.applyConfChange.spec (GF := GF) (hG := hG))
    (hId : raftpb.ConfChange.GetId.spec (GF := GF) (hG := hG))
    (hMem : membership.RaftCluster.Members.spec (GF := GF) (hG := hG))
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hPers : mvcc.api.persistent.law (GF := GF) (hG := hG))
    (hReach : mvcc.api.mvccState_reachable.law (GF := GF) (hG := hG)) :
    EtcdServer.apply.spec (GF := GF) (hG := hG) :=
  EtcdServer.apply.wp_proofAt _ _ EntryLinkOps.srv hDebug hInt hU64 hStr hCI hSAI hSCI hGI hGT hGTy
    (EtcdServer.applyEntryNormal.spec_on hAEN) hSet1 hSet2 hMU hACC hId hMem hPers hReach

end proof

end EtcdGrove
end Perennial
