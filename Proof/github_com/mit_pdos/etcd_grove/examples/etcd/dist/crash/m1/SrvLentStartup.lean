/- I-F, I-B. The startup writer before the server publishes its backend. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentGeneration

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

open go_etcd_io.etcd.server.v3.storage.schema

/-- I-B. Neither opening nor the idempotent creation of Meta installs
any keys. This includes the members bucket read by v3ConfStateIs. -/
theorem preCreateB_window {D : Data} (h : preCreateB D) :
    bootWin D ∧ D.lookup go!"members" = none := by
  refine ⟨⟨h.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rcases h.2 with rfl | rfl <;> simp [dget]
  · rcases h.2 with rfl | rfl <;> simp [dget]
  · rcases h.2 with rfl | rfl <;> simp [dget]
  · intro n _
    rcases h.2 with rfl | rfl
    · exact Or.inl (by simp)
    · by_cases hn : metaName = n
      · subst n; exact Or.inr (Or.inl (by simp))
      · exact Or.inl (by rw [GMap.lookup_insert_ne _ _ hn]; simp)
  · rcases h.2 with rfl | rfl
    · left; simp
    · left; rw [GMap.lookup_insert_ne _ _ (by decide : metaName ≠ mvcc.keyName)]; simp
  · rcases h.2 with rfl | rfl <;> exact ⟨by simp [dget, encMeta], by simp [dget, encMeta]⟩
  · intro v hv; rcases h.2 with rfl | rfl <;> simp [dget] at hv
  · rcases h.2 with rfl | rfl
    · simp
    · rw [GMap.lookup_insert_ne _ _ (by decide : metaName ≠ go!"members")]; simp

/-- I-B. Transport the committed configuration witness at zero. The
old certificate and the absence of initialized buckets prove that the
boot window is open at the payload's own stage. -/
theorem dbCertP_preCreate (γ : SrvRaft) (o : Prop) (r : Option Nat) (D S : Data)
    (hD : preCreateB D) (hS : preCreateB S) :
    dbCertP (GF := GF) γ o r D ⊢ dbCertP γ o none S := by
  have hw := preCreateB_window hS
  have hi : metaIdx S = metaIdx D := hw.1.1.trans (preCreateB_window hD).1.1.symm
  have ht : ∀ cs, v3ConfStateIs S cs → v3ConfStateIs D cs := by
    unfold v3ConfStateIs
    rw [hw.2, (preCreateB_window hD).2]
    exact fun _ h => h
  iunfold dbCertP
  iintro ⟨(#Hi | %ho), ⟨%m, #Hc, Hr⟩, -⟩
  · have h := srvImageM_meta_not_pre (GF := GF) γ (metaIdx D) D
    unfold srvImageM at h
    ihave %he := h $$ Hi
    exact False.elim (he.2 hD.2)
  isplitr
  · iright; ipureintro; exact ⟨ho.1, hw.1⟩
  isplitl [Hr]
  · iexists m
    rw [hi]
    iframe Hc
    iunfold confRowW
    iunfold confRowW at Hr
    icases Hr with (%h | ⟨%m', #Hm, %h⟩ | %h)
    · ileft; ipureintro; exact fun cs H => h cs (ht cs H)
    · iright; ileft; iexists m'; iframe Hm
      ipureintro; exact fun cs H => h cs (ht cs H)
    · iright; iright; ipureintro; exact ⟨h.1, fun cs H => h.2 cs (ht cs H)⟩
  iunfold dsRt
  ileft; ipureintro; exact hw.1.1

open Classical in
/-- I-F. Commit either pre-Create shape using only the actual backend
pair. No share of the store's stage, MVCC registration or future-stage
certificate is needed, including on a changed pair. -/
theorem kbStageB_step_preCreate (c : DataNU) (γc γb : GName) (r : Option Nat) (Dl Dn S : Data)
    (hD : preCreateB Dn) (hS : preCreateB S) :
    kbStageB (GF := GF) c γc γb r Dl Dn ⊢ |==>
      kbStageB c γc γb r (if S = Dn then Dl else Dn) S := by
  iintro HK
  by_cases he : S = Dn
  · subst S; rw [ite_eq_left rfl]; imodintro; iexact HK
  rw [ite_eq_right he]
  iunfold kbStageB at HK
  icases HK with ⟨%n, Ha, HK, %hp, Hf⟩
  have hle : uint.nat (metaIdx Dn) ≤ uint.nat (metaIdx S) := by
    rw [(preCreateB_window hD).1.1, (preCreateB_window hS).1.1]
    exact Nat.le_refl _
  iunfold dsKBP at HK
  icases HK with ⟨%C, #HC, %hM, #Hl, #Hn, Hnn⟩
  ihave HK : dsKBP c.γ (n < 3) r Dl Dn $$ [Hnn]
  · iunfold dsKBP; iexists C; iframe HC Hl Hn Hnn; ipureintro; exact hM
  ihave #HS := dbCertP_preCreate c.γ (n < 3) r Dn S hD hS $$ Hn
  ihave Hic := dbCertP_commitStep c.γ _ Dn S hle $$ HS
  iapply kbStageB_step_at c γc γb r Dl Dn S n hp (fun _ => hS) $$ Ha HK Hf Hic

open Classical in
/-- I-F, I-B, I-L. Exercise the first batch at the opener's actual
generation. Create Meta, commit, then Finalize. Return the same cap
and the lock's private lower bound for the next hook. -/
theorem startup_create_finalize (c : DataNU) (γf γb γpf : GName) (r : Option Nat)
    (γB : BNames) (q : GName) (st : BSess) (hD : preCreateB st.S) :
    let S := (st.create mvcc.metaBI).S
    monoNatAuthOwn (GF := GF) γb 1 0 ∗ dsKBF c γf r st.S st.S ∗ token γpf ∗
        srvFloorLast q st.S ==∗
      ∃ γc δ : GName, monoNatAuthOwn γb (1 : Qp).half 2 ∗
        kbStageB c γc γb r st.S S ∗ floorRowB γf γc ∗ bootOpened γb ∗
        preFinB γpf γb 2 ∗ srvFloorLast q S ∗ gatePin δ γB γb ∗
        □ (∀ D : Data, batchGate δ γB D) := by
  intro S
  iintro ⟨Ha, HK, Ht, #Hl⟩
  icases monoNatAuthOwn_halves γb 0 $$ Ha with ⟨Ha, Ha2⟩
  imod kbStageB_open c γf γb r st.S hD 0 (by omega) $$ [$Ha2 $HK] with ⟨%γc, HK, Hf⟩
  imod batchGate_open c γc γb r st.S st.S γB $$ HK with ⟨HK, %δ, #Hp, #Hg⟩
  ihave #Hg' := batchGate_createMeta δ γB st $$ Hg
  ihave #Hw := batchGate_at δ γB γb S $$ [$Hp $Hg']
  iunfold writeGate at Hw
  icases Hw with (%hS | #H2)
  · imod kbStageB_step_preCreate c γc γb r st.S st.S S hD hS $$ HK with HK
    have he : (if S = st.S then st.S else st.S) = st.S := by simp
    rw [he]
    imod kbStageB_finalize c γc γb γpf r st.S S 0 (by omega) $$ Ha HK Ht with ⟨Ha, HK, Hfin⟩
    ihave #Hl2 := monoNatLbOwn_get γb (1 : Qp).half 2 $$ Ha
    ihave #Hb : bootOpened γb $$ []
    · iunfold bootOpened; iapply monoNatLbOwn_le 1 (by omega) $$ Hl2
    icases batchGate_finalize δ γB γpf γb 2 (by omega) $$ [$Hp $Hfin] with ⟨Hfin, #Hgall⟩
    imodintro
    iexists γc, δ
    iframe Ha HK Hf Hb Hfin Hp Hgall
    iunfold srvFloorLast at Hl
    iunfold srvFloorLast
    rw [(preCreateB_window hD).1.1]
    rw [(preCreateB_window hS).1.1]
    iexact Hl
  · icases monoNatLbOwn_valid γb _ 0 1 $$ Ha H2 with %h
    exact False.elim (by omega)

end Perennial.EtcdGrove.etcd_dist.Skel
