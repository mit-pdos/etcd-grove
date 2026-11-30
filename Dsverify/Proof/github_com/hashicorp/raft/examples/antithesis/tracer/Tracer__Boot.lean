/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.Tracer.Boot`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__Boot
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Name
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evBoot
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Sink__Emit
public import Perennial.Golang.Theory.IfJoin
public import Dsverify.Proof.github_com.hashicorp.raft.ReplBase

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft (aeReq aeResp rvReq rvResp pvReq pvResp tnReq respAnn ChanAnn isHb errNotIn unexpCmd)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions] [hRB : ReceiptBoundLe GF (2 ^ 62)]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]

set_option goose.wp.extras true

theorem Tracer.Boot.wp_proof (wp_Name : Name.spec (GF := GF)) (wp_evBoot : evBoot.spec (GF := GF))
    (wp_Emit : Sink.Emit.spec (GF := GF)) :
    Tracer.Boot.spec (GF := GF) := by
  intro t tc γa xs xl ownS Ws ownL Wl A B b0 tid P Pb Q fi
  wp_start as ⟨#Ht, #Hlaw, #Hst, #Hlog, HFirst, %HP, HPb, HS, HL, Htok, Hbt⟩
  ihave #Ht' := Ht
  iunfold isTracer at Ht'
  icases Ht' with ⟨%sk, %ch', %rm, %fm, #Hsk, #Hsink, -, -, -, -, -, -⟩
  iunfold github_com.hashicorp.raft.isStableStore at Hst
  icases Hst with ⟨#HGetU, -, #HGet, -⟩
  iunfold github_com.hashicorp.raft.isLogStore at Hlog
  icases Hlog with ⟨#HLast, -, #HGetLog, -⟩
  wp_auto
  -- CurrentTerm
  wp_apply wp_string_to_bytes as %k1 ⟨Hk1, -⟩
  imod ownSlice_persist $$ Hk1 with #Hk1
  wp_bind (App (Val #(methods _ _ _)) _)
  iapply HGetU $$ %k1 %_ %tid Hk1 Htok
  iapply ncfupd_of_fupd
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  inext
  iexists B
  iframe HS
  iintro HS
  imod Hclose
  imodintro
  iintro Htok
  wp_auto
  -- LastVoteTerm
  wp_apply wp_string_to_bytes as %k2 ⟨Hk2, -⟩
  imod ownSlice_persist $$ Hk2 with #Hk2
  wp_bind (App (Val #(methods _ _ _)) _)
  iapply HGetU $$ %k2 %_ %tid Hk2 Htok
  iapply ncfupd_of_fupd
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  inext
  iexists B
  iframe HS
  iintro HS
  imod Hclose
  imodintro
  iintro Htok
  wp_auto
  -- LastVoteCand
  wp_apply wp_string_to_bytes as %k3 ⟨Hk3, -⟩
  imod ownSlice_persist $$ Hk3 with #Hk3
  wp_bind (App (Val #(methods _ _ _)) _)
  iapply (wp_wand (Φ := fun v => iprop(∃ (s : GoSlice) (err : GoInterface), ⌜v = PairV #s #err⌝ ∗
      s ↦*□ ((B.bytes.lookup (go!"LastVoteCand" : List w8)).getD []) ∗ rtok tid ∗ ownS B))) $$ [Htok HS]
  · iapply HGet $$ %k3 %_ %tid Hk3 Htok
    iapply ncfupd_of_fupd
    iapply fupd_mask_intro (by simp)
    iintro Hclose
    inext
    iexists B
    iframe HS
    iintro HS
    imod Hclose
    imodintro
    iintro Htok
    isplit
    · iintro %vb %Hvb %s #Hs
      iexists s, _
      isplitr
      · ipureintro; rfl
      simp only [Hvb, Option.getD_some]
      iframe Hs Htok HS
    · iintro %Hnf %err -
      iexists _, err
      isplitr
      · ipureintro; rfl
      have : (B.bytes.lookup (go!"LastVoteCand" : List w8)).getD [] = [] := by
        cases h : B.bytes.lookup (go!"LastVoteCand" : List w8) with
        | none => rfl
        | some vb => simp [Hnf vb h]
      rw [this]
      iframe Htok HS
      iapply ownSlice_nil
  iintro %v ⟨%s, %err, %Hv, #Hs, Htok, HS⟩
  subst Hv
  wp_auto
  -- FirstIndex
  wp_bind (App (Val #(methods _ _ _)) _)
  iunfold bootFirstIs at HFirst
  iapply HFirst $$ %tid Htok HL
  iintro HL Htok
  wp_auto
  -- LastIndex
  wp_bind (App (Val #(methods _ _ _)) _)
  iapply HLast $$ %tid Htok
  iapply ncfupd_of_fupd
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  inext
  iexists A
  iframe HL
  iintro HL
  imod Hclose
  imodintro
  iintro Htok
  wp_auto
  -- the last term
  wp_if_join (fun x => iprop(⌜x = executeVal⌝ ∗ lastTerm_ptr ↦ bootLastTerm A ∗ rtok tid ∗ ownL A ∗ last_ptr ↦ A.hi)) with [lastTerm Htok HL last logs]
  · try wp_auto
    wp_bind (App (App (Val #(methods _ _ _)) _) _)
    iapply HGetLog $$ %_ %«$r0_ptr» %_ %tid «$r0» Htok
    iapply ncfupd_of_fupd
    iapply fupd_mask_intro (by simp)
    iintro Hclose
    inext
    iexists A
    iframe HL
    iintro HL
    imod Hclose
    imodintro
    iintro %err Hpost Htok
    have hhi : uint.nat A.hi ≠ 0 := by revert Hif; word
    unfold github_com.hashicorp.raft.getLogPost
    cases h : A.m.lookup (uint.nat A.hi) with
    | some e =>
      icases Hpost with ⟨%He, %lv, Hlv, #His⟩
      subst He
      iunfold github_com.hashicorp.raft.logIs at His
      icases His with ⟨%Hf, -, -⟩
      obtain ⟨-, ht, -⟩ := Hf
      iStructNamed Hlv
      wp_auto
      isplitr
      · ipureintro; rfl
      have hb : bootLastTerm A = lv.Term' := by
        simp only [bootLastTerm, hhi, ↓reduceIte, h]; rw [← ht]; word
      rw [hb]
      iframe
    | none =>
      icases Hpost with ⟨%Hne, ⟨%c, #Hc⟩, -⟩
      icases github_com.hashicorp.raft.isRaftErr_ptr c err $$ Hc with ⟨%x, %Hx⟩
      subst Hx
      wp_auto
      isplitr
      · ipureintro; rfl
      have hb : bootLastTerm A = W64 0 := by
        simp only [bootLastTerm, hhi, ↓reduceIte, h]
      rw [hb]
      iframe
  · try wp_auto
    isplitr
    · ipureintro; first | rfl | trivial
    have hb : bootLastTerm A = W64 0 := by
      have : uint.nat A.hi = 0 := by revert Hif; word
      simp only [bootLastTerm, this, ↓reduceIte]
    rw [hb]
    iframe
  iintro %x ⟨%Hx, lastTerm, Htok, HL, last⟩
  subst Hx
  try wp_auto
  wp_apply wp_bytes_to_string $$ Hs as -
  wp_apply wp_Name _
  try wp_auto
  wp_apply wp_evBoot as %p Hp
  iunfold bootLaw at Hlaw
  wp_apply wp_Emit sk tc.sc p _ Q $$ [Hp HPb] as ⟨-, HQ⟩
  · iframe Hsink Hp
    iintro %r
    iapply Hlaw $$ %A %B %fi %r %HP HPb
  try wp_auto
  iapply HΦ
  iframe

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
