/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty): `tracer.tracedLogs.StoreLogs`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedLogs__StoreLogs
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__beforeWrite
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.entriesOf
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evLogStore
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Sink__Begin
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Sink__End

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft (StableOp LogOp StableAbs LogAbs isStableStore isLogStore storeN logPtr getLogPost isNotFoundErr Log)
open github_com.hashicorp.raft.proto (RLog)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

set_option goose.wp.extras true

theorem tracedLogs.StoreLogs.wp_proof (wp_beforeWrite : Tracer.beforeWrite.spec (GF := GF))
    (wp_entriesOf : entriesOf.spec (GF := GF)) (wp_evLogStore : evLogStore.spec (GF := GF))
    (wp_Begin : Sink.Begin.spec (GF := GF)) (wp_End : Sink.End.spec (GF := GF)) :
    tracedLogs.StoreLogs.spec (GF := GF) := by
  intro s tc x own Wl Ar Cl sl dq ptrs first es
  wp_start as ⟨#Hts, %Hfe, Hsl, #Hps, HW, HAr0⟩
  iunfold isTLogs at Hts
  icases Hts with ⟨%t, %γa, #Hin, #Ht, #Htr, #Hlog, #Hsync, #Hlaw⟩
  ihave #Htr' := Htr
  iunfold isTracer at Htr'
  icases Htr' with ⟨%sk, %ch, %rm, %fm, #Hsk, #Hsink, -, -, -, -, -, -⟩
  iunfold isLogStore at Hlog
  icases Hlog with ⟨-, -, -, #HSL, -⟩
  obtain ⟨h1, hlen, hfl⟩ := Hfe
  ihave %Hsl := ownSlice_len _ _ _ $$ Hsl
  wp_auto
  wp_if_destruct
  · -- empty: raft makes no image step; the caller's armed token
    have hes : es = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [← hlen, Hsl.1]; word
    subst hes
    ihave HAr := HAr0 $$ %rfl
    wp_bind (App (Val #(methods _ _ _)) _)
    iapply (wp_wand (Φ := fun v => iprop(⌜v = #interface.nil⌝ ∗ Φ #interface.nil))) $$ [Hsl HW HAr HΦ]
    · iapply HSL $$ %sl %dq %ptrs %first %([] : RLog) %_ %(And.intro h1 (And.intro hlen hfl)) Hsl Hps HW
      iintro HW
      iapply ncau_mono own (fun A => own (A.store first []))
        (fun _ => iprop(Cl (.store first []) ∗ (sl ↦*{dq} ptrs -∗ Φ #interface.nil))) _ $$ []
      · iintro %_ ⟨-, HK⟩ Hsl
        isplitr
        · ipureintro; rfl
        iapply HK $$ Hsl
      iapply ncau_arm own (fun A => A.store first []) (Ar (.store first [])) (Cl (.store first []))
        iprop(sl ↦*{dq} ptrs -∗ Φ #interface.nil) $$ HAr
      iapply HΦ $$ HW
    iintro %v ⟨%Hv, HΦ⟩
    subst Hv
    wp_auto
    iexact HΦ
  · -- an append: reported and armed first
    iclear HAr0
    have hne : es ≠ [] := by
      intro h; subst h
      simp only [List.length_nil, List.length_eq_zero_iff] at hlen
      subst hlen
      simp at Hsl Hif
      word
    obtain ⟨p0, Hp0⟩ : ∃ p0, ptrs[0]? = some p0 := by
      cases ptrs with
      | nil => exact absurd (List.length_eq_zero_iff.mp hlen.symm) hne
      | cons p _ => exact ⟨p, rfl⟩
    wp_apply wp_beforeWrite t tc γa false $$ [$Htr $Hsync]
    try wp_auto
    ihave #He0 := BigSepL.bigSepL_lookup (Φ := fun k p => iprop(∃ e, ⌜es[k]? = some e⌝ ∗
        logPtr (GF := GF) p (first + k) e)) Hp0 $$ Hps
    icases He0 with ⟨%e0, -, #He0⟩
    iunfold logPtr at He0
    icases He0 with ⟨%lv, #Hlv, #His⟩
    iunfold github_com.hashicorp.raft.logIs at His
    icases His with ⟨%Hli, -, -⟩
    obtain ⟨hidx, -, -⟩ := Hli
    have hidx' : lv.Index' = W64 (first : Int) := by
      simp only [Nat.add_zero] at hidx
      word
    have hpl : 0 < ptrs.length := by
      rw [hlen]; cases es with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    have hpos : 0 < sint.Z sl.len := by have := Hsl.1; word
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len from
      ⟨by word, by word⟩))]
    wp_apply wp_load_slice_index sl (sint.Z (W64 0)) ptrs dq p0 (by word) $$ [Hsl] as Hsl
    · iframe Hsl
      ipureintro; simpa using Hp0
    iStructNamed Hlv
    wp_auto
    wp_apply wp_entriesOf sl dq ptrs first es $$ [Hsl] as %out ⟨Hsl, #Hout⟩
    · iframe Hsl Hps
      ipureintro; exact hlen
    wp_apply wp_evLogStore lv.Index' out (entsOf es) $$ [$Hout] as %p Hp
    rw [hidx']
    wp_apply wp_Begin sk tc.sc p (evLogStoreV (W64 (first : Int)) (entsOf es))
        (fun r => iprop(Wl (.store first es) ∗ Ar (.store first es) ∗ (Cl (.store first es) ={⊤}=∗ tc.sc.R r)))
        $$ [$Hsink $Hp HW] as ⟨%r, Hheld, -, HW, HAr, HCl⟩
    · iintro %r
      iunfold logWriteLaw at Hlaw
      iapply Hlaw $$ %first %es %r %hne HW
    try wp_auto
    wp_bind (App (Val #(methods _ _ _)) _)
    iapply (wp_wand (Φ := fun v => iprop(⌜v = #interface.nil⌝ ∗ Cl (.store first es) ∗ Φ #interface.nil)))
      $$ [Hsl HW HAr HΦ]
    · iapply HSL $$ %sl %dq %ptrs %first %es %_ %(And.intro h1 (And.intro hlen hfl)) Hsl Hps HW
      iintro HW
      iapply ncau_mono own (fun A => own (A.store first es))
        (fun _ => iprop(Cl (.store first es) ∗ (sl ↦*{dq} ptrs -∗ Φ #interface.nil))) _ $$ []
      · iintro %_ ⟨HCl, HK⟩ Hsl
        iframe HCl
        isplitr
        · ipureintro; rfl
        iapply HK $$ Hsl
      iapply ncau_arm own (fun A => A.store first es) (Ar (.store first es)) (Cl (.store first es))
        iprop(sl ↦*{dq} ptrs -∗ Φ #interface.nil) $$ HAr
      iapply HΦ $$ HW
    iintro %v ⟨%Hv, HCl', HΦ⟩
    subst Hv
    imod HCl $$ HCl' with HR
    try wp_auto
    wp_apply wp_End sk tc.sc r $$ [$Hsink $Hheld $HR]
    try wp_auto
    iexact HΦ

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
