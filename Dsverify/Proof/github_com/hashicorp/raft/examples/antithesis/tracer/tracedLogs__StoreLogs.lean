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
  wp_start as ⟨#Hts, %Hfe, Hsl, #Hps, HW⟩
  iunfold isTLogs at Hts
  icases Hts with ⟨%t, %γa, #Hin, #Ht, #Htr, #Hsync, %Wi, %Aw, %Cw, #Hlog, #Hlaw, -, #Hcm⟩
  ihave #Htr' := Htr
  iunfold isTracer at Htr'
  icases Htr' with ⟨%sk, %ch, %rm, %fm, #Hsk, #Hsink, -, -, -, -, -, -⟩
  iunfold isLogStore at Hlog
  icases Hlog with ⟨-, -, -, #HSL, -⟩
  obtain ⟨h1, hlen, hfl, hne⟩ := Hfe
  ihave %Hsl := ownSlice_len _ _ _ $$ Hsl
  wp_auto
  wp_if_destruct
  · -- empty: raft never stores an empty batch
    exfalso; apply hne
    apply List.eq_nil_of_length_eq_zero; rw [← hlen, Hsl.1]; word
  · -- an append: reported and armed first
    obtain ⟨p0, Hp0⟩ : ∃ p0, ptrs[0]? = some p0 := by
      cases ptrs with
      | nil => exact absurd (List.length_eq_zero_iff.mp hlen.symm) hne
      | cons p _ => exact ⟨p, rfl⟩
    iunfold logWriteLaw at Hlaw
    ihave ⟨%P, Hsy, Hrep⟩ := Hlaw $$ %first %es %hne HW
    wp_apply wp_beforeWrite t tc γa false P $$ [$Htr $Hsy] as HP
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
        (fun r => iprop(Wi (.store first es) ∗ Aw (.store first es) ∗ (Cw (.store first es) ={⊤}=∗ tc.sc.R r)))
        $$ [$Hsink $Hp HP Hrep] as ⟨%r, Hheld, -, HW, HAr, HCl⟩
    · iintro %r
      iapply Hrep $$ HP %r
    try wp_auto
    wp_bind (App (Val #(methods _ _ _)) _)
    iapply (wp_wand (Φ := fun v => iprop(⌜v = #interface.nil⌝ ∗ Cw (.store first es) ∗ Φ #interface.nil)))
      $$ [Hsl HW HAr HΦ]
    · iapply HSL $$ %sl %dq %ptrs %first %es %_ %(And.intro h1 (And.intro hlen hfl)) Hsl Hps HW
      iintro HW
      iapply ncau_mono own (fun A => own (A.store first es))
        (fun _ => iprop(Cw (.store first es) ∗ (sl ↦*{dq} ptrs -∗ Φ #interface.nil))) _ $$ []
      · iintro %_ ⟨HCl, HK⟩ Hsl
        iframe HCl
        isplitr
        · ipureintro; rfl
        iapply HK $$ Hsl
      iunfold commitLaw at Hcm
      ihave Hc := Hcm $$ %(LogOp.store first es)
      iapply ncau_commit own (fun A => A.store first es) (Wi (.store first es)) (Wl (.store first es))
        (Aw (.store first es)) (Ar (.store first es)) (Cl (.store first es)) (Cw (.store first es))
        iprop(sl ↦*{dq} ptrs -∗ Φ #interface.nil) $$ Hc HW HAr HΦ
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
