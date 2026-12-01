/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty): `tracer.tracedStable.SetUint64`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedStable__SetUint64
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__beforeWrite
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__raftOrNil
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evStableSetU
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

theorem tracedStable.SetUint64.wp_proof (wp_beforeWrite : Tracer.beforeWrite.spec (GF := GF))
    (wp_raftOrNil : Tracer.raftOrNil.spec (GF := GF))
    (wp_evStableSetU : evStableSetU.spec (GF := GF)) (wp_Begin : Sink.Begin.spec (GF := GF))
    (wp_End : Sink.End.spec (GF := GF)) : tracedStable.SetUint64.spec (GF := GF) := by
  intro s tc x own Ws Wb Ar Cl key kb v
  wp_start as ⟨#Hts, #Hk,  HW⟩
  iunfold isTStable at Hts
  icases Hts with ⟨%t, %γa, %b0, #Hin, #Ht, #Htr, #Hbt, #Hsync, %Wi, %Aw, %Cw, #Hst, #Hlaw, #Hcm⟩
  ihave #Htr' := Htr
  iunfold isTracer at Htr'
  icases Htr' with ⟨%sk, %ch, %rm, %fm, #Hsk, #Hsink, -, -, -, -, -, -⟩
  iunfold isStableStore at Hst
  icases Hst with ⟨-, #HSetU, -, #HSet⟩
  wp_auto
  ihave #Hdf : (⌜false = true⌝ -∗ attDone t tc γa) $$ []
  · iapply attDone_false
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun w => iprop(∃ b : Bool,
      ⌜w = #b ∧ (b = true → kb = (go!"CurrentTerm" : List w8) ∧ v = b0)⌝ ∗ key_ptr ↦ key ∗ s_ptr ↦ s ∗ val_ptr ↦ v)))
    $$ [key s val]
  · wp_apply wp_raftOrNil t tc γa false $$ [$Htr $Hdf] as %r -
    try wp_auto
    wp_if_destruct
    all_goals (try wp_auto)
    all_goals (try (wp_apply (wp_bytes_to_string key _ DFrac.discard) $$ [$Hk] as -))
    all_goals (try wp_auto)
    all_goals (try wp_if_destruct)
    all_goals (try wp_auto)
    all_goals
      iexists _
      iframe
      ipureintro
      refine ⟨rfl, ?_⟩
      intro hb
      first
        | exact absurd hb (by decide)
        | (constructor <;> simp_all)
  iintro %w ⟨%b, %Hwb, key, s, val⟩
  obtain ⟨Hw, Hb⟩ := Hwb
  subst Hw
  wp_auto
  all_goals
    iunfold stWriteLaw at Hlaw
    ihave ⟨%P, Hsy, Hrep⟩ := Hlaw $$ %(.setU kb v) %b
      %(fun h => by obtain ⟨h1, h2⟩ := Hb h; rw [h1, h2]) HW
    wp_apply wp_beforeWrite t tc γa b P $$ [$Htr $Hsy] as HP
    try wp_auto
    wp_apply (wp_bytes_to_string key kb DFrac.discard) $$ [$Hk] as -
    wp_apply wp_evStableSetU kb v as %p Hp
    wp_apply wp_Begin sk tc.sc p (evStableSetUV kb v)
        (fun r => iprop(Wi (.setU kb v) ∗ Aw (.setU kb v) ∗ (Cw (.setU kb v) ={⊤}=∗ tc.sc.R r)))
        $$ [$Hsink $Hp HP Hrep] as ⟨%r, Hheld, -, HW, HAr, HCl⟩
    · iintro %r
      rw [show evStableSetUV kb v = stEvV (.setU kb v) from rfl]
      iapply Hrep $$ HP %r
    try wp_auto
    wp_bind (App (App (Val #(methods _ _ _)) _) _)
    iapply (wp_wand (Φ := fun w => iprop(⌜w = #interface.nil⌝ ∗ Cw (.setU kb v) ∗ Φ #interface.nil))) $$ [HW HAr HΦ]
    · iapply HSetU $$ %key %kb %v %_ Hk HW
      iintro HW
      iapply ncau_mono own (fun st => own ({ st with ints := st.ints.insert kb v }))
        (fun _ => iprop(Cw (.setU kb v) ∗ Φ #interface.nil)) _ $$ []
      · iintro %_ ⟨HCl, HΦ⟩
        iframe HCl HΦ
        ipureintro; rfl
      iunfold commitLaw at Hcm
      ihave Hc := Hcm $$ %(StableOp.setU kb v)
      iapply ncau_commit own (fun st => { st with ints := st.ints.insert kb v }) (Wi (.setU kb v)) (Wb (.setU kb v)) (Aw (.setU kb v)) (Ar (.setU kb v))
        (Cl (.setU kb v)) (Cw (.setU kb v)) (Φ #interface.nil) $$ Hc HW HAr HΦ
    iintro %w ⟨%Hw, HCl', HΦ⟩
    subst Hw
    imod HCl $$ HCl' with HR
    try wp_auto
    wp_apply wp_End sk tc.sc r $$ [$Hsink $Hheld $HR]
    try wp_auto
    iexact HΦ

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
