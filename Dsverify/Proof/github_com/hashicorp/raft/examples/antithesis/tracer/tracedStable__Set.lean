/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty): `tracer.tracedStable.Set`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedStable__Set
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__beforeWrite
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Name
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evStableSetS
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

theorem tracedStable.Set.wp_proof (wp_beforeWrite : Tracer.beforeWrite.spec (GF := GF)) (wp_Name : Name.spec (GF := GF))
    (wp_evStableSetS : evStableSetS.spec (GF := GF)) (wp_Begin : Sink.Begin.spec (GF := GF))
    (wp_End : Sink.End.spec (GF := GF)) : tracedStable.Set.spec (GF := GF) := by
  intro s tc x own Ws Wb Ar Cl key vs kb vb
  wp_start as ⟨#Hts, #Hk, #Hv, HW⟩
  iunfold isTStable at Hts
  icases Hts with ⟨%t, %γa, %b0, #Hin, #Ht, #Htr, #Hbt, #Hsync, %Wi, %Aw, %Cw, #Hst, #Hlaw, #Hcm⟩
  ihave #Htr' := Htr
  iunfold isTracer at Htr'
  icases Htr' with ⟨%sk, %ch, %rm, %fm, #Hsk, #Hsink, -, -, -, -, -, -⟩
  iunfold isStableStore at Hst
  icases Hst with ⟨-, #HSetU, -, #HSet⟩
  wp_auto
  iunfold stWriteLaw at Hlaw
  ihave ⟨%P, Hsy, Hrep⟩ := Hlaw $$ %(.set kb vb) %false %(fun h => absurd h (by decide)) HW
  wp_apply wp_beforeWrite t tc γa false P $$ [$Htr $Hsy] as HP
  try wp_auto
  wp_apply (wp_bytes_to_string key kb DFrac.discard) $$ [$Hk] as -
  wp_apply (wp_bytes_to_string vs vb DFrac.discard) $$ [$Hv] as -
  wp_apply wp_Name vb
  wp_apply wp_evStableSetS kb (nameV vb) as %p Hp
  wp_apply wp_Begin sk tc.sc p (evStableSetSV kb (nameV vb))
      (fun r => iprop(Wi (.set kb vb) ∗ Aw (.set kb vb) ∗ (Cw (.set kb vb) ={⊤}=∗ tc.sc.R r)))
      $$ [$Hsink $Hp HP Hrep] as ⟨%r, Hheld, -, HW, HAr, HCl⟩
  · iintro %r
    rw [show evStableSetSV kb (nameV vb) = stEvV (.set kb vb) from rfl]
    iapply Hrep $$ HP %r
  try wp_auto
  wp_bind (App (App (Val #(methods _ _ _)) _) _)
  iapply (wp_wand (Φ := fun w => iprop(⌜w = #interface.nil⌝ ∗ Cw (.set kb vb) ∗ Φ #interface.nil))) $$ [HW HAr HΦ]
  · iapply HSet $$ %key %vs %kb %vb %_ Hk Hv HW
    iintro HW
    iapply ncau_mono own (fun st => own ({ st with bytes := st.bytes.insert kb vb }))
      (fun _ => iprop(Cw (.set kb vb) ∗ Φ #interface.nil)) _ $$ []
    · iintro %_ ⟨HCl, HΦ⟩
      iframe HCl HΦ
      ipureintro; rfl
    iunfold commitLaw at Hcm
    ihave Hc := Hcm $$ %(StableOp.set kb vb)
    iapply ncau_commit own (fun st => { st with bytes := st.bytes.insert kb vb }) (Wi (.set kb vb)) (Wb (.set kb vb)) (Aw (.set kb vb)) (Ar (.set kb vb))
      (Cl (.set kb vb)) (Cw (.set kb vb)) (Φ #interface.nil) $$ Hc HW HAr HΦ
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
