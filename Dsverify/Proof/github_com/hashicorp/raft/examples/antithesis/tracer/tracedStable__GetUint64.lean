/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty): `tracer.tracedStable.GetUint64`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedStable__GetUint64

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

theorem tracedStable.GetUint64.wp_proof : tracedStable.GetUint64.spec (GF := GF) := by
  intro s tc x own Ws Wb Ar Cl key kb tid
  wp_start as ⟨#Hts, #Hk, Htok⟩
  iunfold isTStable at Hts
  icases Hts with ⟨%t, %γa, %b0, #Hin, #Ht, #Htr, #Hbt, #Hsync, %Wi, %Aw, %Cw, #Hst, #Hlaw, #Hcm⟩
  iunfold isStableStore at Hst
  icases Hst with ⟨#HGetU, -, -, -⟩
  wp_auto
  wp_bind (App (Val #(methods _ _ _)) _)
  iapply (wp_wand (Φ := fun v => iprop(∃ (w : w64) (err : GoInterface), ⌜v = PairV #w #err⌝ ∗ Φ (PairV #w #err))))
    $$ [Htok HΦ]
  · iapply HGetU $$ %key %kb %tid %_ Hk Htok
    iapply ncau_mono own (fun st => own st)
      (fun st => iprop(rtok tid -∗ Φ (PairV #((st.ints.lookup kb).getD (W64 0)) #interface.nil))) _ $$ [] HΦ
    iintro %st H Htok
    iexists _, interface.nil
    isplitr
    · ipureintro; rfl
    iapply H $$ Htok
  iintro %v ⟨%w, %err, %Hv, HΦ⟩
  subst Hv
  wp_auto
  iexact HΦ

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
