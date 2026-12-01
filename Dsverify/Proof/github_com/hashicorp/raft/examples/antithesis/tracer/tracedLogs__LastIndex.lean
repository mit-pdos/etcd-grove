/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty): `tracer.tracedLogs.LastIndex`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedLogs__LastIndex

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

theorem tracedLogs.LastIndex.wp_proof : tracedLogs.LastIndex.spec (GF := GF) := by
  intro s tc x own Wl Ar Cl tid
  wp_start as ⟨#Hts, Htok⟩
  iunfold isTLogs at Hts
  icases Hts with ⟨%t, %γa, #Hin, #Ht, #Htr, #Hsync, %Wi, %Aw, %Cw, #Hlog, #Hlaw⟩
  iunfold isLogStore at Hlog
  icases Hlog with ⟨#HLast, -⟩
  wp_auto
  wp_bind (App (Val #(methods _ _ _)) _)
  iapply (wp_wand (Φ := fun v => iprop(∃ (w : w64) (err : GoInterface), ⌜v = PairV #w #err⌝ ∗ Φ (PairV #w #err))))
    $$ [Htok HΦ]
  · iapply HLast $$ %tid %_ Htok
    iapply ncau_mono own (fun A => own A)
      (fun A => iprop(rtok tid -∗ Φ (PairV #A.hi #interface.nil))) _ $$ [] HΦ
    iintro %A H Htok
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
