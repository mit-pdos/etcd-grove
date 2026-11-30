/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty): `tracer.tracedLogs.StoreLog`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedLogs__StoreLog
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedLogs__StoreLogs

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

theorem tracedLogs.StoreLog.wp_proof (wp_StoreLogs : tracedLogs.StoreLogs.spec (GF := GF)) :
    tracedLogs.StoreLog.spec (GF := GF) := by
  intro s tc x own Wl Ar Cl p first e
  wp_start as ⟨#Hts, %Hf, #Hp, HW⟩
  wp_auto
  wp_apply (wp_slice_literal (V := Loc) [p])
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_bind (App (Val (s @!! _ @!! _)) _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = #interface.nil⌝ ∗ Φ #interface.nil))) $$ [Hsl HW HΦ]
  · iapply (wp_StoreLogs s tc x own Wl Ar Cl _ (DFrac.own 1) [p] first [e]) $$ %_ [Hsl HW] [HΦ]
    · iframe Hpkg Hts Hsl HW
      isplitr
      · ipureintro; exact ⟨Hf.1, rfl, by simpa using Hf.2⟩
      isplitr
      · iapply BigSepL.bigSepL_singleton.2
        iexists e
        isplitr
        · ipureintro; rfl
        simp only [Nat.add_zero]
        iexact Hp
      iintro %h
      exact absurd h (List.cons_ne_nil e [])
    · iintro HW
      iapply ncau_mono own (fun A => iprop(own (A.store first [e]) ∗ Ar (.store first [e])))
        (fun _ => iprop(Cl (.store first [e]) ∗ Φ #interface.nil)) _ $$ []
      · iintro %_ ⟨HCl, HΦ⟩
        iframe HCl
        iintro -
        isplitr
        · ipureintro; rfl
        iexact HΦ
      iapply HΦ $$ HW
  iintro %v ⟨%Hv, HΦ⟩
  subst Hv
  wp_auto
  iexact HΦ

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
