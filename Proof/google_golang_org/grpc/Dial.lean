/-
Proof of `Spec/google_golang_org/grpc/Dial.lean` over the model's body (`models/grpc`, which keeps
grpc-go v1.84.0's `Dial`, `clientconn.go:195-197`: `DialContext(context.Background(), …)`;
quepaxa-dial, 2026-12-01, `grpc.Dial` per option (b), `notes/quepaxa-plain-plan.md` §8). Until then a
trust-boundary axiom (axiom 9 of the plan's §9), which option (b) replaced by `DialContext`'s proof over
`NewClient`'s widened axiom and `ClientConn.exitIdleMode`'s. Lean-first (no Rocq counterpart).
-/
module

public import Spec.google_golang_org.grpc.Dial
public import Spec.google_golang_org.grpc.DialContext
public import Perennial.Spec.context.Background

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]
variable [HasExt netExt] [π : NetProtoGS]

set_option goose.wp.extras true in
theorem grpc.Dial.wp_proof
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (wp_DialContext : grpc.DialContext.spec (GF := GF) (hG := hG)) :
    grpc.Dial.spec (GF := GF) (hG := hG) := by
  intro target sl ds Ok
  wp_start as ⟨#Htracing, #Hds, %Hp, #Hdok, #Hdir⟩
  wp_auto
  wp_apply wp_Background
  wp_apply wp_DialContext _ target sl ds Ok $$ [] as %conn %err ⟨%Herr, #Hconn, #Hcc, #Hco⟩
  · iframe #
    ipureintro; exact Hp
  subst Herr
  (try wp_auto)
  iapply HΦ
  iframe #
  ipureintro; rfl

end proof

end EtcdGrove
end Perennial
