/-
Proof of `Spec/google_golang_org/grpc/peer/FromContext.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.google_golang_org.grpc.peer.FromContext

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.peer.Assumptions]

theorem peer.FromContext.wp_proof : peer.FromContext.spec (GF := GF) (hG := hG) := by
  intro ctx
  wp_start as #Hp
  iunfold peer.peerCtxOk at Hp
  icases Hp with ⟨%v, #Hv, #Hheld⟩
  iunfold context.valueAt at Hv
  wp_auto
  wp_apply Hv as %w %hw
  subst hw
  cases w with
  | nil =>
    wp_auto
    iapply HΦ
    ileft; ipureintro; exact ⟨rfl, rfl⟩
  | ok wi =>
    by_cases hty : wi.ty = go.GoType.PointerType google_golang_org.grpc.peer.Peer.ty
    · ihave #Hh := Hheld
      iunfold peer.peerHeld at Hh
      icases Hh with (%hnot | ⟨%l, %pv, %a, %la, %hv, -⟩)
      · exact absurd hty (hnot wi rfl)
      · have he := hv.1
        simp only [interface.mkOk, GoInterface.ok.injEq] at he
        subst he
        wp_auto
        iapply HΦ
        iright
        isplitr; · ipureintro; rfl
        iexact Hheld
    · wp_auto
      simp only [hty, ↓reduceIte]
      wp_auto
      iapply HΦ
      ileft; ipureintro; exact ⟨rfl, rfl⟩

end proof

end EtcdGrove
end Perennial
