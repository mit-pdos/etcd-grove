/-
The proof of `Spec/google_golang_org/grpc/peer/FromContext.lean`, over grpc's translated body: the context's
`Value(peerKey{})` is the value `peer.peerCtxOk` names, a `*Peer` of the transport or no `*Peer`.
-/
module

public import Spec.google_golang_org.grpc.peer.FromContext

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.peer.Assumptions]

theorem peer.FromContext.wp_proof : peer.FromContext.spec (GF := GF) (hG := hG) := by
  intro ctx
  wp_start as #Hpeer
  iunfold peer.peerCtxOk at Hpeer
  icases Hpeer with ⟨%v, #Hv, #Hheld⟩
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
    · ihave #Hheld' := Hheld
      iunfold peer.peerHeld at Hheld'
      icases Hheld' with (%hne | ⟨%l, %pv, %a, %la, %hpv, #Hl⟩)
      · exact absurd hty (hne wi rfl)
      obtain ⟨hv, -⟩ := hpv
      rw [hv]
      simp only [interface.mkOk, ↓reduceIte, decide_true]
      wp_auto
      iapply HΦ
      iright
      isplitr
      · ipureintro; rfl
      · iexact Hheld
    · wp_auto
      simp only [hty, ↓reduceIte]
      wp_auto
      iapply HΦ
      ileft; ipureintro; exact ⟨rfl, rfl⟩

end proof

end EtcdGrove
end Perennial
