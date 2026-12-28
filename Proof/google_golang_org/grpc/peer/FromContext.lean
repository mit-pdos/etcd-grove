/-
The proof of `Spec/google_golang_org/grpc/peer/FromContext.lean`, over grpc's body.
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
  wp_start as #Hc
  iunfold peer.peerCtxOk at Hc
  icases Hc with ⟨%v, #Hcv, #Hh⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hv := context.valueAt_of_ctxValue ctx _ _ $$ [$Pctx $Hcv]
  iunfold context.valueAt at Hv
  wp_auto
  wp_apply Hv as %w %hw
  subst hw
  iunfold peer.peerHeld at Hh
  icases Hh with (%hn | ⟨%l, %pv, %a, %la, %hp, #Hl⟩)
  · cases w with
    | nil =>
      wp_auto
      iapply HΦ
      ileft; ipureintro; rfl
    | ok wi =>
      have hty := hn wi rfl
      wp_auto
      simp only [hty, ↓reduceIte]
      wp_auto
      iapply HΦ
      ileft; ipureintro; rfl
  · obtain ⟨hv, ha, -⟩ := hp
    subst hv
    simp only [interface.mkOk, ↓reduceIte, decide_true]
    wp_auto
    iapply HΦ
    iright
    isplitr
    · ipureintro; rfl
    iexists pv, a
    iframe Hl
    ipureintro; exact ha

end proof

end EtcdGrove
end Perennial
