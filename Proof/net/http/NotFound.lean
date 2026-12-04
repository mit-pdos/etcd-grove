/-
Proof of `Spec/net/http/NotFound.lean` (#85): `NotFound`'s translated body calls `http.Error` at
`404`.
-/
module

public import Spec.net.http.NotFound

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.net.http.Assumptions]

theorem http.NotFound.wp_proof (H : http.HttpNet GF) (hError : http.Error_spec H) :
    http.NotFound.spec H := by
  intro wr r a R γk
  rw [show http.notFoundBody = (go!"404 page not found" ++ [W8 10] : List w8) from by
    unfold http.notFoundBody; decide]
  wp_start as ⟨Hw, #Hresp, Hhd⟩
  wp_auto
  wp_apply hError wr a R γk $$ [$Hw $Hhd] as Hw
  · isplitr
    · imodintro; iexact Hresp
    · ipureintro; decide
  iapply HΦ
  iexact Hw

end proof

end EtcdGrove
end Perennial
