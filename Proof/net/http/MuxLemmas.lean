/-
**Lemmas of the mux vocabulary** (#85, for `etcdhttp.newPeerHandler`): a handler of an address is a
handler of whatever a mux routes to it (`handlerFor_of_handlerOk`), a handler's lent resource can
carry a frame (`handlerOk_frame`), and a function registered by `HandleFunc` (`HandlerFunc(f)`) is a
handler of its pattern when calling `f` directly is (`handlerFor_HandlerFunc`: its `ServeHTTP` is the
translated `f(w, r)`). No trusted text: proved from the definitions of `Boundary.lean` and net/http's
translation.
-/
module

public import Proof.net.http.Boundary

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI Iris.ProofMode

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- A handler of `a` is a handler of `a` for whatever a mux routes to it. -/
theorem handlerFor_of_handlerOk (H : HttpNet GF) (a : GoString) (Rs : IProp GF)
    (pats : List GoString) (pat : GoString) (h : GoInterface) :
    handlerOk H a Rs h ⊢ handlerFor H a Rs pats pat h := by
  unfold handlerOk handlerFor
  iintro ⟨%hi, %Hh, #Hs⟩
  iexists hi
  isplitr
  · ipureintro; exact Hh
  iintro !> %wi %r %R %γk %rd Hra %Hr #Hreq Htk Hbody Hw Hhd %Hfl HRs
  iapply Hs $$ Hra %Hr.1 Hreq Htk Hbody Hw Hhd %Hfl HRs

/-- **A handler's lent resource with a frame**: a handler lending `Rs` lends `Rs ∗ X`, passing `X`
through untouched. -/
theorem handlerOk_frame (H : HttpNet GF) (a : GoString) (Rs X : IProp GF) (h : GoInterface) :
    handlerOk H a Rs h ⊢ handlerOk H a iprop(Rs ∗ X) h := by
  unfold handlerOk
  iintro ⟨%hi, %Hh, #Hs⟩
  iexists hi
  isplitr
  · ipureintro; exact Hh
  iintro !> %wi %r %R %γk %rd Hra %Hr #Hreq Htk Hbody Hw Hhd %Hfl ⟨HRs, HX⟩
  iapply wp_wand $$ [Hra Htk Hbody Hw Hhd HRs]
  · iapply Hs $$ Hra %Hr Hreq Htk Hbody Hw Hhd %Hfl HRs
  iintro %v ⟨HRs, Hd⟩
  iframe

/-- The same, for the requests routed to `pat`. -/
theorem handlerFor_frame (H : HttpNet GF) (a : GoString) (Rs X : IProp GF)
    (pats : List GoString) (pat : GoString) (h : GoInterface) :
    handlerFor H a Rs pats pat h ⊢ handlerFor H a iprop(Rs ∗ X) pats pat h := by
  unfold handlerFor
  iintro ⟨%hi, %Hh, #Hs⟩
  iexists hi
  isplitr
  · ipureintro; exact Hh
  iintro !> %wi %r %R %γk %rd Hra %Hr #Hreq Htk Hbody Hw Hhd %Hfl ⟨HRs, HX⟩
  iapply wp_wand $$ [Hra Htk Hbody Hw Hhd HRs]
  · iapply Hs $$ Hra %Hr Hreq Htk Hbody Hw Hhd %Hfl HRs
  iintro %v ⟨HRs, Hd⟩
  iframe

/-- **A function handling what is routed to `pat`** (persistent): `handlerFor`'s contract, of the
call `f(w, r)` itself. -/
def handlerFnFor (H : HttpNet GF) (a : GoString) (Rs : IProp GF) (pats : List GoString)
    (pat : GoString) (f : GoFunc) : IProp GF :=
  iprop(□ (∀ (wi : GoInterfaceOk) (r : Loc) (R : HReq) (γk : GName) (rd : GoInterface),
      reqAt r R rd -∗ ⌜R.host = a ∧ muxRoute pats R = some pat⌝ -∗ □ (H.proto a).req R γk -∗
        reqTicketOnce R γk -∗ reqBody H a R γk rd -∗ respWriter H (GoInterface.ok wi) a R γk none [] -∗
        respHdrs (GoInterface.ok wi) [] -∗
        ⌜go.typeSetContains wi.ty _root_.Perennial.net.http.Flusher.ty = true⌝ -∗ Rs -∗
        WP (App (App (Val #f) (Val #(GoInterface.ok wi))) (Val #r))
          {{ v, Rs ∗ handlerDone H (GoInterface.ok wi) a R γk v }}))

instance handlerFnFor_persistent (H : HttpNet GF) (a : GoString) (Rs : IProp GF)
    (pats : List GoString) (pat : GoString) (f : GoFunc) :
    Persistent (handlerFnFor H a Rs pats pat f) := by
  unfold handlerFnFor; infer_instance

end lemmas

section dispatch
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.net.http.Assumptions]

/-- **`HandlerFunc(f)` dispatches to `f`**: what `HandleFunc(pat, f)` registers handles what is routed
to `pat` when `f` does (`HandlerFunc.ServeHTTP`, translated: `f(w, r)`). -/
theorem handlerFor_HandlerFunc (H : HttpNet GF) (a : GoString) (Rs : IProp GF)
    (pats : List GoString) (pat : GoString) (f : GoFunc) :
    handlerFnFor H a Rs pats pat f ⊢
      handlerFor H a Rs pats pat
        (interface.mkOk _root_.Perennial.net.http.HandlerFunc.ty #f) := by
  unfold handlerFnFor handlerFor
  iintro #Hf
  iexists _
  isplitr
  · ipureintro; rfl
  iintro !> %wi %r %R %γk %rd Hra %Hr #Hreq Htk Hbody Hw Hhd %Hfl HRs
  wp_method_call
  wp_auto
  wp_bind (App (App (Val _) (Val _)) (Val _))
  iapply wp_wand $$ [Hra Htk Hbody Hw Hhd HRs]
  · iapply Hf $$ Hra %Hr Hreq Htk Hbody Hw Hhd %Hfl HRs
  iintro %v ⟨HRs, Hd⟩
  cases hp : v.isPanic
  · wp_auto
    iframe HRs
    unfold handlerDone
    icases Hd with (Hd | ⟨%hp', -⟩ | ⟨-, Hw⟩)
    · ileft; iexact Hd
    · rw [hp] at hp'; cases hp'
    · iright; iright; iframe Hw; ipureintro; exact isPanic_intoVal _
  · obtain ⟨p, rfl⟩ := val.isPanic_eq_true hp
    wp_auto
    iframe

end dispatch

end http
end EtcdGrove
end Perennial
