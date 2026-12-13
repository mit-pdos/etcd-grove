/- Lean-first (no Rocq counterpart).

Lemmas of the transports' client side: a decoded vnode, nil or `ok`, is a pointer field's value
(`optVnodePtr`), and an `ok` vnode pointer is the decoding of an `ok` vnode (what the requests put).
-/
module

public import Chord.Proof.github_com.armon.go_chord.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- A decoded vnode, nil or `ok`, is nil or an `ok` vnode pointer. -/
theorem vnodeIs_opt (ok : VnodeV → Prop) (o : Option VnodeV) (p : Loc) (h : optOk ok o) :
    vnodeIs (GF := GF) o p ⊢ optVnodePtr ok p := by
  cases o with
  | none =>
    unfold vnodeIs optVnodePtr
    iintro %hp
    ileft; ipureintro; exact hp
  | some v =>
    iintro H
    unfold optVnodePtr
    iright
    iapply vnodeIs_ptr ok (some v) p h $$ H

theorem vnodeIs_opts (ok : VnodeV → Prop) (ps : List Loc) (vs : List (Option VnodeV))
    (h : ∀ o ∈ vs, optOk ok o) :
    ([∗list] p; o ∈ ps; vs, vnodeIs (GF := GF) o p) ⊢ [∗list] p ∈ ps, optVnodePtr ok p := by
  induction ps generalizing vs with
  | nil => iintro -; iapply BigSepL.bigSepL_nil.2; iempintro
  | cons p ps ih =>
    cases vs with
    | nil =>
      iintro H
      ihave %Hl := BigSepL2.bigSepL2_length $$ H
      simp at Hl
    | cons o vs =>
      iintro H
      icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨Hp, Hr⟩
      iapply BigSepL.bigSepL_cons.2
      isplitl [Hp]
      · iapply vnodeIs_opt ok o p (h o (by simp)) $$ Hp
      · iapply ih vs (fun x hx => h x (by simp [hx])) $$ Hr

/-- An `ok` vnode pointer is the decoding of an `ok` vnode, its host the pointer's `Host`. -/
theorem vnodePtr_is (ok : VnodeV → Prop) (p : Loc) :
    vnodePtr (GF := GF) ok p ⊢ ∃ (vv : github_com.armon.go_chord.Vnode) (id : List w8),
      ⌜ok ⟨id, vv.Host'⟩⌝ ∗ p ↦□ vv ∗ vnodeIs (some ⟨id, vv.Host'⟩) p := by
  unfold vnodePtr
  iintro ⟨%vv, %id, %Hnn, #Hvv, #Hid, %Hok⟩
  iexists vv, id
  iframe Hvv
  isplitr
  · ipureintro; exact Hok
  unfold vnodeIs
  iexists vv
  iframe Hvv Hid
  ipureintro; exact ⟨Hnn, rfl⟩

end defs

end github_com.armon.go_chord

end Perennial
