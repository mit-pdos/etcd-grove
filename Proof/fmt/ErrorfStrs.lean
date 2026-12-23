/-
The proof of `Spec/fmt/ErrorfStrs.lean`, over Perennial's `fmt.wp_Errorf_bytes`: the spec's arguments are Perennial's `argsOkB`
(`fmt.strArgsAt_ok`), a `FileMode` through its `String()`'s spec. A trust-boundary axiom until 2026-12-23.
-/
module

public import Spec.fmt.ErrorfStrs
public import Spec.io.fs.FileMode__String
public import Perennial.Proof.fmt

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [_root_.Perennial.fmt.Assumptions] [io.fs.Assumptions]

/-- A `FileMode` under a method verb is a `Stringer` with a spec. -/
private theorem fmt.fileMode_argOkAt
    (wp_String : fs.FileMode.String.spec (GF := GF) (hG := hG)) (d : _root_.Perennial.fmt.Directive) (m : w32)
    (hv : d.verb ∈ _root_.Perennial.fmt.methodVerbs) (hs : d.sharpV = false) :
    ⊢ _root_.Perennial.fmt.argOkAt (GF := GF) _root_.Perennial.fmt.errorfVerbs d
      (interface.ok ⟨_root_.Perennial.io.fs.FileMode.ty, #m⟩) := by
  have h1 := (go.MethodSetIs.method_set_is (t := io.fs.FileMode.ty) go!"Format")
  have h2 := (go.MethodSetIs.method_set_is (t := io.fs.FileMode.ty) go!"Error")
  have h3 := (go.MethodSetIs.method_set_is (t := io.fs.FileMode.ty) go!"String")
  have h4 := (go.MethodSetIs.method_set_is (t := io.fs.FileMode.ty) go!"CanInterface")
  simp (config := { decide := true }) only [go.methodSetLookup, reduceIte] at h1 h2 h3 h4
  unfold _root_.Perennial.fmt.argOkAt
  iright; iright; ileft
  isplitr
  · ipureintro
    refine ⟨?_, hs, ?_⟩
    · unfold _root_.Perennial.fmt.errorfVerbs; exact List.mem_append_left _ hv
    · intro h; rw [h] at hv; exact absurd hv (by decide)
  unfold _root_.Perennial.fmt.argOk
  iright; iright
  isplitl []
  · rw [_root_.Perennial.fmt.stringMethodSpec_unfold]
    imodintro
    iintro %Φ HΦ
    wp_apply wp_String m as %s -
    iapply HΦ
  · ipureintro
    exact ⟨by simpa using h1, by simpa using h2,
      by simpa [_root_.Perennial.fmt.noArgStringSig] using h3, by simpa using h4⟩

private theorem fmt.strArgAt_ok (wp_String : fs.FileMode.String.spec (GF := GF) (hG := hG))
    (B : GoInterface → Option _root_.Perennial.fmt.Lent)
    (d : _root_.Perennial.fmt.Directive) (a : GoInterface) (h : fmt.strArgAt B d a) :
    ⊢ _root_.Perennial.fmt.argOkAtB (GF := GF) B _root_.Perennial.fmt.errorfVerbs d a := by
  unfold _root_.Perennial.fmt.argOkAtB
  cases a with
  | nil => ileft; unfold _root_.Perennial.fmt.argOkAt; itrivial
  | ok ii =>
    rcases h with h | h | ⟨hv, hs, hty, m, hm⟩
    · ileft; unfold _root_.Perennial.fmt.argOkAt; ileft; ipureintro; exact h
    · iright; ipureintro; exact h
    · ileft
      obtain ⟨ty, v⟩ := ii
      simp only at hty hm; subst hty hm
      iapply fmt.fileMode_argOkAt wp_String d m hv hs

private theorem fmt.strArgsAt_ok (wp_String : fs.FileMode.String.spec (GF := GF) (hG := hG))
    (B : GoInterface → Option _root_.Perennial.fmt.Lent)
    (ds : List _root_.Perennial.fmt.Directive) (xs : List GoInterface)
    (h : fmt.strArgsAt B ds xs) :
    ⊢ _root_.Perennial.fmt.argsOkAtB (GF := GF) B _root_.Perennial.fmt.errorfVerbs ds xs := by
  induction xs generalizing ds with
  | nil => cases ds <;> (unfold _root_.Perennial.fmt.argsOkAtB; itrivial)
  | cons a xs ih =>
    cases ds <;>
    · obtain ⟨h1, h2⟩ := h
      unfold _root_.Perennial.fmt.argsOkAtB
      isplitl []
      · iapply fmt.strArgAt_ok wp_String B _ a h1
      · iapply ih _ h2

/-- See `Spec/fmt/ErrorfStrs.lean`. -/
theorem fmt.ErrorfStrs.wp_proof (wp_String : fs.FileMode.String.spec (GF := GF) (hG := hG)) : fmt.ErrorfStrs.spec (GF := GF) (hG := hG) := by
  intro format args_sl args dq dqb B ds hds hargs
  iintro %Φ ⟨#Hpkg, Hsl, HB⟩ HΦ
  ihave Hok : _root_.Perennial.fmt.argsOkB (GF := GF) B _root_.Perennial.fmt.errorfVerbs format args $$ []
  · unfold _root_.Perennial.fmt.argsOkB
    iright; iexists ds
    isplitr
    · ipureintro; exact hds
    · iapply fmt.strArgsAt_ok wp_String B ds args hargs
  wp_apply (_root_.Perennial.fmt.wp_Errorf_bytes B dqb format args_sl args dq) $$ [$Hpkg $Hsl $HB $Hok]
    as %err ⟨Hsl, HB, %s, -, Herr⟩
  iunfold _root_.Perennial.fmt.errorfErr at Herr
  icases Herr with ⟨%hp, #HE, -⟩
  iapply HΦ
  iframe Hsl HB
  isplitl []
  · unfold errOk
    isplitr
    · ipureintro; exact ⟨hp.2.1, hp.2.2.1⟩
    imodintro
    iintro %Ψ HΨ
    iapply HE
    inext
    iapply HΨ
  · ipureintro; exact hp.2.2.2

end proof

end EtcdGrove
end Perennial
