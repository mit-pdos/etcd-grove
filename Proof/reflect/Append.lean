/-
`reflect.Append`, from Perennial's spec of its translated body (see the spec).
-/
module

public import Spec.reflect.Append
public import Perennial.Golang.Theory.SliceBounds
public import Perennial.Proof.reflect.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode reflectM

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [reflect.Assumptions]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- An `Obj`'s points-to holds its `ResourceVersion`'s first byte, a heap cell. -/
theorem obj_firstCell (l : Loc) (v : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj) :
    typedPointsto (GF := GF) l v (DFrac.own 1) ⊢
      (heapPointsto (structFieldRef github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj go!"ResourceVersion" l) (DFrac.own 1)
        (LitV (LitByte (BitVec.ofNat 8 v.ResourceVersion'.toNat))) : IProp GF) := by
  refine (typedPointsto_split l v _).trans ?_
  simp only [TypedPointsto.typedPointstoDef]
  iintro H
  icases H with ⟨-, -, -, -, -, -, H1, -⟩
  ihave H1 := typedPointsto_split _ _ _ $$ H1
  ihave H1 : bytesPointsto (structFieldRef github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj go!"ResourceVersion" l)
      (DFrac.own 1) (BitVec.ofNat 8 v.ResourceVersion'.toNat :: natBytes 7 (v.ResourceVersion'.toNat / 256)) $$ [H1]
  · iExactEq H1; rfl
  iunfold bytesPointsto at H1
  icases H1 with ⟨H1, -⟩
  iexact H1

/-- A fully owned slice of `Obj`s has fewer than `2^47` elements, so its length plus one is an `int`. -/
theorem objSlice_length_lt (s : GoSlice) (os : List github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj) :
    (s ↦* os : IProp GF) ⊢ ⌜(os.length : Int) < maxAddr⌝ :=
  ownSlice_length_lt_maxAddr_of_fields _ _ obj_firstCell s os

theorem reflect.Append.wp_proof [HasExt reflectExt] : reflect.Append.spec (GF := GF) (hG := hG) := by
  intro v p dq s os e esl dqe q dq' o
  haveI : go.NotLayoutModelled github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty :=
    ⟨by unfold github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty; decide⟩
  haveI : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty ↓u
      go.StructType github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.fields :=
    ⟨go.is_underlying (t := github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty)⟩
  iintro %Φ ⟨#Hinit, %Hpre, Hesl, Hp, Hs, Hcap, Hq⟩ HΦ
  obtain ⟨⟨k, hk, rfl⟩, he⟩ := Hpre
  rw [go.is_underlying] at hk
  cases hk
  ihave %Hl := ownSlice_len _ _ _ $$ Hs
  ihave %Hle := ownSlice_len _ _ _ $$ Hesl
  ihave %Hlt := objSlice_length_lt _ _ $$ Hs
  icases (_root_.Perennial.reflect.reflElem_holds he dq' o) $$ Hq with ⟨%hero, Hq⟩
  wp_apply (_root_.Perennial.reflect.wp_Append (V := github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj)
    (S := go.SliceType github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty)
    (E := github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty) 25
    (_root_.Perennial.reflect.Value.mk (go.tok (go.SliceType github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty))
      (interface.mkOk (go.PointerType (go.SliceType github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty)) #p)
      (W64 ((23 : Nat) : Int) ||| W64 128 ||| W64 256))
    p dq s os esl dqe [e] dq' [o]
    rfl rfl rfl (Or.inl (by unfold github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty; rfl))
    rfl rfl (show (W64 ((23 : Nat) : Int) ||| W64 128 ||| W64 256 : w64) &&& W64 31 = W64 23 by decide)
    (show (W64 ((23 : Nat) : Int) ||| W64 128 ||| W64 256 : w64) &&& W64 96 = W64 0 by decide)
    (by simp only [List.length_cons, List.length_nil] at Hle; simp only [maxAddr] at Hlt; word))
    $$ [Hp Hs Hcap Hesl Hq] as %q' %s' ⟨Hp, Hq', Hs', Hcap, Hesl, Hxs⟩
  · iframe #
    iframe
    isplitr
    · ipureintro; exact hero
    iapply BigSepL2.bigSepL2_nil
    itrivial
  icases BigSepL2.bigSepL2_singleton.1 $$ Hxs with ⟨Hq, -⟩
  ihave Hq := reflElem_holds_inv he _ _ $$ Hq
  ihave Hw := sliceValue_holds _ _ _ $$ Hq'
  iapply HΦ
  iexists s'
  iframe
  ipureintro
  exact (show (W64 23 ||| W64 128 : w64) &&& W64 96 = W64 0 by decide)

end proof

end EtcdGrove
end Perennial
