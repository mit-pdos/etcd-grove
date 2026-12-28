/-
**A `*Member` as `fmt` prints it** (`%+v`: `&{ID:1 RaftAttributes:{PeerURLs:[..] IsLearner:false}
Attributes:{Name:.. ClientURLs:[..]}}`, the id by its `String()`): a value printed by reflection (Perennial's
`fmt.HoldsTree`), and what printing it reads. For `RaftCluster.String`. Lean-first (2026-12-28; no Rocq
counterpart).
-/
module

public import Proof.fmt.SprintfTreeLen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Defs
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode
open go_etcd_io.etcd.server.v3.etcdserver.api
open _root_.Perennial.fmt (HoldsTree Tree FieldTree GoVal NoFormatMethods NoMethodType Quiet methodSpec MethodArg SwitchType)

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

local notation "idTy" => _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.types.ID.ty

/-- What printing a member's id calls, its `String()`, from the spec. -/
theorem membership.id_methodSpec (hID : types.ID.String.spec (GF := GF) (hG := hG)) (id : w64) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types ⊢
      methodSpec (GF := GF) ⟨idTy, #id⟩ go!"String" (· = types.idStr id) := by
  unfold methodSpec
  iintro #Hpkg !> %Φ HΦ
  wp_apply hID id as %s %hs
  iapply HΦ
  ipureintro; exact hs

private theorem mt_fieldRo (d : go.field_decl) : _root_.Perennial.fmt.fieldRo (W64 0) d true = W64 0 := by
  unfold _root_.Perennial.fmt.fieldRo; simp only [↓reduceIte]; decide

/-- `RaftAttributes` as `fmt` prints it. -/
theorem membership.holds_raftAttributes (pu : GoSlice) (il : Bool) (dq : DFrac) (pus : List GoString) :
    ∃ t R, t.At 2 ∧ (R ⊣⊢ pu ↦*{dq} pus) ∧ HoldsTree (GF := GF) (W64 0) membership.RaftAttributes.ty
      ⟨membership.RaftAttributes, membership.RaftAttributes.mk pu il⟩ t R := by
  obtain ⟨R1, hR1, h1⟩ := _root_.Perennial.fmt.holds_strings (GF := GF) pu dq pus
  haveI : go.NotLayoutModelled membership.RaftAttributes.ty :=
    ⟨by unfold membership.RaftAttributes.ty; decide⟩
  haveI : go.NotLayoutModelled go.bool := ⟨by decide⟩
  have hu : _root_.Perennial.underlying go.bool = go.bool := go.is_underlying
  let l : List (FieldTree (GF := GF)) :=
    [⟨go.field_decl.FieldDecl go!"PeerURLs" (go.SliceType go.string), true, (⟨GoSlice, pu⟩ : GoVal (GF := GF) (go.SliceType go.string)), .slice (pus.map .str), R1⟩,
     ⟨go.field_decl.FieldDecl go!"IsLearner" go.bool, true, (⟨Bool, il⟩ : GoVal (GF := GF) go.bool), .bool il, iprop(emp)⟩]
  have hfs : membership.RaftAttributes.fields = l.map (·.decl) := by
    unfold membership.RaftAttributes.fields; rfl
  refine ⟨_, iprop([∗list] f ∈ l, f.R), ?_, ?_, HoldsTree.struct (S := membership.RaftAttributes.ty)
    (fs := membership.RaftAttributes.fields) (membership.RaftAttributes.mk pu il) 2 l
    (fun _ => ⟨by go_type_set, by go_type_set, by go_type_set⟩) hfs ?_ ?_ ?_ ?_ ?_⟩
  · simp only [l, List.map_cons, List.map_nil, Tree.At, Tree.AtFields, _root_.and_true]
    rw [Tree.AtAll_iff]
    intro t ht
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ht
    trivial
  · exact (BigSepL.bigSepL_cons.trans (sep_congr_right BigSepL.bigSepL_singleton)).trans (sep_emp.trans hR1)
  · rw [hfs]; show 2 < 2 ^ 63; decide
  · exact reflect.directIfaceN_struct_last (fs := membership.RaftAttributes.fields)
      (f := go.field_decl.FieldDecl go!"IsLearner" go.bool) (u := go.bool) (k := 1) 0
      (by rw [hfs]; show 2 < 2 ^ 63; decide) (by rw [hfs]; rfl) hu
      (by decide) (by simp [go.kindOf, List.find?, go.bool]) (by decide) (by decide) (by decide)
  · intro q dq'
    rw [typedPointsto_unseal_eq]
    simp only [TypedPointsto.typedPointstoDef, named]
    have hs : (iprop([∗list] f ∈ l, structFieldRef membership.RaftAttributes (go.fieldDeclName f.decl) q ↦{dq'} f.X.x) :
        IProp GF) ⊣⊢ iprop(structFieldRef membership.RaftAttributes go!"PeerURLs" q ↦{dq'} pu ∗
          structFieldRef membership.RaftAttributes go!"IsLearner" q ↦{dq'} il) :=
      BigSepL.bigSepL_cons.trans (sep_congr_right BigSepL.bigSepL_singleton)
    constructor
    · iintro ⟨⟨H1, H2, -⟩, %hq⟩
      isplitr
      · ipureintro; exact hq
      iapply hs.2; isplitl [H1]
      · iexact H1
      · iexact H2
    · iintro ⟨%hq, H⟩
      icases hs.1 $$ H with ⟨H1, H2⟩
      isplitl
      · isplitl [H1]
        · iexact H1
        isplitl [H2]
        · iexact H2
        itrivial
      · ipureintro; exact hq
  · intro f hf
    simp only [l, List.mem_cons, List.not_mem_nil, _root_.or_false] at hf
    unfold membership.RaftAttributes.ty
    rcases hf with rfl | rfl <;> exact ⟨by rfl, by rfl, by rfl⟩
  · intro f hf
    simp only [l, List.mem_cons, List.not_mem_nil, _root_.or_false] at hf
    rcases hf with rfl | rfl
    · rw [mt_fieldRo]; exact h1
    · rw [mt_fieldRo]
      exact HoldsTree.bool (T := go.bool) il fun _ => ⟨by go_type_set, by go_type_set, by go_type_set⟩

/-- `Attributes` as `fmt` prints it. -/
theorem membership.holds_attributes (nm : GoString) (cu : GoSlice) (dq : DFrac) (cus : List GoString) :
    ∃ t R, t.At 2 ∧ (R ⊣⊢ cu ↦*{dq} cus) ∧ HoldsTree (GF := GF) (W64 0) membership.Attributes.ty
      ⟨membership.Attributes, membership.Attributes.mk nm cu⟩ t R := by
  obtain ⟨R1, hR1, h1⟩ := _root_.Perennial.fmt.holds_strings (GF := GF) cu dq cus
  haveI : go.NotLayoutModelled membership.Attributes.ty :=
    ⟨by unfold membership.Attributes.ty; decide⟩
  haveI : go.NotLayoutModelled go.string := ⟨by decide⟩
  have hu : _root_.Perennial.underlying (go.SliceType go.string) = go.SliceType go.string := go.is_underlying
  let l : List (FieldTree (GF := GF)) :=
    [⟨go.field_decl.FieldDecl go!"Name" go.string, true, (⟨GoString, nm⟩ : GoVal (GF := GF) go.string), .str nm, iprop(emp)⟩,
     ⟨go.field_decl.FieldDecl go!"ClientURLs" (go.SliceType go.string), true, (⟨GoSlice, cu⟩ : GoVal (GF := GF) (go.SliceType go.string)), .slice (cus.map .str), R1⟩]
  have hfs : membership.Attributes.fields = l.map (·.decl) := by
    unfold membership.Attributes.fields; rfl
  refine ⟨_, iprop([∗list] f ∈ l, f.R), ?_, ?_, HoldsTree.struct (S := membership.Attributes.ty)
    (fs := membership.Attributes.fields) (membership.Attributes.mk nm cu) 2 l
    (fun _ => ⟨by go_type_set, by go_type_set, by go_type_set⟩) hfs ?_ ?_ ?_ ?_ ?_⟩
  · simp only [l, List.map_cons, List.map_nil, Tree.At, Tree.AtFields, _root_.and_true, _root_.true_and]
    rw [Tree.AtAll_iff]
    intro t ht
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ht
    trivial
  · exact (BigSepL.bigSepL_cons.trans (sep_congr_right BigSepL.bigSepL_singleton)).trans (emp_sep.trans hR1)
  · rw [hfs]; show 2 < 2 ^ 63; decide
  · exact reflect.directIfaceN_struct_last (fs := membership.Attributes.fields)
      (f := go.field_decl.FieldDecl go!"ClientURLs" (go.SliceType go.string)) (u := go.SliceType go.string)
      (k := 23) 0
      (by rw [hfs]; show 2 < 2 ^ 63; decide) (by rw [hfs]; rfl) hu (by rfl) (by rfl) (by decide)
      (by decide) (by decide)
  · intro q dq'
    rw [typedPointsto_unseal_eq]
    simp only [TypedPointsto.typedPointstoDef, named]
    have hs : (iprop([∗list] f ∈ l, structFieldRef membership.Attributes (go.fieldDeclName f.decl) q ↦{dq'} f.X.x) :
        IProp GF) ⊣⊢ iprop(structFieldRef membership.Attributes go!"Name" q ↦{dq'} nm ∗
          structFieldRef membership.Attributes go!"ClientURLs" q ↦{dq'} cu) :=
      BigSepL.bigSepL_cons.trans (sep_congr_right BigSepL.bigSepL_singleton)
    constructor
    · iintro ⟨⟨H1, H2, -⟩, %hq⟩
      isplitr
      · ipureintro; exact hq
      iapply hs.2; isplitl [H1]
      · iexact H1
      · iexact H2
    · iintro ⟨%hq, H⟩
      icases hs.1 $$ H with ⟨H1, H2⟩
      isplitl
      · isplitl [H1]
        · iexact H1
        isplitl [H2]
        · iexact H2
        itrivial
      · ipureintro; exact hq
  · intro f hf
    simp only [l, List.mem_cons, List.not_mem_nil, _root_.or_false] at hf
    unfold membership.Attributes.ty
    rcases hf with rfl | rfl <;> exact ⟨by rfl, by rfl, by rfl⟩
  · intro f hf
    simp only [l, List.mem_cons, List.not_mem_nil, _root_.or_false] at hf
    rcases hf with rfl | rfl
    · rw [mt_fieldRo]
      exact HoldsTree.str (T := go.string) nm fun _ => ⟨by go_type_set, by go_type_set, by go_type_set⟩
    · rw [mt_fieldRo]; exact h1

/-- **A `*Member` as `fmt` prints it**: printing reads the record, the cells of its two URL slices, and calls its
id's `String()`. -/
theorem membership.holds_member (m : Loc) (hm : m ≠ null) (dq dqp dqc : DFrac) (id : w64) (pu cu : GoSlice)
    (il : Bool) (nm : GoString) (pus cus : List GoString) :
    ∃ t R, t.At 0 ∧
      (R ⊣⊢ m ↦{dq} membership.Member.mk id (membership.RaftAttributes.mk pu il) (membership.Attributes.mk nm cu) ∗
        methodSpec ⟨idTy, #id⟩ go!"String" (· = types.idStr id) ∗ pu ↦*{dqp} pus ∗ cu ↦*{dqc} cus) ∧
      HoldsTree (GF := GF) (W64 0) (go.PointerType membership.Member.ty) ⟨Loc, m⟩ t R := by
  obtain ⟨t1, R1, ha1, hR1, h1⟩ := membership.holds_raftAttributes (GF := GF) pu il dqp pus
  obtain ⟨t2, R2, ha2, hR2, h2⟩ := membership.holds_attributes (GF := GF) nm cu dqc cus
  haveI : go.NotLayoutModelled membership.Member.ty := ⟨by unfold membership.Member.ty; decide⟩
  haveI : go.NotLayoutModelled membership.Attributes.ty := ⟨by unfold membership.Attributes.ty; decide⟩
  haveI : go.NotLayoutModelled idTy :=
    ⟨by unfold _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.types.ID.ty; decide⟩
  have huid : _root_.Perennial.underlying idTy = go.uint64 := go.is_underlying
  have hk64 : go.kindOf go.uint64 = some 11 := by simp [go.kindOf, List.find?, go.uint64, go.bool, go.int, go.int8,
    go.int16, go.int32, go.int64, go.uint, go.uint8, go.uint16, go.uint32]
  have hus : _root_.Perennial.underlying (go.SliceType go.string) = go.SliceType go.string := go.is_underlying
  have hua : _root_.Perennial.underlying membership.Attributes.ty = go.StructType membership.Attributes.fields :=
    go.is_underlying
  have hum : _root_.Perennial.underlying membership.Member.ty = go.StructType membership.Member.fields :=
    go.is_underlying
  have hda : reflect.directIfaceN 2 membership.Attributes.ty = some false :=
    reflect.directIfaceN_struct_last (fs := membership.Attributes.fields)
      (f := go.field_decl.FieldDecl go!"ClientURLs" (go.SliceType go.string)) (u := go.SliceType go.string)
      (k := 23) 0
      (by unfold membership.Attributes.fields; show 2 < 2 ^ 63; decide)
      (by unfold membership.Attributes.fields; rfl) hus (by rfl) (by rfl) (by decide) (by decide) (by decide)
  have hidm : MethodArg ⟨idTy, #id⟩ go!"String" := by
    refine ⟨?_, by go_type_set, Or.inr ⟨rfl, by go_type_set, by go_type_set⟩⟩
    unfold SwitchType _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.types.ID.ty _root_.Perennial.reflect.Value.ty
    simp [go.bool, go.float32, go.float64, go.complex64, go.complex128, go.int, go.int8, go.int16,
      go.int32, go.int64, go.uint, go.uint8, go.uint16, go.uint32, go.uint64, go.uintptr, go.string]
  let l : List (FieldTree (GF := GF)) :=
    [⟨go.field_decl.FieldDecl go!"ID" idTy, true, (⟨w64, id⟩ : GoVal (GF := GF) idTy), .meth (types.idStr id),
      methodSpec ⟨idTy, #id⟩ go!"String" (· = types.idStr id)⟩,
     ⟨go.field_decl.EmbeddedField go!"RaftAttributes" membership.RaftAttributes.ty, true,
      (⟨membership.RaftAttributes, membership.RaftAttributes.mk pu il⟩ : GoVal (GF := GF) membership.RaftAttributes.ty), t1, R1⟩,
     ⟨go.field_decl.EmbeddedField go!"Attributes" membership.Attributes.ty, true,
      (⟨membership.Attributes, membership.Attributes.mk nm cu⟩ : GoVal (GF := GF) membership.Attributes.ty), t2, R2⟩]
  have hfs : membership.Member.fields = l.map (·.decl) := by unfold membership.Member.fields; rfl
  have hS := HoldsTree.struct (GF := GF) (ro := W64 0) (S := membership.Member.ty) (fs := membership.Member.fields)
    (membership.Member.mk id (membership.RaftAttributes.mk pu il) (membership.Attributes.mk nm cu)) 3 l
    (fun _ => ⟨by go_type_set, by go_type_set, by go_type_set⟩) hfs
    (by rw [hfs]; show 3 < 2 ^ 63; decide)
    (by
      rw [reflect.directIfaceN, show go.layoutModelled membership.Member.ty = false from
        go.NotLayoutModelled.not_layout_modelled, hum, hfs]
      simp [l, go.fieldDeclType, hda])
    (by
      intro q dq'
      rw [typedPointsto_unseal_eq]
      simp only [TypedPointsto.typedPointstoDef, named]
      have hs : (iprop([∗list] f ∈ l, structFieldRef membership.Member (go.fieldDeclName f.decl) q ↦{dq'} f.X.x) :
          IProp GF) ⊣⊢ iprop(structFieldRef membership.Member go!"ID" q ↦{dq'} id ∗
            structFieldRef membership.Member go!"RaftAttributes" q ↦{dq'} membership.RaftAttributes.mk pu il ∗
            structFieldRef membership.Member go!"Attributes" q ↦{dq'} membership.Attributes.mk nm cu) :=
        BigSepL.bigSepL_cons.trans (sep_congr_right (BigSepL.bigSepL_cons.trans
          (sep_congr_right BigSepL.bigSepL_singleton)))
      constructor
      · iintro ⟨⟨H1, H2, H3, -⟩, %hq⟩
        isplitr
        · ipureintro; exact hq
        iapply hs.2; isplitl [H1]
        · iexact H1
        isplitl [H2]
        · iexact H2
        · iexact H3
      · iintro ⟨%hq, H⟩
        icases hs.1 $$ H with ⟨H1, H2, H3⟩
        isplitl
        · isplitl [H1]
          · iexact H1
          isplitl [H2]
          · iexact H2
          isplitl [H3]
          · iexact H3
          itrivial
        · ipureintro; exact hq)
    (by
      intro f hf
      simp only [l, List.mem_cons, List.not_mem_nil, _root_.or_false] at hf
      unfold membership.Member.ty
      rcases hf with rfl | rfl | rfl <;> exact ⟨by rfl, by rfl, by rfl⟩)
    (by
      intro f hf
      simp only [l, List.mem_cons, List.not_mem_nil, _root_.or_false] at hf
      rcases hf with rfl | rfl | rfl
      · rw [mt_fieldRo]
        exact HoldsTree.meth (T := idTy) ⟨w64, id⟩ go!"String" (types.idStr id) 11 1 false
          (by rw [huid]; exact hk64) (by decide)
          (reflect.directIfaceN_of_kind (u := go.uint64) (k := 11) 0 hk64 (by omega) (by omega)) hidm
      · rw [mt_fieldRo]; exact h1
      · rw [mt_fieldRo]; exact h2)
  refine ⟨_, _, ?_, ?_, HoldsTree.ptr (E := membership.Member.ty) _ m dq _ _
    ⟨by go_type_set, by go_type_set, by go_type_set⟩ hm hS⟩
  · simp only [l, List.map_cons, List.map_nil, Tree.At, Tree.AtFields, Tree.isComposite, _root_.and_true, _root_.true_and]
    exact ⟨⟨by decide, by decide⟩, ha1, ha2⟩
  · exact sep_congr_right ((BigSepL.bigSepL_cons.trans (sep_congr_right (BigSepL.bigSepL_cons.trans
      (sep_congr_right BigSepL.bigSepL_singleton)))).trans (sep_congr_right (sep_congr hR1 hR2)))

end

end EtcdGrove
end Perennial
