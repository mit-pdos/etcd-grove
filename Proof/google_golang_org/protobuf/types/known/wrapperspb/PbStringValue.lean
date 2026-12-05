/-
**`wrapperspb.StringValue` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-04, pb37-h-s43p: QuePaxa's `DecideResponse.ClientBatch.SingleMessage` files renamed, themselves `etcdserverpb.AuthRoleAddRequest`'s; by the
S4.1 recipe: `LeaseStatus`'s files with its `int64` a proto3 `string`, whose content **marshals** iff valid
UTF-8, as `LeaseGrantResponse`'s; batch D): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbStrValC`, and its owned predicates `pbStrValO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbStrValC` and `PbOwnedOk pbStrValC pbStrValO` are proved (`PbStringValueCodecOk.lean`).

- **Frozen** (`strValRoC l c`): the visible fields `↦□` (`strValCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `strValSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`strValOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`strValOwnC_intro`).
- **Decoded** (`strValDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `strValDecSt_own` makes it the owned object.
-/
module

public import Proof.google_golang_org.protobuf.types.known.wrapperspb.PbStringValueWire
public import Proof.go_etcd_io.raft.v3.InvPbCore
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import GeneratedProof.google_golang_org.protobuf.types.known.wrapperspb

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.protobuf.types.known

instance [GooseExts] [GoGlobalContext] : PbGoType wrapperspb.StringValue :=
  ⟨wrapperspb.StringValue.ty⟩

namespace WrappersPb
open EtcdPb WrappersPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*StringValue`'s visible fields at `dq`**. -/
def strValFields (l : Loc) (dq : DFrac) (c : StrValC) : IProp GF :=
  iprop(l.[wrapperspb.StringValue, go!"Value"] ↦{dq} c.value)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def strValCells (l : Loc) (c : StrValC) : IProp GF :=
  strValFields l DFrac.discard c

instance strValFields_persistent (l : Loc) (c : StrValC) :
    Persistent (strValFields (GF := GF) l DFrac.discard  c) := by
  unfold strValFields; infer_instance

instance strValCells_persistent (l : Loc) (c : StrValC) : Persistent (strValCells (GF := GF) l c) := by
  unfold strValCells; infer_instance

instance strValCells_timeless (l : Loc) (c : StrValC) : Timeless (strValCells (GF := GF) l c) := by
  unfold strValCells strValFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem strValCells_agree (l : Loc) (c1 c2 : StrValC) :
    strValCells (GF := GF) l c1 ⊢ strValCells l c2 -∗ ⌜c1.value = c2.value⌝ := by
  unfold strValCells strValFields
  iintro HF1 HF1'
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ipureintro; exact h1

theorem strValSize_congr (c1 c2 : StrValC) (h : c1.value = c2.value) (hu : c1.uf = c2.uf) :
    strValSize c1 = strValSize c2 := by
  have h1 := h
  unfold strValSize
  rw [h1, hu]

end defs

open Iris.ProofMode in
/-- **`StringValue`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_strVal [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF wrapperspb.StringValue where
  cells l uf n := iprop(∃ c : StrValC, strValCells l c ∗ ⌜c.uf = uf ∧ strValSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := strValCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact strValSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_strVal [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) wrapperspb.StringValue l uf n =
      iprop(∃ c : StrValC, strValCells l c ∗ ⌜c.uf = uf ∧ strValSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*StringValue` holding exactly `c`** (see the file header). -/
def strValRoC (l : Loc) (c : StrValC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ strValCells l c ∗ pbMsg wrapperspb.StringValue l c.uf ∗ ⌜ufWire strValSchema c.uf⌝)

instance strValRoC_persistent (l : Loc) (c : StrValC) : Persistent (strValRoC (GF := GF) l c) := by
  unfold strValRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbStrValC`'s `PbCodecOk` witness). -/
def strValFresh (l : Loc) (c : StrValC) : IProp GF :=
  pbFresh wrapperspb.StringValue l c.uf (strValSize c)

instance strValFresh_persistent (l : Loc) (c : StrValC) : Persistent (strValFresh (GF := GF) l c) := by
  unfold strValFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `StringValue`'s visible fields are its carrier at its size. -/
theorem strValRoC_cells (l : Loc) (c : StrValC) :
    strValRoC (GF := GF) l c ⊢ pbCells wrapperspb.StringValue l c.uf (strValSize c) := by
  rw [pbCells_strVal]
  unfold strValRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def strValOwnV (v : wrapperspb.StringValue) (c : StrValC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Value' = c.value ∧ ufWire strValSchema c.uf⌝)

/-- **An owned `*StringValue` holding `c`, its size cache `sc`.** -/
def strValOwnAt (l : Loc) (c : StrValC) (sc : w32) : IProp GF :=
  iprop(∃ v : wrapperspb.StringValue, l ↦ v ∗ strValOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*StringValue` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def strValOwnC (l : Loc) (c : StrValC) : IProp GF := iprop(∃ sc, strValOwnAt l c sc)

/-- Any owned `*StringValue` (`PbOwned`'s `anyC`). -/
def strValAny (l : Loc) : IProp GF := iprop(∃ v : wrapperspb.StringValue, l ↦ v)

/-- **The store of a `StringValue`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def strValTree (m : StrValC) : VTree :=
  .strct wrapperspb.StringValue.ty
    [(go!"Value", go.string)]
    [.leaf #m.value]

open Iris.ProofMode in
/-- **`StringValue` at its wire content: the data** (no axiom). Its model is its content. -/
def pbStrValM : PbModelC GF where
  ty := wrapperspb.StringValue.ty
  M := StrValC
  ro l m := iprop(∃ c, strValRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := models_lab.pbcodec.utf8Valid m.value = true
  wire m bs := strValDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val wrapperspb.StringValue))
  dec l m := iprop(∃ c, strValOwnC l c ∗ ⌜id c = m⌝)
  C := StrValC
  roC := strValRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(strValSchema, c.uf)]
  size := strValSize
  tree := strValTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold strValRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := strValOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`StringValue`'s encoder**: `strValEnc`, whose `enc_ok` is the round trip with `strValEnc_length` (a
theorem: no axiom). -/
def pbStrValC : PbTypeC GF where
  data := pbStrValM
  encd := { enc := strValEnc
            enc_ok := fun c hm hu hs => by
              have hl := strValEnc_length c
              have hs' : strValSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show strValDecodeC (strValEnc c) = some c
              exact strValDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`StringValue`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbStrValO : PbOwned (pbStrValC (GF := GF)) where
  ownC := strValOwnC
  ownCFresh l c := strValOwnAt l c (cacheStore (strValSize c))
  anyC := strValAny

@[simp] theorem pbEncC_pbStrValC (c : StrValC) : pbEncC (pbStrValC (GF := GF)) c = strValEnc c := rfl
@[simp] theorem pbStrValC_ty : (pbStrValC (GF := GF)).data.ty = wrapperspb.StringValue.ty := rfl
@[simp] theorem pbStrValC_roC : (pbStrValC (GF := GF)).data.roC = strValRoC := rfl
@[simp] theorem pbStrValC_size : (pbStrValC (GF := GF)).data.size = strValSize := rfl
@[simp] theorem pbStrValC_decC (l : Loc) (c : StrValC) :
    (pbStrValC (GF := GF)).data.decC l c = strValOwnC l c := rfl
@[simp] theorem pbStrValC_blank (l : Loc) :
    (pbStrValC (GF := GF)).data.blank l = iprop(l ↦ (zero_val wrapperspb.StringValue)) := rfl
theorem pbStrValC_marshals (c : StrValC) :
    (pbStrValC (GF := GF)).data.marshals ((pbStrValC (GF := GF)).data.modelOf c) ↔
      models_lab.pbcodec.utf8Valid c.value = true := .rfl
theorem pbStrValC_ufValid (c : StrValC) :
    (pbStrValC (GF := GF)).data.ufValid c ↔ ufWire strValSchema c.uf := by
  simp [PbModelC.ufValid, pbStrValC, pbStrValM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `StringValue`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem strValOwnC_intro (l : Loc) (v : wrapperspb.StringValue) (du : DFrac)
    (uf : List w8) (hu : ufWire strValSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      strValOwnC (GF := GF) l
        ⟨v.Value', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold strValOwnC strValOwnAt strValOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem strValOwnC_any (l : Loc) (c : StrValC) : strValOwnC (GF := GF) l c ⊢ strValAny l := by
  unfold strValOwnC strValOwnAt strValAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem strValOwnC_uf (l : Loc) (c : StrValC) :
    strValOwnC (GF := GF) l c ⊢ ⌜ufWire strValSchema c.uf⌝ := by
  unfold strValOwnC strValOwnAt strValOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem strValOwnAt_ownC (l : Loc) (c : StrValC) (sc : w32) :
    strValOwnAt (GF := GF) l c sc ⊢ strValOwnC l c := by
  unfold strValOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*StringValue` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def strValDecSt (l : Loc) (c : StrValC) : IProp GF :=
  iprop(∃ v : wrapperspb.StringValue,
    l ↦ v ∗ ⌜v.Value' = c.value⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem strValDecSt_own (l : Loc) (c : StrValC) (hu : ufWire strValSchema c.uf) :
    strValDecSt (GF := GF) l c ⊢ strValOwnC l c := by
  unfold strValDecSt strValOwnC strValOwnAt strValOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem strValDecSt_any (l : Loc) (c : StrValC) : strValDecSt (GF := GF) l c ⊢ strValAny l := by
  unfold strValDecSt strValAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end WrappersPb
end EtcdGrove
end Perennial
