/-
**`authpb.Permission` as a protobuf message type at its wire content** (#37 S4.3 batch H, 2026-12-04; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without message fields): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbPermC`, and its owned predicates `pbPermO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbPermC` and `PbOwnedOk pbPermC pbPermO` are proved (`PbPermissionCodecOk.lean`).

- **Frozen** (`permRoC l c`): the visible fields `↦□` (`permCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `permSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`permOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`permOwnC_intro`).
- **Decoded** (`permDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `permDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.authpb.PbPermissionWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType authpb.Permission :=
  ⟨authpb.Permission.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*Permission`'s visible fields at `dq`**, the bytes fields' slices. -/
def permFields (l : Loc) (dq : DFrac) (s2 s3 : GoSlice) (c : PermC) : IProp GF :=
  iprop(l.[authpb.Permission, go!"PermType"] ↦{dq} c.permType ∗
    l.[authpb.Permission, go!"Key"] ↦{dq} s2 ∗
    l.[authpb.Permission, go!"RangeEnd"] ↦{dq} s3)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def permCells (l : Loc) (c : PermC) : IProp GF :=
  iprop(∃ s2 s3 : GoSlice, permFields l DFrac.discard s2 s3 c ∗ s2 ↦*□ c.key ∗ s3 ↦*□ c.rangeEnd)

instance permFields_persistent (l : Loc) (s2 s3 : GoSlice) (c : PermC) :
    Persistent (permFields (GF := GF) l DFrac.discard s2 s3 c) := by
  unfold permFields; infer_instance

instance permCells_persistent (l : Loc) (c : PermC) : Persistent (permCells (GF := GF) l c) := by
  unfold permCells; infer_instance

instance permCells_timeless (l : Loc) (c : PermC) : Timeless (permCells (GF := GF) l c) := by
  unfold permCells permFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem permCells_agree (l : Loc) (c1 c2 : PermC) :
    permCells (GF := GF) l c1 ⊢ permCells l c2 -∗ ⌜c1.permType = c2.permType ∧ c1.key = c2.key ∧ c1.rangeEnd = c2.rangeEnd⌝ := by
  unfold permCells permFields
  iintro ⟨%s2, %s3, ⟨HF1, HF2, HF3⟩, HB2, HB3⟩ ⟨%s2', %s3', ⟨HF1', HF2', HF3'⟩, HB2', HB3'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HF3 HF3'
  subst h2 h3
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ HB2 HB2'
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HB3 HB3'
  ipureintro; exact ⟨h1, e2, e3⟩

theorem permSize_congr (c1 c2 : PermC) (h : c1.permType = c2.permType ∧ c1.key = c2.key ∧ c1.rangeEnd = c2.rangeEnd) (hu : c1.uf = c2.uf) :
    permSize c1 = permSize c2 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold permSize
  rw [h1, h2, h3, hu]

end defs

open Iris.ProofMode in
/-- **`Permission`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_perm [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF authpb.Permission where
  cells l uf n := iprop(∃ c : PermC, permCells l c ∗ ⌜c.uf = uf ∧ permSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := permCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact permSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_perm [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) authpb.Permission l uf n =
      iprop(∃ c : PermC, permCells l c ∗ ⌜c.uf = uf ∧ permSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*Permission` holding exactly `c`** (see the file header). -/
def permRoC (l : Loc) (c : PermC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ permCells l c ∗ pbMsg authpb.Permission l c.uf ∗ ⌜ufWire permSchema c.uf⌝)

instance permRoC_persistent (l : Loc) (c : PermC) : Persistent (permRoC (GF := GF) l c) := by
  unfold permRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbPermC`'s `PbCodecOk` witness). -/
def permFresh (l : Loc) (c : PermC) : IProp GF :=
  pbFresh authpb.Permission l c.uf (permSize c)

instance permFresh_persistent (l : Loc) (c : PermC) : Persistent (permFresh (GF := GF) l c) := by
  unfold permFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `Permission`'s visible fields are its carrier at its size. -/
theorem permRoC_cells (l : Loc) (c : PermC) :
    permRoC (GF := GF) l c ⊢ pbCells authpb.Permission l c.uf (permSize c) := by
  rw [pbCells_perm]
  unfold permRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def permOwnV (v : authpb.Permission) (c : PermC) : IProp GF :=
  iprop((∃ d, v.Key' ↦*{d} c.key) ∗ (∃ d, v.RangeEnd' ↦*{d} c.rangeEnd) ∗ (∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.PermType' = c.permType ∧ ufWire permSchema c.uf⌝)

/-- **An owned `*Permission` holding `c`, its size cache `sc`.** -/
def permOwnAt (l : Loc) (c : PermC) (sc : w32) : IProp GF :=
  iprop(∃ v : authpb.Permission, l ↦ v ∗ permOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*Permission` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def permOwnC (l : Loc) (c : PermC) : IProp GF := iprop(∃ sc, permOwnAt l c sc)

/-- Any owned `*Permission` (`PbOwned`'s `anyC`). -/
def permAny (l : Loc) : IProp GF := iprop(∃ v : authpb.Permission, l ↦ v)

/-- **The store of a `Permission`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def permTree (m : PermC) : VTree :=
  .strct authpb.Permission.ty
    [(go!"PermType", authpb.Permission_Type.ty), (go!"Key", go.GoType.SliceType go.byte), (go!"RangeEnd", go.GoType.SliceType go.byte)]
    [.leaf #m.permType, bytesTree go.byte m.key, bytesTree go.byte m.rangeEnd]

open Iris.ProofMode in
/-- **`Permission` at its wire content: the data** (no axiom). Its model is its content. -/
def pbPermM : PbModelC GF where
  ty := authpb.Permission.ty
  M := PermC
  ro l m := iprop(∃ c, permRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := permDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val authpb.Permission))
  dec l m := iprop(∃ c, permOwnC l c ∗ ⌜id c = m⌝)
  C := PermC
  roC := permRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(permSchema, c.uf)]
  size := permSize
  tree := permTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold permRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := permOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`Permission`'s encoder**: `permEnc`, whose `enc_ok` is the round trip with `permEnc_length` (a
theorem: no axiom). -/
def pbPermC : PbTypeC GF where
  data := pbPermM
  encd := { enc := permEnc
            enc_ok := fun c _ hu hs => by
              have hl := permEnc_length c
              have hs' : permSize c < 2 ^ 63 := hs
              have h2 : c.key.length < 2 ^ 64 := by have := permSize_key_le c; omega
              have h3 : c.rangeEnd.length < 2 ^ 64 := by have := permSize_rangeEnd_le c; omega
              refine ⟨?_, hl⟩
              show permDecodeC (permEnc c) = some c
              exact permDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) h2 h3 }

/-- **`Permission`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbPermO : PbOwned (pbPermC (GF := GF)) where
  ownC := permOwnC
  ownCFresh l c := permOwnAt l c (cacheStore (permSize c))
  anyC := permAny

@[simp] theorem pbEncC_pbPermC (c : PermC) : pbEncC (pbPermC (GF := GF)) c = permEnc c := rfl
@[simp] theorem pbPermC_ty : (pbPermC (GF := GF)).data.ty = authpb.Permission.ty := rfl
@[simp] theorem pbPermC_roC : (pbPermC (GF := GF)).data.roC = permRoC := rfl
@[simp] theorem pbPermC_size : (pbPermC (GF := GF)).data.size = permSize := rfl
@[simp] theorem pbPermC_decC (l : Loc) (c : PermC) :
    (pbPermC (GF := GF)).data.decC l c = permOwnC l c := rfl
@[simp] theorem pbPermC_blank (l : Loc) :
    (pbPermC (GF := GF)).data.blank l = iprop(l ↦ (zero_val authpb.Permission)) := rfl
theorem pbPermC_ufValid (c : PermC) :
    (pbPermC (GF := GF)).data.ufValid c ↔ ufWire permSchema c.uf := by
  simp [PbModelC.ufValid, pbPermC, pbPermM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `Permission`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem permOwnC_intro (l : Loc) (v : authpb.Permission) (d2 : DFrac) (d3 : DFrac) (du : DFrac)
    (b2 : List w8) (b3 : List w8) (uf : List w8) (hu : ufWire permSchema uf) :
    l ↦ v ∗ v.Key' ↦*{d2} b2 ∗ v.RangeEnd' ↦*{d3} b3 ∗ v.unknownFields' ↦*{du} uf ⊢
      permOwnC (GF := GF) l
        ⟨v.PermType', b2, b3, uf⟩ := by
  iintro ⟨Hl, HB2, HB3, Hu⟩
  unfold permOwnC permOwnAt permOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [HB2 HB3 Hu]
  · isplitl [HB2]
    · iexists d2; iexact HB2
    isplitl [HB3]
    · iexists d3; iexact HB3
    isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem permOwnC_any (l : Loc) (c : PermC) : permOwnC (GF := GF) l c ⊢ permAny l := by
  unfold permOwnC permOwnAt permAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem permOwnC_uf (l : Loc) (c : PermC) :
    permOwnC (GF := GF) l c ⊢ ⌜ufWire permSchema c.uf⌝ := by
  unfold permOwnC permOwnAt permOwnV
  iintro ⟨%sc, %v, -, ⟨-, -, -, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem permOwnAt_ownC (l : Loc) (c : PermC) (sc : w32) :
    permOwnAt (GF := GF) l c sc ⊢ permOwnC l c := by
  unfold permOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- Unknown fields with one more record are not empty. -/
theorem ufApp_ne_nil (u : List w8) (n t : Nat) (x : List w8) : ¬ u ++ Wire.tag n t ++ x = [] := by
  intro h
  have h1 := varintSize_pos1 (n * 8 + t)
  have h2 := congrArg List.length h
  simp only [List.length_append, List.length_nil, Wire.tag] at h2
  simp only [varintSize] at h1
  omega

/-- **A `*Permission` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to), their slice nil if they are empty (the decoder resets the message first;
`auth.ownPermX` says so). -/
def permDecSt (l : Loc) (c : PermC) : IProp GF :=
  iprop(∃ v : authpb.Permission,
    l ↦ v ∗ v.Key' ↦* c.key ∗ v.RangeEnd' ↦* c.rangeEnd ∗ ⌜v.PermType' = c.permType ∧ (c.uf = [] → v.unknownFields' = slice.nil)⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem permDecSt_own (l : Loc) (c : PermC) (hu : ufWire permSchema c.uf) :
    permDecSt (GF := GF) l c ⊢ permOwnC l c := by
  unfold permDecSt permOwnC permOwnAt permOwnV
  iintro ⟨%v, Hl, HB2, HB3, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [HB2]
    · iexists (DFrac.own 1); iexact HB2
    isplitl [HB3]
    · iexists (DFrac.own 1); iexact HB3
    isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs.1, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem permDecSt_any (l : Loc) (c : PermC) : permDecSt (GF := GF) l c ⊢ permAny l := by
  unfold permDecSt permAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
