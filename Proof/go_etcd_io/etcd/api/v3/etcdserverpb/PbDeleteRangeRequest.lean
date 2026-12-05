/-
**`etcdserverpb.DeleteRangeRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without message fields): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbDelRangeReqC`, and its owned predicates `pbDelRangeReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbDelRangeReqC` and `PbOwnedOk pbDelRangeReqC pbDelRangeReqO` are proved (`PbDeleteRangeRequestCodecOk.lean`).

- **Frozen** (`delRangeReqRoC l c`): the visible fields `↦□` (`delRangeReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `delRangeReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`delRangeReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`delRangeReqOwnC_intro`).
- **Decoded** (`delRangeReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `delRangeReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbBytesNil

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.DeleteRangeRequest :=
  ⟨etcdserverpb.DeleteRangeRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*DeleteRangeRequest`'s visible fields at `dq`**, the bytes fields' slices. -/
def delRangeReqFields (l : Loc) (dq : DFrac) (s1 s2 : GoSlice) (c : DelRangeReqC) : IProp GF :=
  iprop(l.[etcdserverpb.DeleteRangeRequest, go!"Key"] ↦{dq} s1 ∗
    l.[etcdserverpb.DeleteRangeRequest, go!"RangeEnd"] ↦{dq} s2 ∗
    l.[etcdserverpb.DeleteRangeRequest, go!"PrevKv"] ↦{dq} c.prevKv)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def delRangeReqCells (l : Loc) (c : DelRangeReqC) : IProp GF :=
  iprop(∃ s1 s2 : GoSlice, delRangeReqFields l DFrac.discard s1 s2 c ∗ s1 ↦*□ c.key ∗ s2 ↦*□ c.rangeEnd)

instance delRangeReqFields_persistent (l : Loc) (s1 s2 : GoSlice) (c : DelRangeReqC) :
    Persistent (delRangeReqFields (GF := GF) l DFrac.discard s1 s2 c) := by
  unfold delRangeReqFields; infer_instance

instance delRangeReqCells_persistent (l : Loc) (c : DelRangeReqC) : Persistent (delRangeReqCells (GF := GF) l c) := by
  unfold delRangeReqCells; infer_instance

instance delRangeReqCells_timeless (l : Loc) (c : DelRangeReqC) : Timeless (delRangeReqCells (GF := GF) l c) := by
  unfold delRangeReqCells delRangeReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem delRangeReqCells_agree (l : Loc) (c1 c2 : DelRangeReqC) :
    delRangeReqCells (GF := GF) l c1 ⊢ delRangeReqCells l c2 -∗ ⌜c1.key = c2.key ∧ c1.rangeEnd = c2.rangeEnd ∧ c1.prevKv = c2.prevKv⌝ := by
  unfold delRangeReqCells delRangeReqFields
  iintro ⟨%s1, %s2, ⟨HF1, HF2, HF3⟩, HB1, HB2⟩ ⟨%s1', %s2', ⟨HF1', HF2', HF3'⟩, HB1', HB2'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HF3 HF3'
  subst h1 h2
  ihave %e1 := ownSlice_agree _ _ _ _ _ $$ HB1 HB1'
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ HB2 HB2'
  ipureintro; exact ⟨e1, e2, h3⟩

theorem delRangeReqSize_congr (c1 c2 : DelRangeReqC) (h : c1.key = c2.key ∧ c1.rangeEnd = c2.rangeEnd ∧ c1.prevKv = c2.prevKv) (hu : c1.uf = c2.uf) :
    delRangeReqSize c1 = delRangeReqSize c2 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold delRangeReqSize
  rw [h1, h2, h3, hu]

end defs

open Iris.ProofMode in
/-- **`DeleteRangeRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_delRangeReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.DeleteRangeRequest where
  cells l uf n := iprop(∃ c : DelRangeReqC, delRangeReqCells l c ∗ ⌜c.uf = uf ∧ delRangeReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := delRangeReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact delRangeReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_delRangeReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.DeleteRangeRequest l uf n =
      iprop(∃ c : DelRangeReqC, delRangeReqCells l c ∗ ⌜c.uf = uf ∧ delRangeReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*DeleteRangeRequest` holding exactly `c`** (see the file header). -/
def delRangeReqRoC (l : Loc) (c : DelRangeReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ delRangeReqCells l c ∗ pbMsg etcdserverpb.DeleteRangeRequest l c.uf ∗ ⌜ufWire delRangeReqSchema c.uf⌝)

instance delRangeReqRoC_persistent (l : Loc) (c : DelRangeReqC) : Persistent (delRangeReqRoC (GF := GF) l c) := by
  unfold delRangeReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbDelRangeReqC`'s `PbCodecOk` witness). -/
def delRangeReqFresh (l : Loc) (c : DelRangeReqC) : IProp GF :=
  pbFresh etcdserverpb.DeleteRangeRequest l c.uf (delRangeReqSize c)

instance delRangeReqFresh_persistent (l : Loc) (c : DelRangeReqC) : Persistent (delRangeReqFresh (GF := GF) l c) := by
  unfold delRangeReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `DeleteRangeRequest`'s visible fields are its carrier at its size. -/
theorem delRangeReqRoC_cells (l : Loc) (c : DelRangeReqC) :
    delRangeReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.DeleteRangeRequest l c.uf (delRangeReqSize c) := by
  rw [pbCells_delRangeReq]
  unfold delRangeReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def delRangeReqOwnV (v : etcdserverpb.DeleteRangeRequest) (c : DelRangeReqC) : IProp GF :=
  iprop((∃ d, v.Key' ↦*{d} c.key) ∗ (∃ d, v.RangeEnd' ↦*{d} c.rangeEnd) ∗ (∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.PrevKv' = c.prevKv ∧ ufWire delRangeReqSchema c.uf⌝)

/-- **An owned `*DeleteRangeRequest` holding `c`, its size cache `sc`.** -/
def delRangeReqOwnAt (l : Loc) (c : DelRangeReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.DeleteRangeRequest, l ↦ v ∗ delRangeReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*DeleteRangeRequest` holding `c` (any size cache): `PbOwned`'s `ownC`. -/
def delRangeReqOwnC (l : Loc) (c : DelRangeReqC) : IProp GF := iprop(∃ sc, delRangeReqOwnAt l c sc)

/-- **A decoded struct's `bytes` fields are `nil` when empty** (`CopyBytesOrNil`, and the zero struct's). -/
def delRangeReqNilV (v : etcdserverpb.DeleteRangeRequest) (c : DelRangeReqC) : Prop :=
  (c.key = [] → v.Key' = slice.nil) ∧ (c.rangeEnd = [] → v.RangeEnd' = slice.nil)

/-- **The decoded `*DeleteRangeRequest` holding `c`** (`PbModelC`'s `decC`): the owned object whose empty `bytes`
fields are `nil` (#37 (B), 2026-12-04). -/
def delRangeReqDecC (l : Loc) (c : DelRangeReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.DeleteRangeRequest, l ↦ v ∗ delRangeReqOwnV v c ∗ ⌜delRangeReqNilV v c⌝)

open Iris.ProofMode in
/-- **The decoded object is owned** (`PbOwnedOk`'s first law, by `pbOwned_dec_of_ent`). -/
theorem delRangeReqDecC_own (l : Loc) (c : DelRangeReqC) :
    delRangeReqDecC (GF := GF) l c ⊢ delRangeReqOwnC l c := by
  unfold delRangeReqDecC delRangeReqOwnC delRangeReqOwnAt
  iintro ⟨%v, Hl, Hv, -⟩
  iexists v.sizeCache', v
  iframe Hl Hv
  ipureintro; rfl

/-- **A frozen `*DeleteRangeRequest`'s `Key` and `RangeEnd` slices, `nil` when `c`'s are empty** (persistent; what
`delRangeReqDecC_freeze` gives with the frozen object: a decoded request's empty `bytes` fields are `nil`). -/
def delRangeReqBytesNil (l : Loc) (c : DelRangeReqC) : IProp GF :=
  iprop(∃ s1 s2 : GoSlice, l.[etcdserverpb.DeleteRangeRequest, go!"Key"] ↦□ s1 ∗
    l.[etcdserverpb.DeleteRangeRequest, go!"RangeEnd"] ↦□ s2 ∗
    ⌜(c.key = [] → s1 = slice.nil) ∧ (c.rangeEnd = [] → s2 = slice.nil)⌝)

instance delRangeReqBytesNil_persistent (l : Loc) (c : DelRangeReqC) :
    Persistent (delRangeReqBytesNil (GF := GF) l c) := by
  unfold delRangeReqBytesNil; infer_instance

/-- Any owned `*DeleteRangeRequest` (`PbOwned`'s `anyC`). -/
def delRangeReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.DeleteRangeRequest, l ↦ v)

/-- **The store of a `DeleteRangeRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def delRangeReqTree (m : DelRangeReqC) : VTree :=
  .strct etcdserverpb.DeleteRangeRequest.ty
    [(go!"Key", go.GoType.SliceType go.byte), (go!"RangeEnd", go.GoType.SliceType go.byte), (go!"PrevKv", go.bool)]
    [bytesTree go.byte m.key, bytesTree go.byte m.rangeEnd, .leaf #m.prevKv]

open Iris.ProofMode in
/-- **`DeleteRangeRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbDelRangeReqM : PbModelC GF where
  ty := etcdserverpb.DeleteRangeRequest.ty
  M := DelRangeReqC
  ro l m := iprop(∃ c, delRangeReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := delRangeReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.DeleteRangeRequest))
  dec l m := iprop(∃ c, delRangeReqOwnC l c ∗ ⌜id c = m⌝)
  C := DelRangeReqC
  roC := delRangeReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(delRangeReqSchema, c.uf)]
  size := delRangeReqSize
  tree := delRangeReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold delRangeReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := delRangeReqDecC
  decC_dec l c _ := by
    iintro H
    iexists c
    isplitl
    · iapply delRangeReqDecC_own; iexact H
    ipureintro; rfl

/-- **`DeleteRangeRequest`'s encoder**: `delRangeReqEnc`, whose `enc_ok` is the round trip with `delRangeReqEnc_length` (a
theorem: no axiom). -/
def pbDelRangeReqC : PbTypeC GF where
  data := pbDelRangeReqM
  encd := { enc := delRangeReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := delRangeReqEnc_length c
              have hs' : delRangeReqSize c < 2 ^ 63 := hs
              have h1 : c.key.length < 2 ^ 64 := by have := delRangeReqSize_key_le c; omega
              have h2 : c.rangeEnd.length < 2 ^ 64 := by have := delRangeReqSize_rangeEnd_le c; omega
              refine ⟨?_, hl⟩
              show delRangeReqDecodeC (delRangeReqEnc c) = some c
              exact delRangeReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) h1 h2 }

/-- **`DeleteRangeRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbDelRangeReqO : PbOwned (pbDelRangeReqC (GF := GF)) where
  ownC := delRangeReqOwnC
  ownCFresh l c := delRangeReqOwnAt l c (cacheStore (delRangeReqSize c))
  anyC := delRangeReqAny

@[simp] theorem pbEncC_pbDelRangeReqC (c : DelRangeReqC) : pbEncC (pbDelRangeReqC (GF := GF)) c = delRangeReqEnc c := rfl
@[simp] theorem pbDelRangeReqC_ty : (pbDelRangeReqC (GF := GF)).data.ty = etcdserverpb.DeleteRangeRequest.ty := rfl
@[simp] theorem pbDelRangeReqC_roC : (pbDelRangeReqC (GF := GF)).data.roC = delRangeReqRoC := rfl
@[simp] theorem pbDelRangeReqC_size : (pbDelRangeReqC (GF := GF)).data.size = delRangeReqSize := rfl
@[simp] theorem pbDelRangeReqC_decC (l : Loc) (c : DelRangeReqC) :
    (pbDelRangeReqC (GF := GF)).data.decC l c = delRangeReqDecC l c := rfl
@[simp] theorem pbDelRangeReqC_blank (l : Loc) :
    (pbDelRangeReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.DeleteRangeRequest)) := rfl
theorem pbDelRangeReqC_ufValid (c : DelRangeReqC) :
    (pbDelRangeReqC (GF := GF)).data.ufValid c ↔ ufWire delRangeReqSchema c.uf := by
  simp [PbModelC.ufValid, pbDelRangeReqC, pbDelRangeReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `DeleteRangeRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem delRangeReqOwnC_intro (l : Loc) (v : etcdserverpb.DeleteRangeRequest) (d1 : DFrac) (d2 : DFrac) (du : DFrac)
    (b1 : List w8) (b2 : List w8) (uf : List w8) (hu : ufWire delRangeReqSchema uf) :
    l ↦ v ∗ v.Key' ↦*{d1} b1 ∗ v.RangeEnd' ↦*{d2} b2 ∗ v.unknownFields' ↦*{du} uf ⊢
      delRangeReqOwnC (GF := GF) l
        ⟨b1, b2, v.PrevKv', uf⟩ := by
  iintro ⟨Hl, HB1, HB2, Hu⟩
  unfold delRangeReqOwnC delRangeReqOwnAt delRangeReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [HB1 HB2 Hu]
  · isplitl [HB1]
    · iexists d1; iexact HB1
    isplitl [HB2]
    · iexists d2; iexact HB2
    isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem delRangeReqOwnC_any (l : Loc) (c : DelRangeReqC) : delRangeReqOwnC (GF := GF) l c ⊢ delRangeReqAny l := by
  unfold delRangeReqOwnC delRangeReqOwnAt delRangeReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem delRangeReqOwnC_uf (l : Loc) (c : DelRangeReqC) :
    delRangeReqOwnC (GF := GF) l c ⊢ ⌜ufWire delRangeReqSchema c.uf⌝ := by
  unfold delRangeReqOwnC delRangeReqOwnAt delRangeReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, -, -, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem delRangeReqOwnAt_ownC (l : Loc) (c : DelRangeReqC) (sc : w32) :
    delRangeReqOwnAt (GF := GF) l c sc ⊢ delRangeReqOwnC l c := by
  unfold delRangeReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*DeleteRangeRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to); its `bytes` fields `nil` when empty (`bytesNilOwn`). -/
def delRangeReqDecSt (l : Loc) (c : DelRangeReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.DeleteRangeRequest,
    l ↦ v ∗ bytesNilOwn v.Key' c.key ∗ bytesNilOwn v.RangeEnd' c.rangeEnd ∗ ⌜v.PrevKv' = c.prevKv⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the decoded object** (`decC`; its unknown fields valid). -/
theorem delRangeReqDecSt_dec (l : Loc) (c : DelRangeReqC) (hu : ufWire delRangeReqSchema c.uf) :
    delRangeReqDecSt (GF := GF) l c ⊢ delRangeReqDecC l c := by
  unfold delRangeReqDecSt delRangeReqDecC delRangeReqOwnV bytesNilOwn
  iintro ⟨%v, Hl, ⟨HB1, %Hn1⟩, ⟨HB2, %Hn2⟩, %Hs, Hu, -⟩
  iexists v
  iframe Hl
  isplitl
  · isplitl [HB1]
    · iexists (DFrac.own 1); iexact HB1
    isplitl [HB2]
    · iexists (DFrac.own 1); iexact HB2
    isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; exact ⟨Hn1, Hn2⟩

open Iris.ProofMode in
theorem delRangeReqDecSt_any (l : Loc) (c : DelRangeReqC) : delRangeReqDecSt (GF := GF) l c ⊢ delRangeReqAny l := by
  unfold delRangeReqDecSt delRangeReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
