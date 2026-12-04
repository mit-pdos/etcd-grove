/-
**`etcdserverpb.CompactionRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without message fields): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbCompactReqC`, and its owned predicates `pbCompactReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbCompactReqC` and `PbOwnedOk pbCompactReqC pbCompactReqO` are proved (`PbCompactionRequestCodecOk.lean`).

- **Frozen** (`compactReqRoC l c`): the visible fields `↦□` (`compactReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `compactReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`compactReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`compactReqOwnC_intro`).
- **Decoded** (`compactReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `compactReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompactionRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.CompactionRequest :=
  ⟨etcdserverpb.CompactionRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*CompactionRequest`'s visible fields at `dq`**. -/
def compactReqFields (l : Loc) (dq : DFrac) (c : CompactReqC) : IProp GF :=
  iprop(l.[etcdserverpb.CompactionRequest, go!"Revision"] ↦{dq} c.revision ∗
    l.[etcdserverpb.CompactionRequest, go!"Physical"] ↦{dq} c.physical)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def compactReqCells (l : Loc) (c : CompactReqC) : IProp GF :=
  compactReqFields l DFrac.discard c

instance compactReqFields_persistent (l : Loc) (c : CompactReqC) :
    Persistent (compactReqFields (GF := GF) l DFrac.discard  c) := by
  unfold compactReqFields; infer_instance

instance compactReqCells_persistent (l : Loc) (c : CompactReqC) : Persistent (compactReqCells (GF := GF) l c) := by
  unfold compactReqCells; infer_instance

instance compactReqCells_timeless (l : Loc) (c : CompactReqC) : Timeless (compactReqCells (GF := GF) l c) := by
  unfold compactReqCells compactReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem compactReqCells_agree (l : Loc) (c1 c2 : CompactReqC) :
    compactReqCells (GF := GF) l c1 ⊢ compactReqCells l c2 -∗ ⌜c1.revision = c2.revision ∧ c1.physical = c2.physical⌝ := by
  unfold compactReqCells compactReqFields
  iintro ⟨HF1, HF2⟩ ⟨HF1', HF2'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ipureintro; exact ⟨h1, h2⟩

theorem compactReqSize_congr (c1 c2 : CompactReqC) (h : c1.revision = c2.revision ∧ c1.physical = c2.physical) (hu : c1.uf = c2.uf) :
    compactReqSize c1 = compactReqSize c2 := by
  obtain ⟨h1, h2⟩ := h
  unfold compactReqSize
  rw [h1, h2, hu]

end defs

open Iris.ProofMode in
/-- **`CompactionRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_compactReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.CompactionRequest where
  cells l uf n := iprop(∃ c : CompactReqC, compactReqCells l c ∗ ⌜c.uf = uf ∧ compactReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := compactReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact compactReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_compactReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.CompactionRequest l uf n =
      iprop(∃ c : CompactReqC, compactReqCells l c ∗ ⌜c.uf = uf ∧ compactReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*CompactionRequest` holding exactly `c`** (see the file header). -/
def compactReqRoC (l : Loc) (c : CompactReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ compactReqCells l c ∗ pbMsg etcdserverpb.CompactionRequest l c.uf ∗ ⌜ufWire compactReqSchema c.uf⌝)

instance compactReqRoC_persistent (l : Loc) (c : CompactReqC) : Persistent (compactReqRoC (GF := GF) l c) := by
  unfold compactReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbCompactReqC`'s `PbCodecOk` witness). -/
def compactReqFresh (l : Loc) (c : CompactReqC) : IProp GF :=
  pbFresh etcdserverpb.CompactionRequest l c.uf (compactReqSize c)

instance compactReqFresh_persistent (l : Loc) (c : CompactReqC) : Persistent (compactReqFresh (GF := GF) l c) := by
  unfold compactReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `CompactionRequest`'s visible fields are its carrier at its size. -/
theorem compactReqRoC_cells (l : Loc) (c : CompactReqC) :
    compactReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.CompactionRequest l c.uf (compactReqSize c) := by
  rw [pbCells_compactReq]
  unfold compactReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def compactReqOwnV (v : etcdserverpb.CompactionRequest) (c : CompactReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Revision' = c.revision ∧ v.Physical' = c.physical ∧ ufWire compactReqSchema c.uf⌝)

/-- **An owned `*CompactionRequest` holding `c`, its size cache `sc`.** -/
def compactReqOwnAt (l : Loc) (c : CompactReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.CompactionRequest, l ↦ v ∗ compactReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*CompactionRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def compactReqOwnC (l : Loc) (c : CompactReqC) : IProp GF := iprop(∃ sc, compactReqOwnAt l c sc)

/-- Any owned `*CompactionRequest` (`PbOwned`'s `anyC`). -/
def compactReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.CompactionRequest, l ↦ v)

/-- **The store of a `CompactionRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def compactReqTree (m : CompactReqC) : VTree :=
  .strct etcdserverpb.CompactionRequest.ty
    [(go!"Revision", go.int64), (go!"Physical", go.bool)]
    [.leaf #m.revision, .leaf #m.physical]

open Iris.ProofMode in
/-- **`CompactionRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbCompactReqM : PbModelC GF where
  ty := etcdserverpb.CompactionRequest.ty
  M := CompactReqC
  ro l m := iprop(∃ c, compactReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := compactReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.CompactionRequest))
  dec l m := iprop(∃ c, compactReqOwnC l c ∗ ⌜id c = m⌝)
  C := CompactReqC
  roC := compactReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(compactReqSchema, c.uf)]
  size := compactReqSize
  tree := compactReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold compactReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := compactReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`CompactionRequest`'s encoder**: `compactReqEnc`, whose `enc_ok` is the round trip with `compactReqEnc_length` (a
theorem: no axiom). -/
def pbCompactReqC : PbTypeC GF where
  data := pbCompactReqM
  encd := { enc := compactReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := compactReqEnc_length c
              have hs' : compactReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show compactReqDecodeC (compactReqEnc c) = some c
              exact compactReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`CompactionRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbCompactReqO : PbOwned (pbCompactReqC (GF := GF)) where
  ownC := compactReqOwnC
  ownCFresh l c := compactReqOwnAt l c (cacheStore (compactReqSize c))
  anyC := compactReqAny

@[simp] theorem pbEncC_pbCompactReqC (c : CompactReqC) : pbEncC (pbCompactReqC (GF := GF)) c = compactReqEnc c := rfl
@[simp] theorem pbCompactReqC_ty : (pbCompactReqC (GF := GF)).data.ty = etcdserverpb.CompactionRequest.ty := rfl
@[simp] theorem pbCompactReqC_roC : (pbCompactReqC (GF := GF)).data.roC = compactReqRoC := rfl
@[simp] theorem pbCompactReqC_size : (pbCompactReqC (GF := GF)).data.size = compactReqSize := rfl
@[simp] theorem pbCompactReqC_decC (l : Loc) (c : CompactReqC) :
    (pbCompactReqC (GF := GF)).data.decC l c = compactReqOwnC l c := rfl
@[simp] theorem pbCompactReqC_blank (l : Loc) :
    (pbCompactReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.CompactionRequest)) := rfl
theorem pbCompactReqC_ufValid (c : CompactReqC) :
    (pbCompactReqC (GF := GF)).data.ufValid c ↔ ufWire compactReqSchema c.uf := by
  simp [PbModelC.ufValid, pbCompactReqC, pbCompactReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `CompactionRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem compactReqOwnC_intro (l : Loc) (v : etcdserverpb.CompactionRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire compactReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      compactReqOwnC (GF := GF) l
        ⟨v.Revision', v.Physical', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold compactReqOwnC compactReqOwnAt compactReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem compactReqOwnC_any (l : Loc) (c : CompactReqC) : compactReqOwnC (GF := GF) l c ⊢ compactReqAny l := by
  unfold compactReqOwnC compactReqOwnAt compactReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem compactReqOwnC_uf (l : Loc) (c : CompactReqC) :
    compactReqOwnC (GF := GF) l c ⊢ ⌜ufWire compactReqSchema c.uf⌝ := by
  unfold compactReqOwnC compactReqOwnAt compactReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2.2

open Iris.ProofMode in
theorem compactReqOwnAt_ownC (l : Loc) (c : CompactReqC) (sc : w32) :
    compactReqOwnAt (GF := GF) l c sc ⊢ compactReqOwnC l c := by
  unfold compactReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*CompactionRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def compactReqDecSt (l : Loc) (c : CompactReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.CompactionRequest,
    l ↦ v ∗ ⌜v.Revision' = c.revision ∧ v.Physical' = c.physical⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem compactReqDecSt_own (l : Loc) (c : CompactReqC) (hu : ufWire compactReqSchema c.uf) :
    compactReqDecSt (GF := GF) l c ⊢ compactReqOwnC l c := by
  unfold compactReqDecSt compactReqOwnC compactReqOwnAt compactReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs.1, Hs.2, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem compactReqDecSt_any (l : Loc) (c : CompactReqC) : compactReqDecSt (GF := GF) l c ⊢ compactReqAny l := by
  unfold compactReqDecSt compactReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
