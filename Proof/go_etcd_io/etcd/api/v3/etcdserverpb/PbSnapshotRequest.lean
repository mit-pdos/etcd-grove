/-
**`etcdserverpb.SnapshotRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without fields: `LeaseKeepAliveRequest`'s files
without its `ID`, the visible fields `True`): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbSnapshotReqC`, and its owned predicates `pbSnapshotReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbSnapshotReqC` and `PbOwnedOk pbSnapshotReqC pbSnapshotReqO` are proved (`PbSnapshotRequestCodecOk.lean`).

- **Frozen** (`snapshotReqRoC l c`): the visible fields `↦□` (`snapshotReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `snapshotReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`snapshotReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`snapshotReqOwnC_intro`).
- **Decoded** (`snapshotReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `snapshotReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSnapshotRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.SnapshotRequest :=
  ⟨etcdserverpb.SnapshotRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*SnapshotRequest`'s visible fields at `dq`**: none. -/
def snapshotReqFields (_l : Loc) (_dq : DFrac) (_c : SnapshotReqC) : IProp GF :=
  iprop(True)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def snapshotReqCells (l : Loc) (c : SnapshotReqC) : IProp GF :=
  snapshotReqFields l DFrac.discard c

instance snapshotReqFields_persistent (l : Loc) (c : SnapshotReqC) :
    Persistent (snapshotReqFields (GF := GF) l DFrac.discard  c) := by
  unfold snapshotReqFields; infer_instance

instance snapshotReqCells_persistent (l : Loc) (c : SnapshotReqC) : Persistent (snapshotReqCells (GF := GF) l c) := by
  unfold snapshotReqCells; infer_instance

instance snapshotReqCells_timeless (l : Loc) (c : SnapshotReqC) : Timeless (snapshotReqCells (GF := GF) l c) := by
  unfold snapshotReqCells snapshotReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem snapshotReqCells_agree (l : Loc) (c1 c2 : SnapshotReqC) :
    snapshotReqCells (GF := GF) l c1 ⊢ snapshotReqCells l c2 -∗ ⌜True⌝ := by
  iintro _ _
  ipureintro; trivial

theorem snapshotReqSize_congr (c1 c2 : SnapshotReqC) (_h : True) (hu : c1.uf = c2.uf) :
    snapshotReqSize c1 = snapshotReqSize c2 := by
  unfold snapshotReqSize
  rw [hu]

end defs

open Iris.ProofMode in
/-- **`SnapshotRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_snapshotReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.SnapshotRequest where
  cells l uf n := iprop(∃ c : SnapshotReqC, snapshotReqCells l c ∗ ⌜c.uf = uf ∧ snapshotReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := snapshotReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact snapshotReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_snapshotReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.SnapshotRequest l uf n =
      iprop(∃ c : SnapshotReqC, snapshotReqCells l c ∗ ⌜c.uf = uf ∧ snapshotReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*SnapshotRequest` holding exactly `c`** (see the file header). -/
def snapshotReqRoC (l : Loc) (c : SnapshotReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ snapshotReqCells l c ∗ pbMsg etcdserverpb.SnapshotRequest l c.uf ∗ ⌜ufWire snapshotReqSchema c.uf⌝)

instance snapshotReqRoC_persistent (l : Loc) (c : SnapshotReqC) : Persistent (snapshotReqRoC (GF := GF) l c) := by
  unfold snapshotReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbSnapshotReqC`'s `PbCodecOk` witness). -/
def snapshotReqFresh (l : Loc) (c : SnapshotReqC) : IProp GF :=
  pbFresh etcdserverpb.SnapshotRequest l c.uf (snapshotReqSize c)

instance snapshotReqFresh_persistent (l : Loc) (c : SnapshotReqC) : Persistent (snapshotReqFresh (GF := GF) l c) := by
  unfold snapshotReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `SnapshotRequest`'s visible fields are its carrier at its size. -/
theorem snapshotReqRoC_cells (l : Loc) (c : SnapshotReqC) :
    snapshotReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.SnapshotRequest l c.uf (snapshotReqSize c) := by
  rw [pbCells_snapshotReq]
  unfold snapshotReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def snapshotReqOwnV (v : etcdserverpb.SnapshotRequest) (c : SnapshotReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜ufWire snapshotReqSchema c.uf⌝)

/-- **An owned `*SnapshotRequest` holding `c`, its size cache `sc`.** -/
def snapshotReqOwnAt (l : Loc) (c : SnapshotReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.SnapshotRequest, l ↦ v ∗ snapshotReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*SnapshotRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def snapshotReqOwnC (l : Loc) (c : SnapshotReqC) : IProp GF := iprop(∃ sc, snapshotReqOwnAt l c sc)

/-- Any owned `*SnapshotRequest` (`PbOwned`'s `anyC`). -/
def snapshotReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.SnapshotRequest, l ↦ v)

/-- **The store of a `SnapshotRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def snapshotReqTree (m : SnapshotReqC) : VTree :=
  .strct etcdserverpb.SnapshotRequest.ty
    []
    []

open Iris.ProofMode in
/-- **`SnapshotRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbSnapshotReqM : PbModelC GF where
  ty := etcdserverpb.SnapshotRequest.ty
  M := SnapshotReqC
  ro l m := iprop(∃ c, snapshotReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := snapshotReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.SnapshotRequest))
  dec l m := iprop(∃ c, snapshotReqOwnC l c ∗ ⌜id c = m⌝)
  C := SnapshotReqC
  roC := snapshotReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(snapshotReqSchema, c.uf)]
  size := snapshotReqSize
  tree := snapshotReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold snapshotReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := snapshotReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`SnapshotRequest`'s encoder**: `snapshotReqEnc`, whose `enc_ok` is the round trip with `snapshotReqEnc_length` (a
theorem: no axiom). -/
def pbSnapshotReqC : PbTypeC GF where
  data := pbSnapshotReqM
  encd := { enc := snapshotReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := snapshotReqEnc_length c
              have hs' : snapshotReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show snapshotReqDecodeC (snapshotReqEnc c) = some c
              exact snapshotReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`SnapshotRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbSnapshotReqO : PbOwned (pbSnapshotReqC (GF := GF)) where
  ownC := snapshotReqOwnC
  ownCFresh l c := snapshotReqOwnAt l c (cacheStore (snapshotReqSize c))
  anyC := snapshotReqAny

@[simp] theorem pbEncC_pbSnapshotReqC (c : SnapshotReqC) : pbEncC (pbSnapshotReqC (GF := GF)) c = snapshotReqEnc c := rfl
@[simp] theorem pbSnapshotReqC_ty : (pbSnapshotReqC (GF := GF)).data.ty = etcdserverpb.SnapshotRequest.ty := rfl
@[simp] theorem pbSnapshotReqC_roC : (pbSnapshotReqC (GF := GF)).data.roC = snapshotReqRoC := rfl
@[simp] theorem pbSnapshotReqC_size : (pbSnapshotReqC (GF := GF)).data.size = snapshotReqSize := rfl
@[simp] theorem pbSnapshotReqC_decC (l : Loc) (c : SnapshotReqC) :
    (pbSnapshotReqC (GF := GF)).data.decC l c = snapshotReqOwnC l c := rfl
@[simp] theorem pbSnapshotReqC_blank (l : Loc) :
    (pbSnapshotReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.SnapshotRequest)) := rfl
theorem pbSnapshotReqC_ufValid (c : SnapshotReqC) :
    (pbSnapshotReqC (GF := GF)).data.ufValid c ↔ ufWire snapshotReqSchema c.uf := by
  simp [PbModelC.ufValid, pbSnapshotReqC, pbSnapshotReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `SnapshotRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem snapshotReqOwnC_intro (l : Loc) (v : etcdserverpb.SnapshotRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire snapshotReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      snapshotReqOwnC (GF := GF) l
        ⟨uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold snapshotReqOwnC snapshotReqOwnAt snapshotReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem snapshotReqOwnC_any (l : Loc) (c : SnapshotReqC) : snapshotReqOwnC (GF := GF) l c ⊢ snapshotReqAny l := by
  unfold snapshotReqOwnC snapshotReqOwnAt snapshotReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem snapshotReqOwnC_uf (l : Loc) (c : SnapshotReqC) :
    snapshotReqOwnC (GF := GF) l c ⊢ ⌜ufWire snapshotReqSchema c.uf⌝ := by
  unfold snapshotReqOwnC snapshotReqOwnAt snapshotReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H

open Iris.ProofMode in
theorem snapshotReqOwnAt_ownC (l : Loc) (c : SnapshotReqC) (sc : w32) :
    snapshotReqOwnAt (GF := GF) l c sc ⊢ snapshotReqOwnC l c := by
  unfold snapshotReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*SnapshotRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def snapshotReqDecSt (l : Loc) (c : SnapshotReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.SnapshotRequest,
    l ↦ v ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem snapshotReqDecSt_own (l : Loc) (c : SnapshotReqC) (hu : ufWire snapshotReqSchema c.uf) :
    snapshotReqDecSt (GF := GF) l c ⊢ snapshotReqOwnC l c := by
  unfold snapshotReqDecSt snapshotReqOwnC snapshotReqOwnAt snapshotReqOwnV
  iintro ⟨%v, Hl, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem snapshotReqDecSt_any (l : Loc) (c : SnapshotReqC) : snapshotReqDecSt (GF := GF) l c ⊢ snapshotReqAny l := by
  unfold snapshotReqDecSt snapshotReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
