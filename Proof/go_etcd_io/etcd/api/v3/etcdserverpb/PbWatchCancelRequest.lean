/-
**`etcdserverpb.WatchCancelRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without message fields): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbWatchCancelReqC`, and its owned predicates `pbWatchCancelReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbWatchCancelReqC` and `PbOwnedOk pbWatchCancelReqC pbWatchCancelReqO` are proved (`PbWatchCancelRequestCodecOk.lean`).

- **Frozen** (`watchCancelReqRoC l c`): the visible fields `↦□` (`watchCancelReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `watchCancelReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`watchCancelReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`watchCancelReqOwnC_intro`).
- **Decoded** (`watchCancelReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `watchCancelReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchCancelRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.WatchCancelRequest :=
  ⟨etcdserverpb.WatchCancelRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*WatchCancelRequest`'s visible fields at `dq`**. -/
def watchCancelReqFields (l : Loc) (dq : DFrac) (c : WatchCancelReqC) : IProp GF :=
  iprop(l.[etcdserverpb.WatchCancelRequest, go!"WatchId"] ↦{dq} c.watchId)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def watchCancelReqCells (l : Loc) (c : WatchCancelReqC) : IProp GF :=
  watchCancelReqFields l DFrac.discard c

instance watchCancelReqFields_persistent (l : Loc) (c : WatchCancelReqC) :
    Persistent (watchCancelReqFields (GF := GF) l DFrac.discard  c) := by
  unfold watchCancelReqFields; infer_instance

instance watchCancelReqCells_persistent (l : Loc) (c : WatchCancelReqC) : Persistent (watchCancelReqCells (GF := GF) l c) := by
  unfold watchCancelReqCells; infer_instance

instance watchCancelReqCells_timeless (l : Loc) (c : WatchCancelReqC) : Timeless (watchCancelReqCells (GF := GF) l c) := by
  unfold watchCancelReqCells watchCancelReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem watchCancelReqCells_agree (l : Loc) (c1 c2 : WatchCancelReqC) :
    watchCancelReqCells (GF := GF) l c1 ⊢ watchCancelReqCells l c2 -∗ ⌜c1.watchId = c2.watchId⌝ := by
  unfold watchCancelReqCells watchCancelReqFields
  iintro HF1 HF1'
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ipureintro; exact h1

theorem watchCancelReqSize_congr (c1 c2 : WatchCancelReqC) (h : c1.watchId = c2.watchId) (hu : c1.uf = c2.uf) :
    watchCancelReqSize c1 = watchCancelReqSize c2 := by
  have h1 := h
  unfold watchCancelReqSize
  rw [h1, hu]

end defs

open Iris.ProofMode in
/-- **`WatchCancelRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_watchCancelReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.WatchCancelRequest where
  cells l uf n := iprop(∃ c : WatchCancelReqC, watchCancelReqCells l c ∗ ⌜c.uf = uf ∧ watchCancelReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := watchCancelReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact watchCancelReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_watchCancelReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.WatchCancelRequest l uf n =
      iprop(∃ c : WatchCancelReqC, watchCancelReqCells l c ∗ ⌜c.uf = uf ∧ watchCancelReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*WatchCancelRequest` holding exactly `c`** (see the file header). -/
def watchCancelReqRoC (l : Loc) (c : WatchCancelReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ watchCancelReqCells l c ∗ pbMsg etcdserverpb.WatchCancelRequest l c.uf ∗ ⌜ufWire watchCancelReqSchema c.uf⌝)

instance watchCancelReqRoC_persistent (l : Loc) (c : WatchCancelReqC) : Persistent (watchCancelReqRoC (GF := GF) l c) := by
  unfold watchCancelReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbWatchCancelReqC`'s `PbCodecOk` witness). -/
def watchCancelReqFresh (l : Loc) (c : WatchCancelReqC) : IProp GF :=
  pbFresh etcdserverpb.WatchCancelRequest l c.uf (watchCancelReqSize c)

instance watchCancelReqFresh_persistent (l : Loc) (c : WatchCancelReqC) : Persistent (watchCancelReqFresh (GF := GF) l c) := by
  unfold watchCancelReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `WatchCancelRequest`'s visible fields are its carrier at its size. -/
theorem watchCancelReqRoC_cells (l : Loc) (c : WatchCancelReqC) :
    watchCancelReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.WatchCancelRequest l c.uf (watchCancelReqSize c) := by
  rw [pbCells_watchCancelReq]
  unfold watchCancelReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def watchCancelReqOwnV (v : etcdserverpb.WatchCancelRequest) (c : WatchCancelReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.WatchId' = c.watchId ∧ ufWire watchCancelReqSchema c.uf⌝)

/-- **An owned `*WatchCancelRequest` holding `c`, its size cache `sc`.** -/
def watchCancelReqOwnAt (l : Loc) (c : WatchCancelReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.WatchCancelRequest, l ↦ v ∗ watchCancelReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*WatchCancelRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def watchCancelReqOwnC (l : Loc) (c : WatchCancelReqC) : IProp GF := iprop(∃ sc, watchCancelReqOwnAt l c sc)

/-- Any owned `*WatchCancelRequest` (`PbOwned`'s `anyC`). -/
def watchCancelReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.WatchCancelRequest, l ↦ v)

/-- **The store of a `WatchCancelRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def watchCancelReqTree (m : WatchCancelReqC) : VTree :=
  .strct etcdserverpb.WatchCancelRequest.ty
    [(go!"WatchId", go.int64)]
    [.leaf #m.watchId]

open Iris.ProofMode in
/-- **`WatchCancelRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbWatchCancelReqM : PbModelC GF where
  ty := etcdserverpb.WatchCancelRequest.ty
  M := WatchCancelReqC
  ro l m := iprop(∃ c, watchCancelReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := watchCancelReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.WatchCancelRequest))
  dec l m := iprop(∃ c, watchCancelReqOwnC l c ∗ ⌜id c = m⌝)
  C := WatchCancelReqC
  roC := watchCancelReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(watchCancelReqSchema, c.uf)]
  size := watchCancelReqSize
  tree := watchCancelReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold watchCancelReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := watchCancelReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`WatchCancelRequest`'s encoder**: `watchCancelReqEnc`, whose `enc_ok` is the round trip with `watchCancelReqEnc_length` (a
theorem: no axiom). -/
def pbWatchCancelReqC : PbTypeC GF where
  data := pbWatchCancelReqM
  encd := { enc := watchCancelReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := watchCancelReqEnc_length c
              have hs' : watchCancelReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show watchCancelReqDecodeC (watchCancelReqEnc c) = some c
              exact watchCancelReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`WatchCancelRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbWatchCancelReqO : PbOwned (pbWatchCancelReqC (GF := GF)) where
  ownC := watchCancelReqOwnC
  ownCFresh l c := watchCancelReqOwnAt l c (cacheStore (watchCancelReqSize c))
  anyC := watchCancelReqAny

@[simp] theorem pbEncC_pbWatchCancelReqC (c : WatchCancelReqC) : pbEncC (pbWatchCancelReqC (GF := GF)) c = watchCancelReqEnc c := rfl
@[simp] theorem pbWatchCancelReqC_ty : (pbWatchCancelReqC (GF := GF)).data.ty = etcdserverpb.WatchCancelRequest.ty := rfl
@[simp] theorem pbWatchCancelReqC_roC : (pbWatchCancelReqC (GF := GF)).data.roC = watchCancelReqRoC := rfl
@[simp] theorem pbWatchCancelReqC_size : (pbWatchCancelReqC (GF := GF)).data.size = watchCancelReqSize := rfl
@[simp] theorem pbWatchCancelReqC_decC (l : Loc) (c : WatchCancelReqC) :
    (pbWatchCancelReqC (GF := GF)).data.decC l c = watchCancelReqOwnC l c := rfl
@[simp] theorem pbWatchCancelReqC_blank (l : Loc) :
    (pbWatchCancelReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.WatchCancelRequest)) := rfl
theorem pbWatchCancelReqC_ufValid (c : WatchCancelReqC) :
    (pbWatchCancelReqC (GF := GF)).data.ufValid c ↔ ufWire watchCancelReqSchema c.uf := by
  simp [PbModelC.ufValid, pbWatchCancelReqC, pbWatchCancelReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `WatchCancelRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem watchCancelReqOwnC_intro (l : Loc) (v : etcdserverpb.WatchCancelRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire watchCancelReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      watchCancelReqOwnC (GF := GF) l
        ⟨v.WatchId', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold watchCancelReqOwnC watchCancelReqOwnAt watchCancelReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem watchCancelReqOwnC_any (l : Loc) (c : WatchCancelReqC) : watchCancelReqOwnC (GF := GF) l c ⊢ watchCancelReqAny l := by
  unfold watchCancelReqOwnC watchCancelReqOwnAt watchCancelReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem watchCancelReqOwnC_uf (l : Loc) (c : WatchCancelReqC) :
    watchCancelReqOwnC (GF := GF) l c ⊢ ⌜ufWire watchCancelReqSchema c.uf⌝ := by
  unfold watchCancelReqOwnC watchCancelReqOwnAt watchCancelReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem watchCancelReqOwnAt_ownC (l : Loc) (c : WatchCancelReqC) (sc : w32) :
    watchCancelReqOwnAt (GF := GF) l c sc ⊢ watchCancelReqOwnC l c := by
  unfold watchCancelReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*WatchCancelRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def watchCancelReqDecSt (l : Loc) (c : WatchCancelReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.WatchCancelRequest,
    l ↦ v ∗ ⌜v.WatchId' = c.watchId⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem watchCancelReqDecSt_own (l : Loc) (c : WatchCancelReqC) (hu : ufWire watchCancelReqSchema c.uf) :
    watchCancelReqDecSt (GF := GF) l c ⊢ watchCancelReqOwnC l c := by
  unfold watchCancelReqDecSt watchCancelReqOwnC watchCancelReqOwnAt watchCancelReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem watchCancelReqDecSt_any (l : Loc) (c : WatchCancelReqC) : watchCancelReqDecSt (GF := GF) l c ⊢ watchCancelReqAny l := by
  unfold watchCancelReqDecSt watchCancelReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
