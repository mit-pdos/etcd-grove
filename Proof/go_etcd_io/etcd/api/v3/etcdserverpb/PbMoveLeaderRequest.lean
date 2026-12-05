/-
**`etcdserverpb.MoveLeaderRequest` as a protobuf message type at its wire content** (#37 S4.3 batch I, 2026-12-04; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without message fields): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbMoveLeaderReqC`, and its owned predicates `pbMoveLeaderReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbMoveLeaderReqC` and `PbOwnedOk pbMoveLeaderReqC pbMoveLeaderReqO` are proved (`PbMoveLeaderRequestCodecOk.lean`).

- **Frozen** (`moveLeaderReqRoC l c`): the visible fields `↦□` (`moveLeaderReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `moveLeaderReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`moveLeaderReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`moveLeaderReqOwnC_intro`).
- **Decoded** (`moveLeaderReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `moveLeaderReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMoveLeaderRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.MoveLeaderRequest :=
  ⟨etcdserverpb.MoveLeaderRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*MoveLeaderRequest`'s visible fields at `dq`**. -/
def moveLeaderReqFields (l : Loc) (dq : DFrac) (c : MoveLeaderReqC) : IProp GF :=
  iprop(l.[etcdserverpb.MoveLeaderRequest, go!"TargetID"] ↦{dq} c.targetID)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def moveLeaderReqCells (l : Loc) (c : MoveLeaderReqC) : IProp GF :=
  moveLeaderReqFields l DFrac.discard c

instance moveLeaderReqFields_persistent (l : Loc) (c : MoveLeaderReqC) :
    Persistent (moveLeaderReqFields (GF := GF) l DFrac.discard  c) := by
  unfold moveLeaderReqFields; infer_instance

instance moveLeaderReqCells_persistent (l : Loc) (c : MoveLeaderReqC) : Persistent (moveLeaderReqCells (GF := GF) l c) := by
  unfold moveLeaderReqCells; infer_instance

instance moveLeaderReqCells_timeless (l : Loc) (c : MoveLeaderReqC) : Timeless (moveLeaderReqCells (GF := GF) l c) := by
  unfold moveLeaderReqCells moveLeaderReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem moveLeaderReqCells_agree (l : Loc) (c1 c2 : MoveLeaderReqC) :
    moveLeaderReqCells (GF := GF) l c1 ⊢ moveLeaderReqCells l c2 -∗ ⌜c1.targetID = c2.targetID⌝ := by
  unfold moveLeaderReqCells moveLeaderReqFields
  iintro HF1 HF1'
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ipureintro; exact h1

theorem moveLeaderReqSize_congr (c1 c2 : MoveLeaderReqC) (h : c1.targetID = c2.targetID) (hu : c1.uf = c2.uf) :
    moveLeaderReqSize c1 = moveLeaderReqSize c2 := by
  have h1 := h
  unfold moveLeaderReqSize
  rw [h1, hu]

end defs

open Iris.ProofMode in
/-- **`MoveLeaderRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_moveLeaderReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.MoveLeaderRequest where
  cells l uf n := iprop(∃ c : MoveLeaderReqC, moveLeaderReqCells l c ∗ ⌜c.uf = uf ∧ moveLeaderReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := moveLeaderReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact moveLeaderReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_moveLeaderReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.MoveLeaderRequest l uf n =
      iprop(∃ c : MoveLeaderReqC, moveLeaderReqCells l c ∗ ⌜c.uf = uf ∧ moveLeaderReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*MoveLeaderRequest` holding exactly `c`** (see the file header). -/
def moveLeaderReqRoC (l : Loc) (c : MoveLeaderReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ moveLeaderReqCells l c ∗ pbMsg etcdserverpb.MoveLeaderRequest l c.uf ∗ ⌜ufWire moveLeaderReqSchema c.uf⌝)

instance moveLeaderReqRoC_persistent (l : Loc) (c : MoveLeaderReqC) : Persistent (moveLeaderReqRoC (GF := GF) l c) := by
  unfold moveLeaderReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbMoveLeaderReqC`'s `PbCodecOk` witness). -/
def moveLeaderReqFresh (l : Loc) (c : MoveLeaderReqC) : IProp GF :=
  pbFresh etcdserverpb.MoveLeaderRequest l c.uf (moveLeaderReqSize c)

instance moveLeaderReqFresh_persistent (l : Loc) (c : MoveLeaderReqC) : Persistent (moveLeaderReqFresh (GF := GF) l c) := by
  unfold moveLeaderReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `MoveLeaderRequest`'s visible fields are its carrier at its size. -/
theorem moveLeaderReqRoC_cells (l : Loc) (c : MoveLeaderReqC) :
    moveLeaderReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.MoveLeaderRequest l c.uf (moveLeaderReqSize c) := by
  rw [pbCells_moveLeaderReq]
  unfold moveLeaderReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def moveLeaderReqOwnV (v : etcdserverpb.MoveLeaderRequest) (c : MoveLeaderReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.TargetID' = c.targetID ∧ ufWire moveLeaderReqSchema c.uf⌝)

/-- **An owned `*MoveLeaderRequest` holding `c`, its size cache `sc`.** -/
def moveLeaderReqOwnAt (l : Loc) (c : MoveLeaderReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.MoveLeaderRequest, l ↦ v ∗ moveLeaderReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*MoveLeaderRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def moveLeaderReqOwnC (l : Loc) (c : MoveLeaderReqC) : IProp GF := iprop(∃ sc, moveLeaderReqOwnAt l c sc)

/-- Any owned `*MoveLeaderRequest` (`PbOwned`'s `anyC`). -/
def moveLeaderReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.MoveLeaderRequest, l ↦ v)

/-- **The store of a `MoveLeaderRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def moveLeaderReqTree (m : MoveLeaderReqC) : VTree :=
  .strct etcdserverpb.MoveLeaderRequest.ty
    [(go!"TargetID", go.uint64)]
    [.leaf #m.targetID]

open Iris.ProofMode in
/-- **`MoveLeaderRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbMoveLeaderReqM : PbModelC GF where
  ty := etcdserverpb.MoveLeaderRequest.ty
  M := MoveLeaderReqC
  ro l m := iprop(∃ c, moveLeaderReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := moveLeaderReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.MoveLeaderRequest))
  dec l m := iprop(∃ c, moveLeaderReqOwnC l c ∗ ⌜id c = m⌝)
  C := MoveLeaderReqC
  roC := moveLeaderReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(moveLeaderReqSchema, c.uf)]
  size := moveLeaderReqSize
  tree := moveLeaderReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold moveLeaderReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := moveLeaderReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`MoveLeaderRequest`'s encoder**: `moveLeaderReqEnc`, whose `enc_ok` is the round trip with `moveLeaderReqEnc_length` (a
theorem: no axiom). -/
def pbMoveLeaderReqC : PbTypeC GF where
  data := pbMoveLeaderReqM
  encd := { enc := moveLeaderReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := moveLeaderReqEnc_length c
              have hs' : moveLeaderReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show moveLeaderReqDecodeC (moveLeaderReqEnc c) = some c
              exact moveLeaderReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`MoveLeaderRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbMoveLeaderReqO : PbOwned (pbMoveLeaderReqC (GF := GF)) where
  ownC := moveLeaderReqOwnC
  ownCFresh l c := moveLeaderReqOwnAt l c (cacheStore (moveLeaderReqSize c))
  anyC := moveLeaderReqAny

@[simp] theorem pbEncC_pbMoveLeaderReqC (c : MoveLeaderReqC) : pbEncC (pbMoveLeaderReqC (GF := GF)) c = moveLeaderReqEnc c := rfl
@[simp] theorem pbMoveLeaderReqC_ty : (pbMoveLeaderReqC (GF := GF)).data.ty = etcdserverpb.MoveLeaderRequest.ty := rfl
@[simp] theorem pbMoveLeaderReqC_roC : (pbMoveLeaderReqC (GF := GF)).data.roC = moveLeaderReqRoC := rfl
@[simp] theorem pbMoveLeaderReqC_size : (pbMoveLeaderReqC (GF := GF)).data.size = moveLeaderReqSize := rfl
@[simp] theorem pbMoveLeaderReqC_decC (l : Loc) (c : MoveLeaderReqC) :
    (pbMoveLeaderReqC (GF := GF)).data.decC l c = moveLeaderReqOwnC l c := rfl
@[simp] theorem pbMoveLeaderReqC_blank (l : Loc) :
    (pbMoveLeaderReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.MoveLeaderRequest)) := rfl
theorem pbMoveLeaderReqC_ufValid (c : MoveLeaderReqC) :
    (pbMoveLeaderReqC (GF := GF)).data.ufValid c ↔ ufWire moveLeaderReqSchema c.uf := by
  simp [PbModelC.ufValid, pbMoveLeaderReqC, pbMoveLeaderReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `MoveLeaderRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem moveLeaderReqOwnC_intro (l : Loc) (v : etcdserverpb.MoveLeaderRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire moveLeaderReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      moveLeaderReqOwnC (GF := GF) l
        ⟨v.TargetID', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold moveLeaderReqOwnC moveLeaderReqOwnAt moveLeaderReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem moveLeaderReqOwnC_any (l : Loc) (c : MoveLeaderReqC) : moveLeaderReqOwnC (GF := GF) l c ⊢ moveLeaderReqAny l := by
  unfold moveLeaderReqOwnC moveLeaderReqOwnAt moveLeaderReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem moveLeaderReqOwnC_uf (l : Loc) (c : MoveLeaderReqC) :
    moveLeaderReqOwnC (GF := GF) l c ⊢ ⌜ufWire moveLeaderReqSchema c.uf⌝ := by
  unfold moveLeaderReqOwnC moveLeaderReqOwnAt moveLeaderReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem moveLeaderReqOwnAt_ownC (l : Loc) (c : MoveLeaderReqC) (sc : w32) :
    moveLeaderReqOwnAt (GF := GF) l c sc ⊢ moveLeaderReqOwnC l c := by
  unfold moveLeaderReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*MoveLeaderRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def moveLeaderReqDecSt (l : Loc) (c : MoveLeaderReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.MoveLeaderRequest,
    l ↦ v ∗ ⌜v.TargetID' = c.targetID⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem moveLeaderReqDecSt_own (l : Loc) (c : MoveLeaderReqC) (hu : ufWire moveLeaderReqSchema c.uf) :
    moveLeaderReqDecSt (GF := GF) l c ⊢ moveLeaderReqOwnC l c := by
  unfold moveLeaderReqDecSt moveLeaderReqOwnC moveLeaderReqOwnAt moveLeaderReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem moveLeaderReqDecSt_any (l : Loc) (c : MoveLeaderReqC) : moveLeaderReqDecSt (GF := GF) l c ⊢ moveLeaderReqAny l := by
  unfold moveLeaderReqDecSt moveLeaderReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
