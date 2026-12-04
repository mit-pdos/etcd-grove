/-
**`etcdserverpb.MemberRemoveRequest` as a protobuf message type at its wire content** (#37 S4.3 batch H, 2026-12-04; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without message fields): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbMemberRemoveReqC`, and its owned predicates `pbMemberRemoveReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbMemberRemoveReqC` and `PbOwnedOk pbMemberRemoveReqC pbMemberRemoveReqO` are proved (`PbMemberRemoveRequestCodecOk.lean`).

- **Frozen** (`memberRemoveReqRoC l c`): the visible fields `↦□` (`memberRemoveReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `memberRemoveReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`memberRemoveReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`memberRemoveReqOwnC_intro`).
- **Decoded** (`memberRemoveReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `memberRemoveReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberRemoveRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.MemberRemoveRequest :=
  ⟨etcdserverpb.MemberRemoveRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*MemberRemoveRequest`'s visible fields at `dq`**. -/
def memberRemoveReqFields (l : Loc) (dq : DFrac) (c : MemberRemoveReqC) : IProp GF :=
  iprop(l.[etcdserverpb.MemberRemoveRequest, go!"ID"] ↦{dq} c.id)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def memberRemoveReqCells (l : Loc) (c : MemberRemoveReqC) : IProp GF :=
  memberRemoveReqFields l DFrac.discard c

instance memberRemoveReqFields_persistent (l : Loc) (c : MemberRemoveReqC) :
    Persistent (memberRemoveReqFields (GF := GF) l DFrac.discard  c) := by
  unfold memberRemoveReqFields; infer_instance

instance memberRemoveReqCells_persistent (l : Loc) (c : MemberRemoveReqC) : Persistent (memberRemoveReqCells (GF := GF) l c) := by
  unfold memberRemoveReqCells; infer_instance

instance memberRemoveReqCells_timeless (l : Loc) (c : MemberRemoveReqC) : Timeless (memberRemoveReqCells (GF := GF) l c) := by
  unfold memberRemoveReqCells memberRemoveReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem memberRemoveReqCells_agree (l : Loc) (c1 c2 : MemberRemoveReqC) :
    memberRemoveReqCells (GF := GF) l c1 ⊢ memberRemoveReqCells l c2 -∗ ⌜c1.id = c2.id⌝ := by
  unfold memberRemoveReqCells memberRemoveReqFields
  iintro HF1 HF1'
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ipureintro; exact h1

theorem memberRemoveReqSize_congr (c1 c2 : MemberRemoveReqC) (h : c1.id = c2.id) (hu : c1.uf = c2.uf) :
    memberRemoveReqSize c1 = memberRemoveReqSize c2 := by
  have h1 := h
  unfold memberRemoveReqSize
  rw [h1, hu]

end defs

open Iris.ProofMode in
/-- **`MemberRemoveRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_memberRemoveReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.MemberRemoveRequest where
  cells l uf n := iprop(∃ c : MemberRemoveReqC, memberRemoveReqCells l c ∗ ⌜c.uf = uf ∧ memberRemoveReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := memberRemoveReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact memberRemoveReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_memberRemoveReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.MemberRemoveRequest l uf n =
      iprop(∃ c : MemberRemoveReqC, memberRemoveReqCells l c ∗ ⌜c.uf = uf ∧ memberRemoveReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*MemberRemoveRequest` holding exactly `c`** (see the file header). -/
def memberRemoveReqRoC (l : Loc) (c : MemberRemoveReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ memberRemoveReqCells l c ∗ pbMsg etcdserverpb.MemberRemoveRequest l c.uf ∗ ⌜ufWire memberRemoveReqSchema c.uf⌝)

instance memberRemoveReqRoC_persistent (l : Loc) (c : MemberRemoveReqC) : Persistent (memberRemoveReqRoC (GF := GF) l c) := by
  unfold memberRemoveReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbMemberRemoveReqC`'s `PbCodecOk` witness). -/
def memberRemoveReqFresh (l : Loc) (c : MemberRemoveReqC) : IProp GF :=
  pbFresh etcdserverpb.MemberRemoveRequest l c.uf (memberRemoveReqSize c)

instance memberRemoveReqFresh_persistent (l : Loc) (c : MemberRemoveReqC) : Persistent (memberRemoveReqFresh (GF := GF) l c) := by
  unfold memberRemoveReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `MemberRemoveRequest`'s visible fields are its carrier at its size. -/
theorem memberRemoveReqRoC_cells (l : Loc) (c : MemberRemoveReqC) :
    memberRemoveReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.MemberRemoveRequest l c.uf (memberRemoveReqSize c) := by
  rw [pbCells_memberRemoveReq]
  unfold memberRemoveReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def memberRemoveReqOwnV (v : etcdserverpb.MemberRemoveRequest) (c : MemberRemoveReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.ID' = c.id ∧ ufWire memberRemoveReqSchema c.uf⌝)

/-- **An owned `*MemberRemoveRequest` holding `c`, its size cache `sc`.** -/
def memberRemoveReqOwnAt (l : Loc) (c : MemberRemoveReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.MemberRemoveRequest, l ↦ v ∗ memberRemoveReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*MemberRemoveRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def memberRemoveReqOwnC (l : Loc) (c : MemberRemoveReqC) : IProp GF := iprop(∃ sc, memberRemoveReqOwnAt l c sc)

/-- Any owned `*MemberRemoveRequest` (`PbOwned`'s `anyC`). -/
def memberRemoveReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.MemberRemoveRequest, l ↦ v)

/-- **The store of a `MemberRemoveRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def memberRemoveReqTree (m : MemberRemoveReqC) : VTree :=
  .strct etcdserverpb.MemberRemoveRequest.ty
    [(go!"ID", go.uint64)]
    [.leaf #m.id]

open Iris.ProofMode in
/-- **`MemberRemoveRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbMemberRemoveReqM : PbModelC GF where
  ty := etcdserverpb.MemberRemoveRequest.ty
  M := MemberRemoveReqC
  ro l m := iprop(∃ c, memberRemoveReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := memberRemoveReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.MemberRemoveRequest))
  dec l m := iprop(∃ c, memberRemoveReqOwnC l c ∗ ⌜id c = m⌝)
  C := MemberRemoveReqC
  roC := memberRemoveReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(memberRemoveReqSchema, c.uf)]
  size := memberRemoveReqSize
  tree := memberRemoveReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold memberRemoveReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := memberRemoveReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`MemberRemoveRequest`'s encoder**: `memberRemoveReqEnc`, whose `enc_ok` is the round trip with `memberRemoveReqEnc_length` (a
theorem: no axiom). -/
def pbMemberRemoveReqC : PbTypeC GF where
  data := pbMemberRemoveReqM
  encd := { enc := memberRemoveReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := memberRemoveReqEnc_length c
              have hs' : memberRemoveReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show memberRemoveReqDecodeC (memberRemoveReqEnc c) = some c
              exact memberRemoveReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`MemberRemoveRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbMemberRemoveReqO : PbOwned (pbMemberRemoveReqC (GF := GF)) where
  ownC := memberRemoveReqOwnC
  ownCFresh l c := memberRemoveReqOwnAt l c (cacheStore (memberRemoveReqSize c))
  anyC := memberRemoveReqAny

@[simp] theorem pbEncC_pbMemberRemoveReqC (c : MemberRemoveReqC) : pbEncC (pbMemberRemoveReqC (GF := GF)) c = memberRemoveReqEnc c := rfl
@[simp] theorem pbMemberRemoveReqC_ty : (pbMemberRemoveReqC (GF := GF)).data.ty = etcdserverpb.MemberRemoveRequest.ty := rfl
@[simp] theorem pbMemberRemoveReqC_roC : (pbMemberRemoveReqC (GF := GF)).data.roC = memberRemoveReqRoC := rfl
@[simp] theorem pbMemberRemoveReqC_size : (pbMemberRemoveReqC (GF := GF)).data.size = memberRemoveReqSize := rfl
@[simp] theorem pbMemberRemoveReqC_decC (l : Loc) (c : MemberRemoveReqC) :
    (pbMemberRemoveReqC (GF := GF)).data.decC l c = memberRemoveReqOwnC l c := rfl
@[simp] theorem pbMemberRemoveReqC_blank (l : Loc) :
    (pbMemberRemoveReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.MemberRemoveRequest)) := rfl
theorem pbMemberRemoveReqC_ufValid (c : MemberRemoveReqC) :
    (pbMemberRemoveReqC (GF := GF)).data.ufValid c ↔ ufWire memberRemoveReqSchema c.uf := by
  simp [PbModelC.ufValid, pbMemberRemoveReqC, pbMemberRemoveReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `MemberRemoveRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem memberRemoveReqOwnC_intro (l : Loc) (v : etcdserverpb.MemberRemoveRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire memberRemoveReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      memberRemoveReqOwnC (GF := GF) l
        ⟨v.ID', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold memberRemoveReqOwnC memberRemoveReqOwnAt memberRemoveReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem memberRemoveReqOwnC_any (l : Loc) (c : MemberRemoveReqC) : memberRemoveReqOwnC (GF := GF) l c ⊢ memberRemoveReqAny l := by
  unfold memberRemoveReqOwnC memberRemoveReqOwnAt memberRemoveReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem memberRemoveReqOwnC_uf (l : Loc) (c : MemberRemoveReqC) :
    memberRemoveReqOwnC (GF := GF) l c ⊢ ⌜ufWire memberRemoveReqSchema c.uf⌝ := by
  unfold memberRemoveReqOwnC memberRemoveReqOwnAt memberRemoveReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem memberRemoveReqOwnAt_ownC (l : Loc) (c : MemberRemoveReqC) (sc : w32) :
    memberRemoveReqOwnAt (GF := GF) l c sc ⊢ memberRemoveReqOwnC l c := by
  unfold memberRemoveReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*MemberRemoveRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def memberRemoveReqDecSt (l : Loc) (c : MemberRemoveReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.MemberRemoveRequest,
    l ↦ v ∗ ⌜v.ID' = c.id⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem memberRemoveReqDecSt_own (l : Loc) (c : MemberRemoveReqC) (hu : ufWire memberRemoveReqSchema c.uf) :
    memberRemoveReqDecSt (GF := GF) l c ⊢ memberRemoveReqOwnC l c := by
  unfold memberRemoveReqDecSt memberRemoveReqOwnC memberRemoveReqOwnAt memberRemoveReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem memberRemoveReqDecSt_any (l : Loc) (c : MemberRemoveReqC) : memberRemoveReqDecSt (GF := GF) l c ⊢ memberRemoveReqAny l := by
  unfold memberRemoveReqDecSt memberRemoveReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
