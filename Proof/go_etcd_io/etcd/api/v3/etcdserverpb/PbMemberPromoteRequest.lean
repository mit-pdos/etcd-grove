/-
**`etcdserverpb.MemberPromoteRequest` as a protobuf message type at its wire content** (#37 S4.3 batch H, 2026-12-04; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without message fields): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbMemberPromoteReqC`, and its owned predicates `pbMemberPromoteReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbMemberPromoteReqC` and `PbOwnedOk pbMemberPromoteReqC pbMemberPromoteReqO` are proved (`PbMemberPromoteRequestCodecOk.lean`).

- **Frozen** (`memberPromoteReqRoC l c`): the visible fields `↦□` (`memberPromoteReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `memberPromoteReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`memberPromoteReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`memberPromoteReqOwnC_intro`).
- **Decoded** (`memberPromoteReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `memberPromoteReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberPromoteRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.MemberPromoteRequest :=
  ⟨etcdserverpb.MemberPromoteRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*MemberPromoteRequest`'s visible fields at `dq`**. -/
def memberPromoteReqFields (l : Loc) (dq : DFrac) (c : MemberPromoteReqC) : IProp GF :=
  iprop(l.[etcdserverpb.MemberPromoteRequest, go!"ID"] ↦{dq} c.id)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def memberPromoteReqCells (l : Loc) (c : MemberPromoteReqC) : IProp GF :=
  memberPromoteReqFields l DFrac.discard c

instance memberPromoteReqFields_persistent (l : Loc) (c : MemberPromoteReqC) :
    Persistent (memberPromoteReqFields (GF := GF) l DFrac.discard  c) := by
  unfold memberPromoteReqFields; infer_instance

instance memberPromoteReqCells_persistent (l : Loc) (c : MemberPromoteReqC) : Persistent (memberPromoteReqCells (GF := GF) l c) := by
  unfold memberPromoteReqCells; infer_instance

instance memberPromoteReqCells_timeless (l : Loc) (c : MemberPromoteReqC) : Timeless (memberPromoteReqCells (GF := GF) l c) := by
  unfold memberPromoteReqCells memberPromoteReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem memberPromoteReqCells_agree (l : Loc) (c1 c2 : MemberPromoteReqC) :
    memberPromoteReqCells (GF := GF) l c1 ⊢ memberPromoteReqCells l c2 -∗ ⌜c1.id = c2.id⌝ := by
  unfold memberPromoteReqCells memberPromoteReqFields
  iintro HF1 HF1'
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ipureintro; exact h1

theorem memberPromoteReqSize_congr (c1 c2 : MemberPromoteReqC) (h : c1.id = c2.id) (hu : c1.uf = c2.uf) :
    memberPromoteReqSize c1 = memberPromoteReqSize c2 := by
  have h1 := h
  unfold memberPromoteReqSize
  rw [h1, hu]

end defs

open Iris.ProofMode in
/-- **`MemberPromoteRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_memberPromoteReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.MemberPromoteRequest where
  cells l uf n := iprop(∃ c : MemberPromoteReqC, memberPromoteReqCells l c ∗ ⌜c.uf = uf ∧ memberPromoteReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := memberPromoteReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact memberPromoteReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_memberPromoteReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.MemberPromoteRequest l uf n =
      iprop(∃ c : MemberPromoteReqC, memberPromoteReqCells l c ∗ ⌜c.uf = uf ∧ memberPromoteReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*MemberPromoteRequest` holding exactly `c`** (see the file header). -/
def memberPromoteReqRoC (l : Loc) (c : MemberPromoteReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ memberPromoteReqCells l c ∗ pbMsg etcdserverpb.MemberPromoteRequest l c.uf ∗ ⌜ufWire memberPromoteReqSchema c.uf⌝)

instance memberPromoteReqRoC_persistent (l : Loc) (c : MemberPromoteReqC) : Persistent (memberPromoteReqRoC (GF := GF) l c) := by
  unfold memberPromoteReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbMemberPromoteReqC`'s `PbCodecOk` witness). -/
def memberPromoteReqFresh (l : Loc) (c : MemberPromoteReqC) : IProp GF :=
  pbFresh etcdserverpb.MemberPromoteRequest l c.uf (memberPromoteReqSize c)

instance memberPromoteReqFresh_persistent (l : Loc) (c : MemberPromoteReqC) : Persistent (memberPromoteReqFresh (GF := GF) l c) := by
  unfold memberPromoteReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `MemberPromoteRequest`'s visible fields are its carrier at its size. -/
theorem memberPromoteReqRoC_cells (l : Loc) (c : MemberPromoteReqC) :
    memberPromoteReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.MemberPromoteRequest l c.uf (memberPromoteReqSize c) := by
  rw [pbCells_memberPromoteReq]
  unfold memberPromoteReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def memberPromoteReqOwnV (v : etcdserverpb.MemberPromoteRequest) (c : MemberPromoteReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.ID' = c.id ∧ ufWire memberPromoteReqSchema c.uf⌝)

/-- **An owned `*MemberPromoteRequest` holding `c`, its size cache `sc`.** -/
def memberPromoteReqOwnAt (l : Loc) (c : MemberPromoteReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.MemberPromoteRequest, l ↦ v ∗ memberPromoteReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*MemberPromoteRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def memberPromoteReqOwnC (l : Loc) (c : MemberPromoteReqC) : IProp GF := iprop(∃ sc, memberPromoteReqOwnAt l c sc)

/-- Any owned `*MemberPromoteRequest` (`PbOwned`'s `anyC`). -/
def memberPromoteReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.MemberPromoteRequest, l ↦ v)

/-- **The store of a `MemberPromoteRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def memberPromoteReqTree (m : MemberPromoteReqC) : VTree :=
  .strct etcdserverpb.MemberPromoteRequest.ty
    [(go!"ID", go.uint64)]
    [.leaf #m.id]

open Iris.ProofMode in
/-- **`MemberPromoteRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbMemberPromoteReqM : PbModelC GF where
  ty := etcdserverpb.MemberPromoteRequest.ty
  M := MemberPromoteReqC
  ro l m := iprop(∃ c, memberPromoteReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := memberPromoteReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.MemberPromoteRequest))
  dec l m := iprop(∃ c, memberPromoteReqOwnC l c ∗ ⌜id c = m⌝)
  C := MemberPromoteReqC
  roC := memberPromoteReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(memberPromoteReqSchema, c.uf)]
  size := memberPromoteReqSize
  tree := memberPromoteReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold memberPromoteReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := memberPromoteReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`MemberPromoteRequest`'s encoder**: `memberPromoteReqEnc`, whose `enc_ok` is the round trip with `memberPromoteReqEnc_length` (a
theorem: no axiom). -/
def pbMemberPromoteReqC : PbTypeC GF where
  data := pbMemberPromoteReqM
  encd := { enc := memberPromoteReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := memberPromoteReqEnc_length c
              have hs' : memberPromoteReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show memberPromoteReqDecodeC (memberPromoteReqEnc c) = some c
              exact memberPromoteReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`MemberPromoteRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbMemberPromoteReqO : PbOwned (pbMemberPromoteReqC (GF := GF)) where
  ownC := memberPromoteReqOwnC
  ownCFresh l c := memberPromoteReqOwnAt l c (cacheStore (memberPromoteReqSize c))
  anyC := memberPromoteReqAny

@[simp] theorem pbEncC_pbMemberPromoteReqC (c : MemberPromoteReqC) : pbEncC (pbMemberPromoteReqC (GF := GF)) c = memberPromoteReqEnc c := rfl
@[simp] theorem pbMemberPromoteReqC_ty : (pbMemberPromoteReqC (GF := GF)).data.ty = etcdserverpb.MemberPromoteRequest.ty := rfl
@[simp] theorem pbMemberPromoteReqC_roC : (pbMemberPromoteReqC (GF := GF)).data.roC = memberPromoteReqRoC := rfl
@[simp] theorem pbMemberPromoteReqC_size : (pbMemberPromoteReqC (GF := GF)).data.size = memberPromoteReqSize := rfl
@[simp] theorem pbMemberPromoteReqC_decC (l : Loc) (c : MemberPromoteReqC) :
    (pbMemberPromoteReqC (GF := GF)).data.decC l c = memberPromoteReqOwnC l c := rfl
@[simp] theorem pbMemberPromoteReqC_blank (l : Loc) :
    (pbMemberPromoteReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.MemberPromoteRequest)) := rfl
theorem pbMemberPromoteReqC_ufValid (c : MemberPromoteReqC) :
    (pbMemberPromoteReqC (GF := GF)).data.ufValid c ↔ ufWire memberPromoteReqSchema c.uf := by
  simp [PbModelC.ufValid, pbMemberPromoteReqC, pbMemberPromoteReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `MemberPromoteRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem memberPromoteReqOwnC_intro (l : Loc) (v : etcdserverpb.MemberPromoteRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire memberPromoteReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      memberPromoteReqOwnC (GF := GF) l
        ⟨v.ID', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold memberPromoteReqOwnC memberPromoteReqOwnAt memberPromoteReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem memberPromoteReqOwnC_any (l : Loc) (c : MemberPromoteReqC) : memberPromoteReqOwnC (GF := GF) l c ⊢ memberPromoteReqAny l := by
  unfold memberPromoteReqOwnC memberPromoteReqOwnAt memberPromoteReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem memberPromoteReqOwnC_uf (l : Loc) (c : MemberPromoteReqC) :
    memberPromoteReqOwnC (GF := GF) l c ⊢ ⌜ufWire memberPromoteReqSchema c.uf⌝ := by
  unfold memberPromoteReqOwnC memberPromoteReqOwnAt memberPromoteReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem memberPromoteReqOwnAt_ownC (l : Loc) (c : MemberPromoteReqC) (sc : w32) :
    memberPromoteReqOwnAt (GF := GF) l c sc ⊢ memberPromoteReqOwnC l c := by
  unfold memberPromoteReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*MemberPromoteRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def memberPromoteReqDecSt (l : Loc) (c : MemberPromoteReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.MemberPromoteRequest,
    l ↦ v ∗ ⌜v.ID' = c.id⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem memberPromoteReqDecSt_own (l : Loc) (c : MemberPromoteReqC) (hu : ufWire memberPromoteReqSchema c.uf) :
    memberPromoteReqDecSt (GF := GF) l c ⊢ memberPromoteReqOwnC l c := by
  unfold memberPromoteReqDecSt memberPromoteReqOwnC memberPromoteReqOwnAt memberPromoteReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem memberPromoteReqDecSt_any (l : Loc) (c : MemberPromoteReqC) : memberPromoteReqDecSt (GF := GF) l c ⊢ memberPromoteReqAny l := by
  unfold memberPromoteReqDecSt memberPromoteReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
