/-
**`etcdserverpb.MemberListRequest` as a protobuf message type at its wire content** (#37 S4.3 batch H, 2026-12-04; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without message fields): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbMemberListReqC`, and its owned predicates `pbMemberListReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbMemberListReqC` and `PbOwnedOk pbMemberListReqC pbMemberListReqO` are proved (`PbMemberListRequestCodecOk.lean`).

- **Frozen** (`memberListReqRoC l c`): the visible fields `↦□` (`memberListReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `memberListReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`memberListReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`memberListReqOwnC_intro`).
- **Decoded** (`memberListReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `memberListReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberListRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.MemberListRequest :=
  ⟨etcdserverpb.MemberListRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*MemberListRequest`'s visible fields at `dq`**. -/
def memberListReqFields (l : Loc) (dq : DFrac) (c : MemberListReqC) : IProp GF :=
  iprop(l.[etcdserverpb.MemberListRequest, go!"Linearizable"] ↦{dq} c.linearizable)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def memberListReqCells (l : Loc) (c : MemberListReqC) : IProp GF :=
  memberListReqFields l DFrac.discard c

instance memberListReqFields_persistent (l : Loc) (c : MemberListReqC) :
    Persistent (memberListReqFields (GF := GF) l DFrac.discard  c) := by
  unfold memberListReqFields; infer_instance

instance memberListReqCells_persistent (l : Loc) (c : MemberListReqC) : Persistent (memberListReqCells (GF := GF) l c) := by
  unfold memberListReqCells; infer_instance

instance memberListReqCells_timeless (l : Loc) (c : MemberListReqC) : Timeless (memberListReqCells (GF := GF) l c) := by
  unfold memberListReqCells memberListReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem memberListReqCells_agree (l : Loc) (c1 c2 : MemberListReqC) :
    memberListReqCells (GF := GF) l c1 ⊢ memberListReqCells l c2 -∗ ⌜c1.linearizable = c2.linearizable⌝ := by
  unfold memberListReqCells memberListReqFields
  iintro HF1 HF1'
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ipureintro; exact h1

theorem memberListReqSize_congr (c1 c2 : MemberListReqC) (h : c1.linearizable = c2.linearizable) (hu : c1.uf = c2.uf) :
    memberListReqSize c1 = memberListReqSize c2 := by
  have h1 := h
  unfold memberListReqSize
  rw [h1, hu]

end defs

open Iris.ProofMode in
/-- **`MemberListRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_memberListReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.MemberListRequest where
  cells l uf n := iprop(∃ c : MemberListReqC, memberListReqCells l c ∗ ⌜c.uf = uf ∧ memberListReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := memberListReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact memberListReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_memberListReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.MemberListRequest l uf n =
      iprop(∃ c : MemberListReqC, memberListReqCells l c ∗ ⌜c.uf = uf ∧ memberListReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*MemberListRequest` holding exactly `c`** (see the file header). -/
def memberListReqRoC (l : Loc) (c : MemberListReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ memberListReqCells l c ∗ pbMsg etcdserverpb.MemberListRequest l c.uf ∗ ⌜ufWire memberListReqSchema c.uf⌝)

instance memberListReqRoC_persistent (l : Loc) (c : MemberListReqC) : Persistent (memberListReqRoC (GF := GF) l c) := by
  unfold memberListReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbMemberListReqC`'s `PbCodecOk` witness). -/
def memberListReqFresh (l : Loc) (c : MemberListReqC) : IProp GF :=
  pbFresh etcdserverpb.MemberListRequest l c.uf (memberListReqSize c)

instance memberListReqFresh_persistent (l : Loc) (c : MemberListReqC) : Persistent (memberListReqFresh (GF := GF) l c) := by
  unfold memberListReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `MemberListRequest`'s visible fields are its carrier at its size. -/
theorem memberListReqRoC_cells (l : Loc) (c : MemberListReqC) :
    memberListReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.MemberListRequest l c.uf (memberListReqSize c) := by
  rw [pbCells_memberListReq]
  unfold memberListReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def memberListReqOwnV (v : etcdserverpb.MemberListRequest) (c : MemberListReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Linearizable' = c.linearizable ∧ ufWire memberListReqSchema c.uf⌝)

/-- **An owned `*MemberListRequest` holding `c`, its size cache `sc`.** -/
def memberListReqOwnAt (l : Loc) (c : MemberListReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.MemberListRequest, l ↦ v ∗ memberListReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*MemberListRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def memberListReqOwnC (l : Loc) (c : MemberListReqC) : IProp GF := iprop(∃ sc, memberListReqOwnAt l c sc)

/-- Any owned `*MemberListRequest` (`PbOwned`'s `anyC`). -/
def memberListReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.MemberListRequest, l ↦ v)

/-- **The store of a `MemberListRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def memberListReqTree (m : MemberListReqC) : VTree :=
  .strct etcdserverpb.MemberListRequest.ty
    [(go!"Linearizable", go.bool)]
    [.leaf #m.linearizable]

open Iris.ProofMode in
/-- **`MemberListRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbMemberListReqM : PbModelC GF where
  ty := etcdserverpb.MemberListRequest.ty
  M := MemberListReqC
  ro l m := iprop(∃ c, memberListReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := memberListReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.MemberListRequest))
  dec l m := iprop(∃ c, memberListReqOwnC l c ∗ ⌜id c = m⌝)
  C := MemberListReqC
  roC := memberListReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(memberListReqSchema, c.uf)]
  size := memberListReqSize
  tree := memberListReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold memberListReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := memberListReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`MemberListRequest`'s encoder**: `memberListReqEnc`, whose `enc_ok` is the round trip with `memberListReqEnc_length` (a
theorem: no axiom). -/
def pbMemberListReqC : PbTypeC GF where
  data := pbMemberListReqM
  encd := { enc := memberListReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := memberListReqEnc_length c
              have hs' : memberListReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show memberListReqDecodeC (memberListReqEnc c) = some c
              exact memberListReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`MemberListRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbMemberListReqO : PbOwned (pbMemberListReqC (GF := GF)) where
  ownC := memberListReqOwnC
  ownCFresh l c := memberListReqOwnAt l c (cacheStore (memberListReqSize c))
  anyC := memberListReqAny

@[simp] theorem pbEncC_pbMemberListReqC (c : MemberListReqC) : pbEncC (pbMemberListReqC (GF := GF)) c = memberListReqEnc c := rfl
@[simp] theorem pbMemberListReqC_ty : (pbMemberListReqC (GF := GF)).data.ty = etcdserverpb.MemberListRequest.ty := rfl
@[simp] theorem pbMemberListReqC_roC : (pbMemberListReqC (GF := GF)).data.roC = memberListReqRoC := rfl
@[simp] theorem pbMemberListReqC_size : (pbMemberListReqC (GF := GF)).data.size = memberListReqSize := rfl
@[simp] theorem pbMemberListReqC_decC (l : Loc) (c : MemberListReqC) :
    (pbMemberListReqC (GF := GF)).data.decC l c = memberListReqOwnC l c := rfl
@[simp] theorem pbMemberListReqC_blank (l : Loc) :
    (pbMemberListReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.MemberListRequest)) := rfl
theorem pbMemberListReqC_ufValid (c : MemberListReqC) :
    (pbMemberListReqC (GF := GF)).data.ufValid c ↔ ufWire memberListReqSchema c.uf := by
  simp [PbModelC.ufValid, pbMemberListReqC, pbMemberListReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `MemberListRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem memberListReqOwnC_intro (l : Loc) (v : etcdserverpb.MemberListRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire memberListReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      memberListReqOwnC (GF := GF) l
        ⟨v.Linearizable', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold memberListReqOwnC memberListReqOwnAt memberListReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem memberListReqOwnC_any (l : Loc) (c : MemberListReqC) : memberListReqOwnC (GF := GF) l c ⊢ memberListReqAny l := by
  unfold memberListReqOwnC memberListReqOwnAt memberListReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem memberListReqOwnC_uf (l : Loc) (c : MemberListReqC) :
    memberListReqOwnC (GF := GF) l c ⊢ ⌜ufWire memberListReqSchema c.uf⌝ := by
  unfold memberListReqOwnC memberListReqOwnAt memberListReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem memberListReqOwnAt_ownC (l : Loc) (c : MemberListReqC) (sc : w32) :
    memberListReqOwnAt (GF := GF) l c sc ⊢ memberListReqOwnC l c := by
  unfold memberListReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*MemberListRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def memberListReqDecSt (l : Loc) (c : MemberListReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.MemberListRequest,
    l ↦ v ∗ ⌜v.Linearizable' = c.linearizable⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem memberListReqDecSt_own (l : Loc) (c : MemberListReqC) (hu : ufWire memberListReqSchema c.uf) :
    memberListReqDecSt (GF := GF) l c ⊢ memberListReqOwnC l c := by
  unfold memberListReqDecSt memberListReqOwnC memberListReqOwnAt memberListReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem memberListReqDecSt_any (l : Loc) (c : MemberListReqC) : memberListReqDecSt (GF := GF) l c ⊢ memberListReqAny l := by
  unfold memberListReqDecSt memberListReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
