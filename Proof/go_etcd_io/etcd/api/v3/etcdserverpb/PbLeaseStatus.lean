/-
**`etcdserverpb.LeaseStatus` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without message fields): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbLeaseStatusC`, and its owned predicates `pbLeaseStatusO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbLeaseStatusC` and `PbOwnedOk pbLeaseStatusC pbLeaseStatusO` are proved (`PbLeaseStatusCodecOk.lean`).

- **Frozen** (`leaseStatusRoC l c`): the visible fields `↦□` (`leaseStatusCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `leaseStatusSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`leaseStatusOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`leaseStatusOwnC_intro`).
- **Decoded** (`leaseStatusDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `leaseStatusDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseStatusWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.LeaseStatus :=
  ⟨etcdserverpb.LeaseStatus.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*LeaseStatus`'s visible fields at `dq`**. -/
def leaseStatusFields (l : Loc) (dq : DFrac) (c : LeaseStatusC) : IProp GF :=
  iprop(l.[etcdserverpb.LeaseStatus, go!"ID"] ↦{dq} c.id)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def leaseStatusCells (l : Loc) (c : LeaseStatusC) : IProp GF :=
  leaseStatusFields l DFrac.discard c

instance leaseStatusFields_persistent (l : Loc) (c : LeaseStatusC) :
    Persistent (leaseStatusFields (GF := GF) l DFrac.discard  c) := by
  unfold leaseStatusFields; infer_instance

instance leaseStatusCells_persistent (l : Loc) (c : LeaseStatusC) : Persistent (leaseStatusCells (GF := GF) l c) := by
  unfold leaseStatusCells; infer_instance

instance leaseStatusCells_timeless (l : Loc) (c : LeaseStatusC) : Timeless (leaseStatusCells (GF := GF) l c) := by
  unfold leaseStatusCells leaseStatusFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem leaseStatusCells_agree (l : Loc) (c1 c2 : LeaseStatusC) :
    leaseStatusCells (GF := GF) l c1 ⊢ leaseStatusCells l c2 -∗ ⌜c1.id = c2.id⌝ := by
  unfold leaseStatusCells leaseStatusFields
  iintro HF1 HF1'
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ipureintro; exact h1

theorem leaseStatusSize_congr (c1 c2 : LeaseStatusC) (h : c1.id = c2.id) (hu : c1.uf = c2.uf) :
    leaseStatusSize c1 = leaseStatusSize c2 := by
  have h1 := h
  unfold leaseStatusSize
  rw [h1, hu]

end defs

open Iris.ProofMode in
/-- **`LeaseStatus`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_leaseStatus [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.LeaseStatus where
  cells l uf n := iprop(∃ c : LeaseStatusC, leaseStatusCells l c ∗ ⌜c.uf = uf ∧ leaseStatusSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := leaseStatusCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact leaseStatusSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_leaseStatus [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.LeaseStatus l uf n =
      iprop(∃ c : LeaseStatusC, leaseStatusCells l c ∗ ⌜c.uf = uf ∧ leaseStatusSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*LeaseStatus` holding exactly `c`** (see the file header). -/
def leaseStatusRoC (l : Loc) (c : LeaseStatusC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ leaseStatusCells l c ∗ pbMsg etcdserverpb.LeaseStatus l c.uf ∗ ⌜ufWire leaseStatusSchema c.uf⌝)

instance leaseStatusRoC_persistent (l : Loc) (c : LeaseStatusC) : Persistent (leaseStatusRoC (GF := GF) l c) := by
  unfold leaseStatusRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbLeaseStatusC`'s `PbCodecOk` witness). -/
def leaseStatusFresh (l : Loc) (c : LeaseStatusC) : IProp GF :=
  pbFresh etcdserverpb.LeaseStatus l c.uf (leaseStatusSize c)

instance leaseStatusFresh_persistent (l : Loc) (c : LeaseStatusC) : Persistent (leaseStatusFresh (GF := GF) l c) := by
  unfold leaseStatusFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `LeaseStatus`'s visible fields are its carrier at its size. -/
theorem leaseStatusRoC_cells (l : Loc) (c : LeaseStatusC) :
    leaseStatusRoC (GF := GF) l c ⊢ pbCells etcdserverpb.LeaseStatus l c.uf (leaseStatusSize c) := by
  rw [pbCells_leaseStatus]
  unfold leaseStatusRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def leaseStatusOwnV (v : etcdserverpb.LeaseStatus) (c : LeaseStatusC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.ID' = c.id ∧ ufWire leaseStatusSchema c.uf⌝)

/-- **An owned `*LeaseStatus` holding `c`, its size cache `sc`.** -/
def leaseStatusOwnAt (l : Loc) (c : LeaseStatusC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseStatus, l ↦ v ∗ leaseStatusOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*LeaseStatus` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def leaseStatusOwnC (l : Loc) (c : LeaseStatusC) : IProp GF := iprop(∃ sc, leaseStatusOwnAt l c sc)

/-- Any owned `*LeaseStatus` (`PbOwned`'s `anyC`). -/
def leaseStatusAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.LeaseStatus, l ↦ v)

/-- **The store of a `LeaseStatus`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def leaseStatusTree (m : LeaseStatusC) : VTree :=
  .strct etcdserverpb.LeaseStatus.ty
    [(go!"ID", go.int64)]
    [.leaf #m.id]

open Iris.ProofMode in
/-- **`LeaseStatus` at its wire content: the data** (no axiom). Its model is its content. -/
def pbLeaseStatusM : PbModelC GF where
  ty := etcdserverpb.LeaseStatus.ty
  M := LeaseStatusC
  ro l m := iprop(∃ c, leaseStatusRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := leaseStatusDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseStatus))
  dec l m := iprop(∃ c, leaseStatusOwnC l c ∗ ⌜id c = m⌝)
  C := LeaseStatusC
  roC := leaseStatusRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(leaseStatusSchema, c.uf)]
  size := leaseStatusSize
  tree := leaseStatusTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold leaseStatusRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := leaseStatusOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`LeaseStatus`'s encoder**: `leaseStatusEnc`, whose `enc_ok` is the round trip with `leaseStatusEnc_length` (a
theorem: no axiom). -/
def pbLeaseStatusC : PbTypeC GF where
  data := pbLeaseStatusM
  encd := { enc := leaseStatusEnc
            enc_ok := fun c _ hu hs => by
              have hl := leaseStatusEnc_length c
              have hs' : leaseStatusSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show leaseStatusDecodeC (leaseStatusEnc c) = some c
              exact leaseStatusDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`LeaseStatus`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbLeaseStatusO : PbOwned (pbLeaseStatusC (GF := GF)) where
  ownC := leaseStatusOwnC
  ownCFresh l c := leaseStatusOwnAt l c (cacheStore (leaseStatusSize c))
  anyC := leaseStatusAny

@[simp] theorem pbEncC_pbLeaseStatusC (c : LeaseStatusC) : pbEncC (pbLeaseStatusC (GF := GF)) c = leaseStatusEnc c := rfl
@[simp] theorem pbLeaseStatusC_ty : (pbLeaseStatusC (GF := GF)).data.ty = etcdserverpb.LeaseStatus.ty := rfl
@[simp] theorem pbLeaseStatusC_roC : (pbLeaseStatusC (GF := GF)).data.roC = leaseStatusRoC := rfl
@[simp] theorem pbLeaseStatusC_size : (pbLeaseStatusC (GF := GF)).data.size = leaseStatusSize := rfl
@[simp] theorem pbLeaseStatusC_decC (l : Loc) (c : LeaseStatusC) :
    (pbLeaseStatusC (GF := GF)).data.decC l c = leaseStatusOwnC l c := rfl
@[simp] theorem pbLeaseStatusC_blank (l : Loc) :
    (pbLeaseStatusC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.LeaseStatus)) := rfl
theorem pbLeaseStatusC_ufValid (c : LeaseStatusC) :
    (pbLeaseStatusC (GF := GF)).data.ufValid c ↔ ufWire leaseStatusSchema c.uf := by
  simp [PbModelC.ufValid, pbLeaseStatusC, pbLeaseStatusM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `LeaseStatus`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem leaseStatusOwnC_intro (l : Loc) (v : etcdserverpb.LeaseStatus) (du : DFrac)
    (uf : List w8) (hu : ufWire leaseStatusSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      leaseStatusOwnC (GF := GF) l
        ⟨v.ID', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold leaseStatusOwnC leaseStatusOwnAt leaseStatusOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem leaseStatusOwnC_any (l : Loc) (c : LeaseStatusC) : leaseStatusOwnC (GF := GF) l c ⊢ leaseStatusAny l := by
  unfold leaseStatusOwnC leaseStatusOwnAt leaseStatusAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem leaseStatusOwnC_uf (l : Loc) (c : LeaseStatusC) :
    leaseStatusOwnC (GF := GF) l c ⊢ ⌜ufWire leaseStatusSchema c.uf⌝ := by
  unfold leaseStatusOwnC leaseStatusOwnAt leaseStatusOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem leaseStatusOwnAt_ownC (l : Loc) (c : LeaseStatusC) (sc : w32) :
    leaseStatusOwnAt (GF := GF) l c sc ⊢ leaseStatusOwnC l c := by
  unfold leaseStatusOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*LeaseStatus` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def leaseStatusDecSt (l : Loc) (c : LeaseStatusC) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseStatus,
    l ↦ v ∗ ⌜v.ID' = c.id⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem leaseStatusDecSt_own (l : Loc) (c : LeaseStatusC) (hu : ufWire leaseStatusSchema c.uf) :
    leaseStatusDecSt (GF := GF) l c ⊢ leaseStatusOwnC l c := by
  unfold leaseStatusDecSt leaseStatusOwnC leaseStatusOwnAt leaseStatusOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem leaseStatusDecSt_any (l : Loc) (c : LeaseStatusC) : leaseStatusDecSt (GF := GF) l c ⊢ leaseStatusAny l := by
  unfold leaseStatusDecSt leaseStatusAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
