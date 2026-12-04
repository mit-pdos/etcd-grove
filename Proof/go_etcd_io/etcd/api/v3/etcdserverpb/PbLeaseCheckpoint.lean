/-
**`etcdserverpb.LeaseCheckpoint` as a protobuf message type at its wire content** (#37 IRR step 1, 2026-12-04; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without message fields): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbLeaseCheckpointC`, and its owned predicates `pbLeaseCheckpointO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbLeaseCheckpointC` and `PbOwnedOk pbLeaseCheckpointC pbLeaseCheckpointO` are proved (`PbLeaseCheckpointCodecOk.lean`).

- **Frozen** (`leaseCheckpointRoC l c`): the visible fields `↦□` (`leaseCheckpointCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `leaseCheckpointSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`leaseCheckpointOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`leaseCheckpointOwnC_intro`).
- **Decoded** (`leaseCheckpointDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `leaseCheckpointDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseCheckpointWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.LeaseCheckpoint :=
  ⟨etcdserverpb.LeaseCheckpoint.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*LeaseCheckpoint`'s visible fields at `dq`**. -/
def leaseCheckpointFields (l : Loc) (dq : DFrac) (c : LeaseCheckpointC) : IProp GF :=
  iprop(l.[etcdserverpb.LeaseCheckpoint, go!"ID"] ↦{dq} c.id ∗
    l.[etcdserverpb.LeaseCheckpoint, go!"Remaining_TTL"] ↦{dq} c.remainingTTL)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def leaseCheckpointCells (l : Loc) (c : LeaseCheckpointC) : IProp GF :=
  leaseCheckpointFields l DFrac.discard c

instance leaseCheckpointFields_persistent (l : Loc) (c : LeaseCheckpointC) :
    Persistent (leaseCheckpointFields (GF := GF) l DFrac.discard  c) := by
  unfold leaseCheckpointFields; infer_instance

instance leaseCheckpointCells_persistent (l : Loc) (c : LeaseCheckpointC) : Persistent (leaseCheckpointCells (GF := GF) l c) := by
  unfold leaseCheckpointCells; infer_instance

instance leaseCheckpointCells_timeless (l : Loc) (c : LeaseCheckpointC) : Timeless (leaseCheckpointCells (GF := GF) l c) := by
  unfold leaseCheckpointCells leaseCheckpointFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem leaseCheckpointCells_agree (l : Loc) (c1 c2 : LeaseCheckpointC) :
    leaseCheckpointCells (GF := GF) l c1 ⊢ leaseCheckpointCells l c2 -∗ ⌜c1.id = c2.id ∧ c1.remainingTTL = c2.remainingTTL⌝ := by
  unfold leaseCheckpointCells leaseCheckpointFields
  iintro ⟨HF1, HF2⟩ ⟨HF1', HF2'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ipureintro; exact ⟨h1, h2⟩

theorem leaseCheckpointSize_congr (c1 c2 : LeaseCheckpointC) (h : c1.id = c2.id ∧ c1.remainingTTL = c2.remainingTTL) (hu : c1.uf = c2.uf) :
    leaseCheckpointSize c1 = leaseCheckpointSize c2 := by
  obtain ⟨h1, h2⟩ := h
  unfold leaseCheckpointSize
  rw [h1, h2, hu]

end defs

open Iris.ProofMode in
/-- **`LeaseCheckpoint`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_leaseCheckpoint [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.LeaseCheckpoint where
  cells l uf n := iprop(∃ c : LeaseCheckpointC, leaseCheckpointCells l c ∗ ⌜c.uf = uf ∧ leaseCheckpointSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := leaseCheckpointCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact leaseCheckpointSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_leaseCheckpoint [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.LeaseCheckpoint l uf n =
      iprop(∃ c : LeaseCheckpointC, leaseCheckpointCells l c ∗ ⌜c.uf = uf ∧ leaseCheckpointSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*LeaseCheckpoint` holding exactly `c`** (see the file header). -/
def leaseCheckpointRoC (l : Loc) (c : LeaseCheckpointC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ leaseCheckpointCells l c ∗ pbMsg etcdserverpb.LeaseCheckpoint l c.uf ∗ ⌜ufWire leaseCheckpointSchema c.uf⌝)

instance leaseCheckpointRoC_persistent (l : Loc) (c : LeaseCheckpointC) : Persistent (leaseCheckpointRoC (GF := GF) l c) := by
  unfold leaseCheckpointRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbLeaseCheckpointC`'s `PbCodecOk` witness). -/
def leaseCheckpointFresh (l : Loc) (c : LeaseCheckpointC) : IProp GF :=
  pbFresh etcdserverpb.LeaseCheckpoint l c.uf (leaseCheckpointSize c)

instance leaseCheckpointFresh_persistent (l : Loc) (c : LeaseCheckpointC) : Persistent (leaseCheckpointFresh (GF := GF) l c) := by
  unfold leaseCheckpointFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `LeaseCheckpoint`'s visible fields are its carrier at its size. -/
theorem leaseCheckpointRoC_cells (l : Loc) (c : LeaseCheckpointC) :
    leaseCheckpointRoC (GF := GF) l c ⊢ pbCells etcdserverpb.LeaseCheckpoint l c.uf (leaseCheckpointSize c) := by
  rw [pbCells_leaseCheckpoint]
  unfold leaseCheckpointRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def leaseCheckpointOwnV (v : etcdserverpb.LeaseCheckpoint) (c : LeaseCheckpointC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.ID' = c.id ∧ v.Remaining_TTL' = c.remainingTTL ∧ ufWire leaseCheckpointSchema c.uf⌝)

/-- **An owned `*LeaseCheckpoint` holding `c`, its size cache `sc`.** -/
def leaseCheckpointOwnAt (l : Loc) (c : LeaseCheckpointC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseCheckpoint, l ↦ v ∗ leaseCheckpointOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*LeaseCheckpoint` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def leaseCheckpointOwnC (l : Loc) (c : LeaseCheckpointC) : IProp GF := iprop(∃ sc, leaseCheckpointOwnAt l c sc)

/-- Any owned `*LeaseCheckpoint` (`PbOwned`'s `anyC`). -/
def leaseCheckpointAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.LeaseCheckpoint, l ↦ v)

/-- **The store of a `LeaseCheckpoint`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def leaseCheckpointTree (m : LeaseCheckpointC) : VTree :=
  .strct etcdserverpb.LeaseCheckpoint.ty
    [(go!"ID", go.int64), (go!"Remaining_TTL", go.int64)]
    [.leaf #m.id, .leaf #m.remainingTTL]

open Iris.ProofMode in
/-- **`LeaseCheckpoint` at its wire content: the data** (no axiom). Its model is its content. -/
def pbLeaseCheckpointM : PbModelC GF where
  ty := etcdserverpb.LeaseCheckpoint.ty
  M := LeaseCheckpointC
  ro l m := iprop(∃ c, leaseCheckpointRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := leaseCheckpointDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseCheckpoint))
  dec l m := iprop(∃ c, leaseCheckpointOwnC l c ∗ ⌜id c = m⌝)
  C := LeaseCheckpointC
  roC := leaseCheckpointRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(leaseCheckpointSchema, c.uf)]
  size := leaseCheckpointSize
  tree := leaseCheckpointTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold leaseCheckpointRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := leaseCheckpointOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`LeaseCheckpoint`'s encoder**: `leaseCheckpointEnc`, whose `enc_ok` is the round trip with `leaseCheckpointEnc_length` (a
theorem: no axiom). -/
def pbLeaseCheckpointC : PbTypeC GF where
  data := pbLeaseCheckpointM
  encd := { enc := leaseCheckpointEnc
            enc_ok := fun c _ hu hs => by
              have hl := leaseCheckpointEnc_length c
              have hs' : leaseCheckpointSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show leaseCheckpointDecodeC (leaseCheckpointEnc c) = some c
              exact leaseCheckpointDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`LeaseCheckpoint`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbLeaseCheckpointO : PbOwned (pbLeaseCheckpointC (GF := GF)) where
  ownC := leaseCheckpointOwnC
  ownCFresh l c := leaseCheckpointOwnAt l c (cacheStore (leaseCheckpointSize c))
  anyC := leaseCheckpointAny

@[simp] theorem pbEncC_pbLeaseCheckpointC (c : LeaseCheckpointC) : pbEncC (pbLeaseCheckpointC (GF := GF)) c = leaseCheckpointEnc c := rfl
@[simp] theorem pbLeaseCheckpointC_ty : (pbLeaseCheckpointC (GF := GF)).data.ty = etcdserverpb.LeaseCheckpoint.ty := rfl
@[simp] theorem pbLeaseCheckpointC_roC : (pbLeaseCheckpointC (GF := GF)).data.roC = leaseCheckpointRoC := rfl
@[simp] theorem pbLeaseCheckpointC_size : (pbLeaseCheckpointC (GF := GF)).data.size = leaseCheckpointSize := rfl
@[simp] theorem pbLeaseCheckpointC_decC (l : Loc) (c : LeaseCheckpointC) :
    (pbLeaseCheckpointC (GF := GF)).data.decC l c = leaseCheckpointOwnC l c := rfl
@[simp] theorem pbLeaseCheckpointC_blank (l : Loc) :
    (pbLeaseCheckpointC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.LeaseCheckpoint)) := rfl
theorem pbLeaseCheckpointC_ufValid (c : LeaseCheckpointC) :
    (pbLeaseCheckpointC (GF := GF)).data.ufValid c ↔ ufWire leaseCheckpointSchema c.uf := by
  simp [PbModelC.ufValid, pbLeaseCheckpointC, pbLeaseCheckpointM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `LeaseCheckpoint`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem leaseCheckpointOwnC_intro (l : Loc) (v : etcdserverpb.LeaseCheckpoint) (du : DFrac)
    (uf : List w8) (hu : ufWire leaseCheckpointSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      leaseCheckpointOwnC (GF := GF) l
        ⟨v.ID', v.Remaining_TTL', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold leaseCheckpointOwnC leaseCheckpointOwnAt leaseCheckpointOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem leaseCheckpointOwnC_any (l : Loc) (c : LeaseCheckpointC) : leaseCheckpointOwnC (GF := GF) l c ⊢ leaseCheckpointAny l := by
  unfold leaseCheckpointOwnC leaseCheckpointOwnAt leaseCheckpointAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem leaseCheckpointOwnC_uf (l : Loc) (c : LeaseCheckpointC) :
    leaseCheckpointOwnC (GF := GF) l c ⊢ ⌜ufWire leaseCheckpointSchema c.uf⌝ := by
  unfold leaseCheckpointOwnC leaseCheckpointOwnAt leaseCheckpointOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2.2

open Iris.ProofMode in
theorem leaseCheckpointOwnAt_ownC (l : Loc) (c : LeaseCheckpointC) (sc : w32) :
    leaseCheckpointOwnAt (GF := GF) l c sc ⊢ leaseCheckpointOwnC l c := by
  unfold leaseCheckpointOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*LeaseCheckpoint` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def leaseCheckpointDecSt (l : Loc) (c : LeaseCheckpointC) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseCheckpoint,
    l ↦ v ∗ ⌜v.ID' = c.id ∧ v.Remaining_TTL' = c.remainingTTL⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem leaseCheckpointDecSt_own (l : Loc) (c : LeaseCheckpointC) (hu : ufWire leaseCheckpointSchema c.uf) :
    leaseCheckpointDecSt (GF := GF) l c ⊢ leaseCheckpointOwnC l c := by
  unfold leaseCheckpointDecSt leaseCheckpointOwnC leaseCheckpointOwnAt leaseCheckpointOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs.1, Hs.2, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem leaseCheckpointDecSt_any (l : Loc) (c : LeaseCheckpointC) : leaseCheckpointDecSt (GF := GF) l c ⊢ leaseCheckpointAny l := by
  unfold leaseCheckpointDecSt leaseCheckpointAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
