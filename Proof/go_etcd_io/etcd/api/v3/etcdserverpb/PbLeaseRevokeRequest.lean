/-
**`etcdserverpb.LeaseRevokeRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without message fields): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbLeaseRevokeReqC`, and its owned predicates `pbLeaseRevokeReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbLeaseRevokeReqC` and `PbOwnedOk pbLeaseRevokeReqC pbLeaseRevokeReqO` are proved (`PbLeaseRevokeRequestCodecOk.lean`).

- **Frozen** (`leaseRevokeReqRoC l c`): the visible fields `↦□` (`leaseRevokeReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `leaseRevokeReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`leaseRevokeReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`leaseRevokeReqOwnC_intro`).
- **Decoded** (`leaseRevokeReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `leaseRevokeReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseRevokeRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.LeaseRevokeRequest :=
  ⟨etcdserverpb.LeaseRevokeRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*LeaseRevokeRequest`'s visible fields at `dq`**. -/
def leaseRevokeReqFields (l : Loc) (dq : DFrac) (c : LeaseRevokeReqC) : IProp GF :=
  iprop(l.[etcdserverpb.LeaseRevokeRequest, go!"ID"] ↦{dq} c.id)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def leaseRevokeReqCells (l : Loc) (c : LeaseRevokeReqC) : IProp GF :=
  leaseRevokeReqFields l DFrac.discard c

instance leaseRevokeReqFields_persistent (l : Loc) (c : LeaseRevokeReqC) :
    Persistent (leaseRevokeReqFields (GF := GF) l DFrac.discard  c) := by
  unfold leaseRevokeReqFields; infer_instance

instance leaseRevokeReqCells_persistent (l : Loc) (c : LeaseRevokeReqC) : Persistent (leaseRevokeReqCells (GF := GF) l c) := by
  unfold leaseRevokeReqCells; infer_instance

instance leaseRevokeReqCells_timeless (l : Loc) (c : LeaseRevokeReqC) : Timeless (leaseRevokeReqCells (GF := GF) l c) := by
  unfold leaseRevokeReqCells leaseRevokeReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem leaseRevokeReqCells_agree (l : Loc) (c1 c2 : LeaseRevokeReqC) :
    leaseRevokeReqCells (GF := GF) l c1 ⊢ leaseRevokeReqCells l c2 -∗ ⌜c1.id = c2.id⌝ := by
  unfold leaseRevokeReqCells leaseRevokeReqFields
  iintro HF1 HF1'
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ipureintro; exact h1

theorem leaseRevokeReqSize_congr (c1 c2 : LeaseRevokeReqC) (h : c1.id = c2.id) (hu : c1.uf = c2.uf) :
    leaseRevokeReqSize c1 = leaseRevokeReqSize c2 := by
  have h1 := h
  unfold leaseRevokeReqSize
  rw [h1, hu]

end defs

open Iris.ProofMode in
/-- **`LeaseRevokeRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_leaseRevokeReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.LeaseRevokeRequest where
  cells l uf n := iprop(∃ c : LeaseRevokeReqC, leaseRevokeReqCells l c ∗ ⌜c.uf = uf ∧ leaseRevokeReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := leaseRevokeReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact leaseRevokeReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_leaseRevokeReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.LeaseRevokeRequest l uf n =
      iprop(∃ c : LeaseRevokeReqC, leaseRevokeReqCells l c ∗ ⌜c.uf = uf ∧ leaseRevokeReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*LeaseRevokeRequest` holding exactly `c`** (see the file header). -/
def leaseRevokeReqRoC (l : Loc) (c : LeaseRevokeReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ leaseRevokeReqCells l c ∗ pbMsg etcdserverpb.LeaseRevokeRequest l c.uf ∗ ⌜ufWire leaseRevokeReqSchema c.uf⌝)

instance leaseRevokeReqRoC_persistent (l : Loc) (c : LeaseRevokeReqC) : Persistent (leaseRevokeReqRoC (GF := GF) l c) := by
  unfold leaseRevokeReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbLeaseRevokeReqC`'s `PbCodecOk` witness). -/
def leaseRevokeReqFresh (l : Loc) (c : LeaseRevokeReqC) : IProp GF :=
  pbFresh etcdserverpb.LeaseRevokeRequest l c.uf (leaseRevokeReqSize c)

instance leaseRevokeReqFresh_persistent (l : Loc) (c : LeaseRevokeReqC) : Persistent (leaseRevokeReqFresh (GF := GF) l c) := by
  unfold leaseRevokeReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `LeaseRevokeRequest`'s visible fields are its carrier at its size. -/
theorem leaseRevokeReqRoC_cells (l : Loc) (c : LeaseRevokeReqC) :
    leaseRevokeReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.LeaseRevokeRequest l c.uf (leaseRevokeReqSize c) := by
  rw [pbCells_leaseRevokeReq]
  unfold leaseRevokeReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def leaseRevokeReqOwnV (v : etcdserverpb.LeaseRevokeRequest) (c : LeaseRevokeReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.ID' = c.id ∧ ufWire leaseRevokeReqSchema c.uf⌝)

/-- **An owned `*LeaseRevokeRequest` holding `c`, its size cache `sc`.** -/
def leaseRevokeReqOwnAt (l : Loc) (c : LeaseRevokeReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseRevokeRequest, l ↦ v ∗ leaseRevokeReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*LeaseRevokeRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def leaseRevokeReqOwnC (l : Loc) (c : LeaseRevokeReqC) : IProp GF := iprop(∃ sc, leaseRevokeReqOwnAt l c sc)

/-- Any owned `*LeaseRevokeRequest` (`PbOwned`'s `anyC`). -/
def leaseRevokeReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.LeaseRevokeRequest, l ↦ v)

/-- **The store of a `LeaseRevokeRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def leaseRevokeReqTree (m : LeaseRevokeReqC) : VTree :=
  .strct etcdserverpb.LeaseRevokeRequest.ty
    [(go!"ID", go.int64)]
    [.leaf #m.id]

open Iris.ProofMode in
/-- **`LeaseRevokeRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbLeaseRevokeReqM : PbModelC GF where
  ty := etcdserverpb.LeaseRevokeRequest.ty
  M := LeaseRevokeReqC
  ro l m := iprop(∃ c, leaseRevokeReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := leaseRevokeReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseRevokeRequest))
  dec l m := iprop(∃ c, leaseRevokeReqOwnC l c ∗ ⌜id c = m⌝)
  C := LeaseRevokeReqC
  roC := leaseRevokeReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(leaseRevokeReqSchema, c.uf)]
  size := leaseRevokeReqSize
  tree := leaseRevokeReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold leaseRevokeReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := leaseRevokeReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`LeaseRevokeRequest`'s encoder**: `leaseRevokeReqEnc`, whose `enc_ok` is the round trip with `leaseRevokeReqEnc_length` (a
theorem: no axiom). -/
def pbLeaseRevokeReqC : PbTypeC GF where
  data := pbLeaseRevokeReqM
  encd := { enc := leaseRevokeReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := leaseRevokeReqEnc_length c
              have hs' : leaseRevokeReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show leaseRevokeReqDecodeC (leaseRevokeReqEnc c) = some c
              exact leaseRevokeReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`LeaseRevokeRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbLeaseRevokeReqO : PbOwned (pbLeaseRevokeReqC (GF := GF)) where
  ownC := leaseRevokeReqOwnC
  ownCFresh l c := leaseRevokeReqOwnAt l c (cacheStore (leaseRevokeReqSize c))
  anyC := leaseRevokeReqAny

@[simp] theorem pbEncC_pbLeaseRevokeReqC (c : LeaseRevokeReqC) : pbEncC (pbLeaseRevokeReqC (GF := GF)) c = leaseRevokeReqEnc c := rfl
@[simp] theorem pbLeaseRevokeReqC_ty : (pbLeaseRevokeReqC (GF := GF)).data.ty = etcdserverpb.LeaseRevokeRequest.ty := rfl
@[simp] theorem pbLeaseRevokeReqC_roC : (pbLeaseRevokeReqC (GF := GF)).data.roC = leaseRevokeReqRoC := rfl
@[simp] theorem pbLeaseRevokeReqC_size : (pbLeaseRevokeReqC (GF := GF)).data.size = leaseRevokeReqSize := rfl
@[simp] theorem pbLeaseRevokeReqC_decC (l : Loc) (c : LeaseRevokeReqC) :
    (pbLeaseRevokeReqC (GF := GF)).data.decC l c = leaseRevokeReqOwnC l c := rfl
@[simp] theorem pbLeaseRevokeReqC_blank (l : Loc) :
    (pbLeaseRevokeReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.LeaseRevokeRequest)) := rfl
theorem pbLeaseRevokeReqC_ufValid (c : LeaseRevokeReqC) :
    (pbLeaseRevokeReqC (GF := GF)).data.ufValid c ↔ ufWire leaseRevokeReqSchema c.uf := by
  simp [PbModelC.ufValid, pbLeaseRevokeReqC, pbLeaseRevokeReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `LeaseRevokeRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem leaseRevokeReqOwnC_intro (l : Loc) (v : etcdserverpb.LeaseRevokeRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire leaseRevokeReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      leaseRevokeReqOwnC (GF := GF) l
        ⟨v.ID', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold leaseRevokeReqOwnC leaseRevokeReqOwnAt leaseRevokeReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem leaseRevokeReqOwnC_any (l : Loc) (c : LeaseRevokeReqC) : leaseRevokeReqOwnC (GF := GF) l c ⊢ leaseRevokeReqAny l := by
  unfold leaseRevokeReqOwnC leaseRevokeReqOwnAt leaseRevokeReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem leaseRevokeReqOwnC_uf (l : Loc) (c : LeaseRevokeReqC) :
    leaseRevokeReqOwnC (GF := GF) l c ⊢ ⌜ufWire leaseRevokeReqSchema c.uf⌝ := by
  unfold leaseRevokeReqOwnC leaseRevokeReqOwnAt leaseRevokeReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem leaseRevokeReqOwnAt_ownC (l : Loc) (c : LeaseRevokeReqC) (sc : w32) :
    leaseRevokeReqOwnAt (GF := GF) l c sc ⊢ leaseRevokeReqOwnC l c := by
  unfold leaseRevokeReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*LeaseRevokeRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def leaseRevokeReqDecSt (l : Loc) (c : LeaseRevokeReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseRevokeRequest,
    l ↦ v ∗ ⌜v.ID' = c.id⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem leaseRevokeReqDecSt_own (l : Loc) (c : LeaseRevokeReqC) (hu : ufWire leaseRevokeReqSchema c.uf) :
    leaseRevokeReqDecSt (GF := GF) l c ⊢ leaseRevokeReqOwnC l c := by
  unfold leaseRevokeReqDecSt leaseRevokeReqOwnC leaseRevokeReqOwnAt leaseRevokeReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem leaseRevokeReqDecSt_any (l : Loc) (c : LeaseRevokeReqC) : leaseRevokeReqDecSt (GF := GF) l c ⊢ leaseRevokeReqAny l := by
  unfold leaseRevokeReqDecSt leaseRevokeReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
