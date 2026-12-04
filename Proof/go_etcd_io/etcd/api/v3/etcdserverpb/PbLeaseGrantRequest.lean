/-
**`etcdserverpb.LeaseGrantRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without message fields): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbLeaseGrantReqC`, and its owned predicates `pbLeaseGrantReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbLeaseGrantReqC` and `PbOwnedOk pbLeaseGrantReqC pbLeaseGrantReqO` are proved (`PbLeaseGrantRequestCodecOk.lean`).

- **Frozen** (`leaseGrantReqRoC l c`): the visible fields `↦□` (`leaseGrantReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `leaseGrantReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`leaseGrantReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`leaseGrantReqOwnC_intro`).
- **Decoded** (`leaseGrantReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `leaseGrantReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseGrantRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.LeaseGrantRequest :=
  ⟨etcdserverpb.LeaseGrantRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*LeaseGrantRequest`'s visible fields at `dq`**. -/
def leaseGrantReqFields (l : Loc) (dq : DFrac) (c : LeaseGrantReqC) : IProp GF :=
  iprop(l.[etcdserverpb.LeaseGrantRequest, go!"TTL"] ↦{dq} c.ttl ∗
    l.[etcdserverpb.LeaseGrantRequest, go!"ID"] ↦{dq} c.id)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def leaseGrantReqCells (l : Loc) (c : LeaseGrantReqC) : IProp GF :=
  leaseGrantReqFields l DFrac.discard c

instance leaseGrantReqFields_persistent (l : Loc) (c : LeaseGrantReqC) :
    Persistent (leaseGrantReqFields (GF := GF) l DFrac.discard  c) := by
  unfold leaseGrantReqFields; infer_instance

instance leaseGrantReqCells_persistent (l : Loc) (c : LeaseGrantReqC) : Persistent (leaseGrantReqCells (GF := GF) l c) := by
  unfold leaseGrantReqCells; infer_instance

instance leaseGrantReqCells_timeless (l : Loc) (c : LeaseGrantReqC) : Timeless (leaseGrantReqCells (GF := GF) l c) := by
  unfold leaseGrantReqCells leaseGrantReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem leaseGrantReqCells_agree (l : Loc) (c1 c2 : LeaseGrantReqC) :
    leaseGrantReqCells (GF := GF) l c1 ⊢ leaseGrantReqCells l c2 -∗ ⌜c1.ttl = c2.ttl ∧ c1.id = c2.id⌝ := by
  unfold leaseGrantReqCells leaseGrantReqFields
  iintro ⟨HF1, HF2⟩ ⟨HF1', HF2'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ipureintro; exact ⟨h1, h2⟩

theorem leaseGrantReqSize_congr (c1 c2 : LeaseGrantReqC) (h : c1.ttl = c2.ttl ∧ c1.id = c2.id) (hu : c1.uf = c2.uf) :
    leaseGrantReqSize c1 = leaseGrantReqSize c2 := by
  obtain ⟨h1, h2⟩ := h
  unfold leaseGrantReqSize
  rw [h1, h2, hu]

end defs

open Iris.ProofMode in
/-- **`LeaseGrantRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_leaseGrantReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.LeaseGrantRequest where
  cells l uf n := iprop(∃ c : LeaseGrantReqC, leaseGrantReqCells l c ∗ ⌜c.uf = uf ∧ leaseGrantReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := leaseGrantReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact leaseGrantReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_leaseGrantReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.LeaseGrantRequest l uf n =
      iprop(∃ c : LeaseGrantReqC, leaseGrantReqCells l c ∗ ⌜c.uf = uf ∧ leaseGrantReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*LeaseGrantRequest` holding exactly `c`** (see the file header). -/
def leaseGrantReqRoC (l : Loc) (c : LeaseGrantReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ leaseGrantReqCells l c ∗ pbMsg etcdserverpb.LeaseGrantRequest l c.uf ∗ ⌜ufWire leaseGrantReqSchema c.uf⌝)

instance leaseGrantReqRoC_persistent (l : Loc) (c : LeaseGrantReqC) : Persistent (leaseGrantReqRoC (GF := GF) l c) := by
  unfold leaseGrantReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbLeaseGrantReqC`'s `PbCodecOk` witness). -/
def leaseGrantReqFresh (l : Loc) (c : LeaseGrantReqC) : IProp GF :=
  pbFresh etcdserverpb.LeaseGrantRequest l c.uf (leaseGrantReqSize c)

instance leaseGrantReqFresh_persistent (l : Loc) (c : LeaseGrantReqC) : Persistent (leaseGrantReqFresh (GF := GF) l c) := by
  unfold leaseGrantReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `LeaseGrantRequest`'s visible fields are its carrier at its size. -/
theorem leaseGrantReqRoC_cells (l : Loc) (c : LeaseGrantReqC) :
    leaseGrantReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.LeaseGrantRequest l c.uf (leaseGrantReqSize c) := by
  rw [pbCells_leaseGrantReq]
  unfold leaseGrantReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def leaseGrantReqOwnV (v : etcdserverpb.LeaseGrantRequest) (c : LeaseGrantReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.TTL' = c.ttl ∧ v.ID' = c.id ∧ ufWire leaseGrantReqSchema c.uf⌝)

/-- **An owned `*LeaseGrantRequest` holding `c`, its size cache `sc`.** -/
def leaseGrantReqOwnAt (l : Loc) (c : LeaseGrantReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseGrantRequest, l ↦ v ∗ leaseGrantReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*LeaseGrantRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def leaseGrantReqOwnC (l : Loc) (c : LeaseGrantReqC) : IProp GF := iprop(∃ sc, leaseGrantReqOwnAt l c sc)

/-- Any owned `*LeaseGrantRequest` (`PbOwned`'s `anyC`). -/
def leaseGrantReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.LeaseGrantRequest, l ↦ v)

/-- **The store of a `LeaseGrantRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def leaseGrantReqTree (m : LeaseGrantReqC) : VTree :=
  .strct etcdserverpb.LeaseGrantRequest.ty
    [(go!"TTL", go.int64), (go!"ID", go.int64)]
    [.leaf #m.ttl, .leaf #m.id]

open Iris.ProofMode in
/-- **`LeaseGrantRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbLeaseGrantReqM : PbModelC GF where
  ty := etcdserverpb.LeaseGrantRequest.ty
  M := LeaseGrantReqC
  ro l m := iprop(∃ c, leaseGrantReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := leaseGrantReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseGrantRequest))
  dec l m := iprop(∃ c, leaseGrantReqOwnC l c ∗ ⌜id c = m⌝)
  C := LeaseGrantReqC
  roC := leaseGrantReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(leaseGrantReqSchema, c.uf)]
  size := leaseGrantReqSize
  tree := leaseGrantReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold leaseGrantReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := leaseGrantReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`LeaseGrantRequest`'s encoder**: `leaseGrantReqEnc`, whose `enc_ok` is the round trip with `leaseGrantReqEnc_length` (a
theorem: no axiom). -/
def pbLeaseGrantReqC : PbTypeC GF where
  data := pbLeaseGrantReqM
  encd := { enc := leaseGrantReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := leaseGrantReqEnc_length c
              have hs' : leaseGrantReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show leaseGrantReqDecodeC (leaseGrantReqEnc c) = some c
              exact leaseGrantReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`LeaseGrantRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbLeaseGrantReqO : PbOwned (pbLeaseGrantReqC (GF := GF)) where
  ownC := leaseGrantReqOwnC
  ownCFresh l c := leaseGrantReqOwnAt l c (cacheStore (leaseGrantReqSize c))
  anyC := leaseGrantReqAny

@[simp] theorem pbEncC_pbLeaseGrantReqC (c : LeaseGrantReqC) : pbEncC (pbLeaseGrantReqC (GF := GF)) c = leaseGrantReqEnc c := rfl
@[simp] theorem pbLeaseGrantReqC_ty : (pbLeaseGrantReqC (GF := GF)).data.ty = etcdserverpb.LeaseGrantRequest.ty := rfl
@[simp] theorem pbLeaseGrantReqC_roC : (pbLeaseGrantReqC (GF := GF)).data.roC = leaseGrantReqRoC := rfl
@[simp] theorem pbLeaseGrantReqC_size : (pbLeaseGrantReqC (GF := GF)).data.size = leaseGrantReqSize := rfl
@[simp] theorem pbLeaseGrantReqC_decC (l : Loc) (c : LeaseGrantReqC) :
    (pbLeaseGrantReqC (GF := GF)).data.decC l c = leaseGrantReqOwnC l c := rfl
@[simp] theorem pbLeaseGrantReqC_blank (l : Loc) :
    (pbLeaseGrantReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.LeaseGrantRequest)) := rfl
theorem pbLeaseGrantReqC_ufValid (c : LeaseGrantReqC) :
    (pbLeaseGrantReqC (GF := GF)).data.ufValid c ↔ ufWire leaseGrantReqSchema c.uf := by
  simp [PbModelC.ufValid, pbLeaseGrantReqC, pbLeaseGrantReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `LeaseGrantRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem leaseGrantReqOwnC_intro (l : Loc) (v : etcdserverpb.LeaseGrantRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire leaseGrantReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      leaseGrantReqOwnC (GF := GF) l
        ⟨v.TTL', v.ID', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold leaseGrantReqOwnC leaseGrantReqOwnAt leaseGrantReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem leaseGrantReqOwnC_any (l : Loc) (c : LeaseGrantReqC) : leaseGrantReqOwnC (GF := GF) l c ⊢ leaseGrantReqAny l := by
  unfold leaseGrantReqOwnC leaseGrantReqOwnAt leaseGrantReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem leaseGrantReqOwnC_uf (l : Loc) (c : LeaseGrantReqC) :
    leaseGrantReqOwnC (GF := GF) l c ⊢ ⌜ufWire leaseGrantReqSchema c.uf⌝ := by
  unfold leaseGrantReqOwnC leaseGrantReqOwnAt leaseGrantReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2.2

open Iris.ProofMode in
theorem leaseGrantReqOwnAt_ownC (l : Loc) (c : LeaseGrantReqC) (sc : w32) :
    leaseGrantReqOwnAt (GF := GF) l c sc ⊢ leaseGrantReqOwnC l c := by
  unfold leaseGrantReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*LeaseGrantRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def leaseGrantReqDecSt (l : Loc) (c : LeaseGrantReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseGrantRequest,
    l ↦ v ∗ ⌜v.TTL' = c.ttl ∧ v.ID' = c.id⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem leaseGrantReqDecSt_own (l : Loc) (c : LeaseGrantReqC) (hu : ufWire leaseGrantReqSchema c.uf) :
    leaseGrantReqDecSt (GF := GF) l c ⊢ leaseGrantReqOwnC l c := by
  unfold leaseGrantReqDecSt leaseGrantReqOwnC leaseGrantReqOwnAt leaseGrantReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs.1, Hs.2, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem leaseGrantReqDecSt_any (l : Loc) (c : LeaseGrantReqC) : leaseGrantReqDecSt (GF := GF) l c ⊢ leaseGrantReqAny l := by
  unfold leaseGrantReqDecSt leaseGrantReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
