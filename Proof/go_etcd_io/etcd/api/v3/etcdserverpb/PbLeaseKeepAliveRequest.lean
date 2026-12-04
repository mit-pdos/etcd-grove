/-
**`etcdserverpb.LeaseKeepAliveRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without message fields): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbLeaseKeepAliveReqC`, and its owned predicates `pbLeaseKeepAliveReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbLeaseKeepAliveReqC` and `PbOwnedOk pbLeaseKeepAliveReqC pbLeaseKeepAliveReqO` are proved (`PbLeaseKeepAliveRequestCodecOk.lean`).

- **Frozen** (`leaseKeepAliveReqRoC l c`): the visible fields `↦□` (`leaseKeepAliveReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `leaseKeepAliveReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`leaseKeepAliveReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`leaseKeepAliveReqOwnC_intro`).
- **Decoded** (`leaseKeepAliveReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `leaseKeepAliveReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.LeaseKeepAliveRequest :=
  ⟨etcdserverpb.LeaseKeepAliveRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*LeaseKeepAliveRequest`'s visible fields at `dq`**. -/
def leaseKeepAliveReqFields (l : Loc) (dq : DFrac) (c : LeaseKeepAliveReqC) : IProp GF :=
  iprop(l.[etcdserverpb.LeaseKeepAliveRequest, go!"ID"] ↦{dq} c.id)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def leaseKeepAliveReqCells (l : Loc) (c : LeaseKeepAliveReqC) : IProp GF :=
  leaseKeepAliveReqFields l DFrac.discard c

instance leaseKeepAliveReqFields_persistent (l : Loc) (c : LeaseKeepAliveReqC) :
    Persistent (leaseKeepAliveReqFields (GF := GF) l DFrac.discard  c) := by
  unfold leaseKeepAliveReqFields; infer_instance

instance leaseKeepAliveReqCells_persistent (l : Loc) (c : LeaseKeepAliveReqC) : Persistent (leaseKeepAliveReqCells (GF := GF) l c) := by
  unfold leaseKeepAliveReqCells; infer_instance

instance leaseKeepAliveReqCells_timeless (l : Loc) (c : LeaseKeepAliveReqC) : Timeless (leaseKeepAliveReqCells (GF := GF) l c) := by
  unfold leaseKeepAliveReqCells leaseKeepAliveReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem leaseKeepAliveReqCells_agree (l : Loc) (c1 c2 : LeaseKeepAliveReqC) :
    leaseKeepAliveReqCells (GF := GF) l c1 ⊢ leaseKeepAliveReqCells l c2 -∗ ⌜c1.id = c2.id⌝ := by
  unfold leaseKeepAliveReqCells leaseKeepAliveReqFields
  iintro HF1 HF1'
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ipureintro; exact h1

theorem leaseKeepAliveReqSize_congr (c1 c2 : LeaseKeepAliveReqC) (h : c1.id = c2.id) (hu : c1.uf = c2.uf) :
    leaseKeepAliveReqSize c1 = leaseKeepAliveReqSize c2 := by
  have h1 := h
  unfold leaseKeepAliveReqSize
  rw [h1, hu]

end defs

open Iris.ProofMode in
/-- **`LeaseKeepAliveRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_leaseKeepAliveReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.LeaseKeepAliveRequest where
  cells l uf n := iprop(∃ c : LeaseKeepAliveReqC, leaseKeepAliveReqCells l c ∗ ⌜c.uf = uf ∧ leaseKeepAliveReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := leaseKeepAliveReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact leaseKeepAliveReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_leaseKeepAliveReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.LeaseKeepAliveRequest l uf n =
      iprop(∃ c : LeaseKeepAliveReqC, leaseKeepAliveReqCells l c ∗ ⌜c.uf = uf ∧ leaseKeepAliveReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*LeaseKeepAliveRequest` holding exactly `c`** (see the file header). -/
def leaseKeepAliveReqRoC (l : Loc) (c : LeaseKeepAliveReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ leaseKeepAliveReqCells l c ∗ pbMsg etcdserverpb.LeaseKeepAliveRequest l c.uf ∗ ⌜ufWire leaseKeepAliveReqSchema c.uf⌝)

instance leaseKeepAliveReqRoC_persistent (l : Loc) (c : LeaseKeepAliveReqC) : Persistent (leaseKeepAliveReqRoC (GF := GF) l c) := by
  unfold leaseKeepAliveReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbLeaseKeepAliveReqC`'s `PbCodecOk` witness). -/
def leaseKeepAliveReqFresh (l : Loc) (c : LeaseKeepAliveReqC) : IProp GF :=
  pbFresh etcdserverpb.LeaseKeepAliveRequest l c.uf (leaseKeepAliveReqSize c)

instance leaseKeepAliveReqFresh_persistent (l : Loc) (c : LeaseKeepAliveReqC) : Persistent (leaseKeepAliveReqFresh (GF := GF) l c) := by
  unfold leaseKeepAliveReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `LeaseKeepAliveRequest`'s visible fields are its carrier at its size. -/
theorem leaseKeepAliveReqRoC_cells (l : Loc) (c : LeaseKeepAliveReqC) :
    leaseKeepAliveReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.LeaseKeepAliveRequest l c.uf (leaseKeepAliveReqSize c) := by
  rw [pbCells_leaseKeepAliveReq]
  unfold leaseKeepAliveReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def leaseKeepAliveReqOwnV (v : etcdserverpb.LeaseKeepAliveRequest) (c : LeaseKeepAliveReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.ID' = c.id ∧ ufWire leaseKeepAliveReqSchema c.uf⌝)

/-- **An owned `*LeaseKeepAliveRequest` holding `c`, its size cache `sc`.** -/
def leaseKeepAliveReqOwnAt (l : Loc) (c : LeaseKeepAliveReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseKeepAliveRequest, l ↦ v ∗ leaseKeepAliveReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*LeaseKeepAliveRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def leaseKeepAliveReqOwnC (l : Loc) (c : LeaseKeepAliveReqC) : IProp GF := iprop(∃ sc, leaseKeepAliveReqOwnAt l c sc)

/-- Any owned `*LeaseKeepAliveRequest` (`PbOwned`'s `anyC`). -/
def leaseKeepAliveReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.LeaseKeepAliveRequest, l ↦ v)

/-- **The store of a `LeaseKeepAliveRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def leaseKeepAliveReqTree (m : LeaseKeepAliveReqC) : VTree :=
  .strct etcdserverpb.LeaseKeepAliveRequest.ty
    [(go!"ID", go.int64)]
    [.leaf #m.id]

open Iris.ProofMode in
/-- **`LeaseKeepAliveRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbLeaseKeepAliveReqM : PbModelC GF where
  ty := etcdserverpb.LeaseKeepAliveRequest.ty
  M := LeaseKeepAliveReqC
  ro l m := iprop(∃ c, leaseKeepAliveReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := leaseKeepAliveReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseKeepAliveRequest))
  dec l m := iprop(∃ c, leaseKeepAliveReqOwnC l c ∗ ⌜id c = m⌝)
  C := LeaseKeepAliveReqC
  roC := leaseKeepAliveReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(leaseKeepAliveReqSchema, c.uf)]
  size := leaseKeepAliveReqSize
  tree := leaseKeepAliveReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold leaseKeepAliveReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := leaseKeepAliveReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`LeaseKeepAliveRequest`'s encoder**: `leaseKeepAliveReqEnc`, whose `enc_ok` is the round trip with `leaseKeepAliveReqEnc_length` (a
theorem: no axiom). -/
def pbLeaseKeepAliveReqC : PbTypeC GF where
  data := pbLeaseKeepAliveReqM
  encd := { enc := leaseKeepAliveReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := leaseKeepAliveReqEnc_length c
              have hs' : leaseKeepAliveReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show leaseKeepAliveReqDecodeC (leaseKeepAliveReqEnc c) = some c
              exact leaseKeepAliveReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`LeaseKeepAliveRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbLeaseKeepAliveReqO : PbOwned (pbLeaseKeepAliveReqC (GF := GF)) where
  ownC := leaseKeepAliveReqOwnC
  ownCFresh l c := leaseKeepAliveReqOwnAt l c (cacheStore (leaseKeepAliveReqSize c))
  anyC := leaseKeepAliveReqAny

@[simp] theorem pbEncC_pbLeaseKeepAliveReqC (c : LeaseKeepAliveReqC) : pbEncC (pbLeaseKeepAliveReqC (GF := GF)) c = leaseKeepAliveReqEnc c := rfl
@[simp] theorem pbLeaseKeepAliveReqC_ty : (pbLeaseKeepAliveReqC (GF := GF)).data.ty = etcdserverpb.LeaseKeepAliveRequest.ty := rfl
@[simp] theorem pbLeaseKeepAliveReqC_roC : (pbLeaseKeepAliveReqC (GF := GF)).data.roC = leaseKeepAliveReqRoC := rfl
@[simp] theorem pbLeaseKeepAliveReqC_size : (pbLeaseKeepAliveReqC (GF := GF)).data.size = leaseKeepAliveReqSize := rfl
@[simp] theorem pbLeaseKeepAliveReqC_decC (l : Loc) (c : LeaseKeepAliveReqC) :
    (pbLeaseKeepAliveReqC (GF := GF)).data.decC l c = leaseKeepAliveReqOwnC l c := rfl
@[simp] theorem pbLeaseKeepAliveReqC_blank (l : Loc) :
    (pbLeaseKeepAliveReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.LeaseKeepAliveRequest)) := rfl
theorem pbLeaseKeepAliveReqC_ufValid (c : LeaseKeepAliveReqC) :
    (pbLeaseKeepAliveReqC (GF := GF)).data.ufValid c ↔ ufWire leaseKeepAliveReqSchema c.uf := by
  simp [PbModelC.ufValid, pbLeaseKeepAliveReqC, pbLeaseKeepAliveReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `LeaseKeepAliveRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem leaseKeepAliveReqOwnC_intro (l : Loc) (v : etcdserverpb.LeaseKeepAliveRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire leaseKeepAliveReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      leaseKeepAliveReqOwnC (GF := GF) l
        ⟨v.ID', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold leaseKeepAliveReqOwnC leaseKeepAliveReqOwnAt leaseKeepAliveReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem leaseKeepAliveReqOwnC_any (l : Loc) (c : LeaseKeepAliveReqC) : leaseKeepAliveReqOwnC (GF := GF) l c ⊢ leaseKeepAliveReqAny l := by
  unfold leaseKeepAliveReqOwnC leaseKeepAliveReqOwnAt leaseKeepAliveReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem leaseKeepAliveReqOwnC_uf (l : Loc) (c : LeaseKeepAliveReqC) :
    leaseKeepAliveReqOwnC (GF := GF) l c ⊢ ⌜ufWire leaseKeepAliveReqSchema c.uf⌝ := by
  unfold leaseKeepAliveReqOwnC leaseKeepAliveReqOwnAt leaseKeepAliveReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem leaseKeepAliveReqOwnAt_ownC (l : Loc) (c : LeaseKeepAliveReqC) (sc : w32) :
    leaseKeepAliveReqOwnAt (GF := GF) l c sc ⊢ leaseKeepAliveReqOwnC l c := by
  unfold leaseKeepAliveReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*LeaseKeepAliveRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def leaseKeepAliveReqDecSt (l : Loc) (c : LeaseKeepAliveReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseKeepAliveRequest,
    l ↦ v ∗ ⌜v.ID' = c.id⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem leaseKeepAliveReqDecSt_own (l : Loc) (c : LeaseKeepAliveReqC) (hu : ufWire leaseKeepAliveReqSchema c.uf) :
    leaseKeepAliveReqDecSt (GF := GF) l c ⊢ leaseKeepAliveReqOwnC l c := by
  unfold leaseKeepAliveReqDecSt leaseKeepAliveReqOwnC leaseKeepAliveReqOwnAt leaseKeepAliveReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem leaseKeepAliveReqDecSt_any (l : Loc) (c : LeaseKeepAliveReqC) : leaseKeepAliveReqDecSt (GF := GF) l c ⊢ leaseKeepAliveReqAny l := by
  unfold leaseKeepAliveReqDecSt leaseKeepAliveReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
