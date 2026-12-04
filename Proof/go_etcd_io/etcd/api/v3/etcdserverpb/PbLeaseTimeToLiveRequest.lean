/-
**`etcdserverpb.LeaseTimeToLiveRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without message fields): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbLeaseTTLReqC`, and its owned predicates `pbLeaseTTLReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbLeaseTTLReqC` and `PbOwnedOk pbLeaseTTLReqC pbLeaseTTLReqO` are proved (`PbLeaseTimeToLiveRequestCodecOk.lean`).

- **Frozen** (`leaseTTLReqRoC l c`): the visible fields `↦□` (`leaseTTLReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `leaseTTLReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`leaseTTLReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`leaseTTLReqOwnC_intro`).
- **Decoded** (`leaseTTLReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `leaseTTLReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.LeaseTimeToLiveRequest :=
  ⟨etcdserverpb.LeaseTimeToLiveRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*LeaseTimeToLiveRequest`'s visible fields at `dq`**. -/
def leaseTTLReqFields (l : Loc) (dq : DFrac) (c : LeaseTTLReqC) : IProp GF :=
  iprop(l.[etcdserverpb.LeaseTimeToLiveRequest, go!"ID"] ↦{dq} c.id ∗
    l.[etcdserverpb.LeaseTimeToLiveRequest, go!"Keys"] ↦{dq} c.keys)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def leaseTTLReqCells (l : Loc) (c : LeaseTTLReqC) : IProp GF :=
  leaseTTLReqFields l DFrac.discard c

instance leaseTTLReqFields_persistent (l : Loc) (c : LeaseTTLReqC) :
    Persistent (leaseTTLReqFields (GF := GF) l DFrac.discard  c) := by
  unfold leaseTTLReqFields; infer_instance

instance leaseTTLReqCells_persistent (l : Loc) (c : LeaseTTLReqC) : Persistent (leaseTTLReqCells (GF := GF) l c) := by
  unfold leaseTTLReqCells; infer_instance

instance leaseTTLReqCells_timeless (l : Loc) (c : LeaseTTLReqC) : Timeless (leaseTTLReqCells (GF := GF) l c) := by
  unfold leaseTTLReqCells leaseTTLReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem leaseTTLReqCells_agree (l : Loc) (c1 c2 : LeaseTTLReqC) :
    leaseTTLReqCells (GF := GF) l c1 ⊢ leaseTTLReqCells l c2 -∗ ⌜c1.id = c2.id ∧ c1.keys = c2.keys⌝ := by
  unfold leaseTTLReqCells leaseTTLReqFields
  iintro ⟨HF1, HF2⟩ ⟨HF1', HF2'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ipureintro; exact ⟨h1, h2⟩

theorem leaseTTLReqSize_congr (c1 c2 : LeaseTTLReqC) (h : c1.id = c2.id ∧ c1.keys = c2.keys) (hu : c1.uf = c2.uf) :
    leaseTTLReqSize c1 = leaseTTLReqSize c2 := by
  obtain ⟨h1, h2⟩ := h
  unfold leaseTTLReqSize
  rw [h1, h2, hu]

end defs

open Iris.ProofMode in
/-- **`LeaseTimeToLiveRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_leaseTTLReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.LeaseTimeToLiveRequest where
  cells l uf n := iprop(∃ c : LeaseTTLReqC, leaseTTLReqCells l c ∗ ⌜c.uf = uf ∧ leaseTTLReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := leaseTTLReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact leaseTTLReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_leaseTTLReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.LeaseTimeToLiveRequest l uf n =
      iprop(∃ c : LeaseTTLReqC, leaseTTLReqCells l c ∗ ⌜c.uf = uf ∧ leaseTTLReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*LeaseTimeToLiveRequest` holding exactly `c`** (see the file header). -/
def leaseTTLReqRoC (l : Loc) (c : LeaseTTLReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ leaseTTLReqCells l c ∗ pbMsg etcdserverpb.LeaseTimeToLiveRequest l c.uf ∗ ⌜ufWire leaseTTLReqSchema c.uf⌝)

instance leaseTTLReqRoC_persistent (l : Loc) (c : LeaseTTLReqC) : Persistent (leaseTTLReqRoC (GF := GF) l c) := by
  unfold leaseTTLReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbLeaseTTLReqC`'s `PbCodecOk` witness). -/
def leaseTTLReqFresh (l : Loc) (c : LeaseTTLReqC) : IProp GF :=
  pbFresh etcdserverpb.LeaseTimeToLiveRequest l c.uf (leaseTTLReqSize c)

instance leaseTTLReqFresh_persistent (l : Loc) (c : LeaseTTLReqC) : Persistent (leaseTTLReqFresh (GF := GF) l c) := by
  unfold leaseTTLReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `LeaseTimeToLiveRequest`'s visible fields are its carrier at its size. -/
theorem leaseTTLReqRoC_cells (l : Loc) (c : LeaseTTLReqC) :
    leaseTTLReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.LeaseTimeToLiveRequest l c.uf (leaseTTLReqSize c) := by
  rw [pbCells_leaseTTLReq]
  unfold leaseTTLReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def leaseTTLReqOwnV (v : etcdserverpb.LeaseTimeToLiveRequest) (c : LeaseTTLReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.ID' = c.id ∧ v.Keys' = c.keys ∧ ufWire leaseTTLReqSchema c.uf⌝)

/-- **An owned `*LeaseTimeToLiveRequest` holding `c`, its size cache `sc`.** -/
def leaseTTLReqOwnAt (l : Loc) (c : LeaseTTLReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseTimeToLiveRequest, l ↦ v ∗ leaseTTLReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*LeaseTimeToLiveRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def leaseTTLReqOwnC (l : Loc) (c : LeaseTTLReqC) : IProp GF := iprop(∃ sc, leaseTTLReqOwnAt l c sc)

/-- Any owned `*LeaseTimeToLiveRequest` (`PbOwned`'s `anyC`). -/
def leaseTTLReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.LeaseTimeToLiveRequest, l ↦ v)

/-- **The store of a `LeaseTimeToLiveRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def leaseTTLReqTree (m : LeaseTTLReqC) : VTree :=
  .strct etcdserverpb.LeaseTimeToLiveRequest.ty
    [(go!"ID", go.int64), (go!"Keys", go.bool)]
    [.leaf #m.id, .leaf #m.keys]

open Iris.ProofMode in
/-- **`LeaseTimeToLiveRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbLeaseTTLReqM : PbModelC GF where
  ty := etcdserverpb.LeaseTimeToLiveRequest.ty
  M := LeaseTTLReqC
  ro l m := iprop(∃ c, leaseTTLReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := leaseTTLReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseTimeToLiveRequest))
  dec l m := iprop(∃ c, leaseTTLReqOwnC l c ∗ ⌜id c = m⌝)
  C := LeaseTTLReqC
  roC := leaseTTLReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(leaseTTLReqSchema, c.uf)]
  size := leaseTTLReqSize
  tree := leaseTTLReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold leaseTTLReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := leaseTTLReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`LeaseTimeToLiveRequest`'s encoder**: `leaseTTLReqEnc`, whose `enc_ok` is the round trip with `leaseTTLReqEnc_length` (a
theorem: no axiom). -/
def pbLeaseTTLReqC : PbTypeC GF where
  data := pbLeaseTTLReqM
  encd := { enc := leaseTTLReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := leaseTTLReqEnc_length c
              have hs' : leaseTTLReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show leaseTTLReqDecodeC (leaseTTLReqEnc c) = some c
              exact leaseTTLReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`LeaseTimeToLiveRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbLeaseTTLReqO : PbOwned (pbLeaseTTLReqC (GF := GF)) where
  ownC := leaseTTLReqOwnC
  ownCFresh l c := leaseTTLReqOwnAt l c (cacheStore (leaseTTLReqSize c))
  anyC := leaseTTLReqAny

@[simp] theorem pbEncC_pbLeaseTTLReqC (c : LeaseTTLReqC) : pbEncC (pbLeaseTTLReqC (GF := GF)) c = leaseTTLReqEnc c := rfl
@[simp] theorem pbLeaseTTLReqC_ty : (pbLeaseTTLReqC (GF := GF)).data.ty = etcdserverpb.LeaseTimeToLiveRequest.ty := rfl
@[simp] theorem pbLeaseTTLReqC_roC : (pbLeaseTTLReqC (GF := GF)).data.roC = leaseTTLReqRoC := rfl
@[simp] theorem pbLeaseTTLReqC_size : (pbLeaseTTLReqC (GF := GF)).data.size = leaseTTLReqSize := rfl
@[simp] theorem pbLeaseTTLReqC_decC (l : Loc) (c : LeaseTTLReqC) :
    (pbLeaseTTLReqC (GF := GF)).data.decC l c = leaseTTLReqOwnC l c := rfl
@[simp] theorem pbLeaseTTLReqC_blank (l : Loc) :
    (pbLeaseTTLReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.LeaseTimeToLiveRequest)) := rfl
theorem pbLeaseTTLReqC_ufValid (c : LeaseTTLReqC) :
    (pbLeaseTTLReqC (GF := GF)).data.ufValid c ↔ ufWire leaseTTLReqSchema c.uf := by
  simp [PbModelC.ufValid, pbLeaseTTLReqC, pbLeaseTTLReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `LeaseTimeToLiveRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem leaseTTLReqOwnC_intro (l : Loc) (v : etcdserverpb.LeaseTimeToLiveRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire leaseTTLReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      leaseTTLReqOwnC (GF := GF) l
        ⟨v.ID', v.Keys', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold leaseTTLReqOwnC leaseTTLReqOwnAt leaseTTLReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem leaseTTLReqOwnC_any (l : Loc) (c : LeaseTTLReqC) : leaseTTLReqOwnC (GF := GF) l c ⊢ leaseTTLReqAny l := by
  unfold leaseTTLReqOwnC leaseTTLReqOwnAt leaseTTLReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem leaseTTLReqOwnC_uf (l : Loc) (c : LeaseTTLReqC) :
    leaseTTLReqOwnC (GF := GF) l c ⊢ ⌜ufWire leaseTTLReqSchema c.uf⌝ := by
  unfold leaseTTLReqOwnC leaseTTLReqOwnAt leaseTTLReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2.2

open Iris.ProofMode in
theorem leaseTTLReqOwnAt_ownC (l : Loc) (c : LeaseTTLReqC) (sc : w32) :
    leaseTTLReqOwnAt (GF := GF) l c sc ⊢ leaseTTLReqOwnC l c := by
  unfold leaseTTLReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*LeaseTimeToLiveRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def leaseTTLReqDecSt (l : Loc) (c : LeaseTTLReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseTimeToLiveRequest,
    l ↦ v ∗ ⌜v.ID' = c.id ∧ v.Keys' = c.keys⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem leaseTTLReqDecSt_own (l : Loc) (c : LeaseTTLReqC) (hu : ufWire leaseTTLReqSchema c.uf) :
    leaseTTLReqDecSt (GF := GF) l c ⊢ leaseTTLReqOwnC l c := by
  unfold leaseTTLReqDecSt leaseTTLReqOwnC leaseTTLReqOwnAt leaseTTLReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs.1, Hs.2, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem leaseTTLReqDecSt_any (l : Loc) (c : LeaseTTLReqC) : leaseTTLReqDecSt (GF := GF) l c ⊢ leaseTTLReqAny l := by
  unfold leaseTTLReqDecSt leaseTTLReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
