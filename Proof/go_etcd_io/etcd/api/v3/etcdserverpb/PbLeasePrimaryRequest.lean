/-
(Lease timing S5, 2026-12-06, #90: written from `MemberRemoveRequest`'s file by renaming: the fork's new `LeasePrimaryRequest` has the same Go code, one `uint64` field numbered 1.)
**`etcdserverpb.LeasePrimaryRequest` as a protobuf message type at its wire content** (#37 S4.3 batch H, 2026-12-04; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without message fields): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbLeasePrimaryReqC`, and its owned predicates `pbLeasePrimaryReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbLeasePrimaryReqC` and `PbOwnedOk pbLeasePrimaryReqC pbLeasePrimaryReqO` are proved (`PbLeasePrimaryRequestCodecOk.lean`).

- **Frozen** (`leasePrimaryReqRoC l c`): the visible fields `↦□` (`leasePrimaryReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `leasePrimaryReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`leasePrimaryReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`leasePrimaryReqOwnC_intro`).
- **Decoded** (`leasePrimaryReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `leasePrimaryReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeasePrimaryRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.LeasePrimaryRequest :=
  ⟨etcdserverpb.LeasePrimaryRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*LeasePrimaryRequest`'s visible fields at `dq`**. -/
def leasePrimaryReqFields (l : Loc) (dq : DFrac) (c : LeasePrimaryReqC) : IProp GF :=
  iprop(l.[etcdserverpb.LeasePrimaryRequest, go!"MemberId"] ↦{dq} c.id)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def leasePrimaryReqCells (l : Loc) (c : LeasePrimaryReqC) : IProp GF :=
  leasePrimaryReqFields l DFrac.discard c

instance leasePrimaryReqFields_persistent (l : Loc) (c : LeasePrimaryReqC) :
    Persistent (leasePrimaryReqFields (GF := GF) l DFrac.discard  c) := by
  unfold leasePrimaryReqFields; infer_instance

instance leasePrimaryReqCells_persistent (l : Loc) (c : LeasePrimaryReqC) : Persistent (leasePrimaryReqCells (GF := GF) l c) := by
  unfold leasePrimaryReqCells; infer_instance

instance leasePrimaryReqCells_timeless (l : Loc) (c : LeasePrimaryReqC) : Timeless (leasePrimaryReqCells (GF := GF) l c) := by
  unfold leasePrimaryReqCells leasePrimaryReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem leasePrimaryReqCells_agree (l : Loc) (c1 c2 : LeasePrimaryReqC) :
    leasePrimaryReqCells (GF := GF) l c1 ⊢ leasePrimaryReqCells l c2 -∗ ⌜c1.id = c2.id⌝ := by
  unfold leasePrimaryReqCells leasePrimaryReqFields
  iintro HF1 HF1'
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ipureintro; exact h1

theorem leasePrimaryReqSize_congr (c1 c2 : LeasePrimaryReqC) (h : c1.id = c2.id) (hu : c1.uf = c2.uf) :
    leasePrimaryReqSize c1 = leasePrimaryReqSize c2 := by
  have h1 := h
  unfold leasePrimaryReqSize
  rw [h1, hu]

end defs

open Iris.ProofMode in
/-- **`LeasePrimaryRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_leasePrimaryReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.LeasePrimaryRequest where
  cells l uf n := iprop(∃ c : LeasePrimaryReqC, leasePrimaryReqCells l c ∗ ⌜c.uf = uf ∧ leasePrimaryReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := leasePrimaryReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact leasePrimaryReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_leasePrimaryReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.LeasePrimaryRequest l uf n =
      iprop(∃ c : LeasePrimaryReqC, leasePrimaryReqCells l c ∗ ⌜c.uf = uf ∧ leasePrimaryReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*LeasePrimaryRequest` holding exactly `c`** (see the file header). -/
def leasePrimaryReqRoC (l : Loc) (c : LeasePrimaryReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ leasePrimaryReqCells l c ∗ pbMsg etcdserverpb.LeasePrimaryRequest l c.uf ∗ ⌜ufWire leasePrimaryReqSchema c.uf⌝)

instance leasePrimaryReqRoC_persistent (l : Loc) (c : LeasePrimaryReqC) : Persistent (leasePrimaryReqRoC (GF := GF) l c) := by
  unfold leasePrimaryReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbLeasePrimaryReqC`'s `PbCodecOk` witness). -/
def leasePrimaryReqFresh (l : Loc) (c : LeasePrimaryReqC) : IProp GF :=
  pbFresh etcdserverpb.LeasePrimaryRequest l c.uf (leasePrimaryReqSize c)

instance leasePrimaryReqFresh_persistent (l : Loc) (c : LeasePrimaryReqC) : Persistent (leasePrimaryReqFresh (GF := GF) l c) := by
  unfold leasePrimaryReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `LeasePrimaryRequest`'s visible fields are its carrier at its size. -/
theorem leasePrimaryReqRoC_cells (l : Loc) (c : LeasePrimaryReqC) :
    leasePrimaryReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.LeasePrimaryRequest l c.uf (leasePrimaryReqSize c) := by
  rw [pbCells_leasePrimaryReq]
  unfold leasePrimaryReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def leasePrimaryReqOwnV (v : etcdserverpb.LeasePrimaryRequest) (c : LeasePrimaryReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.MemberId' = c.id ∧ ufWire leasePrimaryReqSchema c.uf⌝)

/-- **An owned `*LeasePrimaryRequest` holding `c`, its size cache `sc`.** -/
def leasePrimaryReqOwnAt (l : Loc) (c : LeasePrimaryReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeasePrimaryRequest, l ↦ v ∗ leasePrimaryReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*LeasePrimaryRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def leasePrimaryReqOwnC (l : Loc) (c : LeasePrimaryReqC) : IProp GF := iprop(∃ sc, leasePrimaryReqOwnAt l c sc)

/-- Any owned `*LeasePrimaryRequest` (`PbOwned`'s `anyC`). -/
def leasePrimaryReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.LeasePrimaryRequest, l ↦ v)

/-- **The store of a `LeasePrimaryRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def leasePrimaryReqTree (m : LeasePrimaryReqC) : VTree :=
  .strct etcdserverpb.LeasePrimaryRequest.ty
    [(go!"MemberId", go.uint64)]
    [.leaf #m.id]

open Iris.ProofMode in
/-- **`LeasePrimaryRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbLeasePrimaryReqM : PbModelC GF where
  ty := etcdserverpb.LeasePrimaryRequest.ty
  M := LeasePrimaryReqC
  ro l m := iprop(∃ c, leasePrimaryReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := leasePrimaryReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeasePrimaryRequest))
  dec l m := iprop(∃ c, leasePrimaryReqOwnC l c ∗ ⌜id c = m⌝)
  C := LeasePrimaryReqC
  roC := leasePrimaryReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(leasePrimaryReqSchema, c.uf)]
  size := leasePrimaryReqSize
  tree := leasePrimaryReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold leasePrimaryReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := leasePrimaryReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`LeasePrimaryRequest`'s encoder**: `leasePrimaryReqEnc`, whose `enc_ok` is the round trip with `leasePrimaryReqEnc_length` (a
theorem: no axiom). -/
def pbLeasePrimaryReqC : PbTypeC GF where
  data := pbLeasePrimaryReqM
  encd := { enc := leasePrimaryReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := leasePrimaryReqEnc_length c
              have hs' : leasePrimaryReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show leasePrimaryReqDecodeC (leasePrimaryReqEnc c) = some c
              exact leasePrimaryReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`LeasePrimaryRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbLeasePrimaryReqO : PbOwned (pbLeasePrimaryReqC (GF := GF)) where
  ownC := leasePrimaryReqOwnC
  ownCFresh l c := leasePrimaryReqOwnAt l c (cacheStore (leasePrimaryReqSize c))
  anyC := leasePrimaryReqAny

@[simp] theorem pbEncC_pbLeasePrimaryReqC (c : LeasePrimaryReqC) : pbEncC (pbLeasePrimaryReqC (GF := GF)) c = leasePrimaryReqEnc c := rfl
@[simp] theorem pbLeasePrimaryReqC_ty : (pbLeasePrimaryReqC (GF := GF)).data.ty = etcdserverpb.LeasePrimaryRequest.ty := rfl
@[simp] theorem pbLeasePrimaryReqC_roC : (pbLeasePrimaryReqC (GF := GF)).data.roC = leasePrimaryReqRoC := rfl
@[simp] theorem pbLeasePrimaryReqC_size : (pbLeasePrimaryReqC (GF := GF)).data.size = leasePrimaryReqSize := rfl
@[simp] theorem pbLeasePrimaryReqC_decC (l : Loc) (c : LeasePrimaryReqC) :
    (pbLeasePrimaryReqC (GF := GF)).data.decC l c = leasePrimaryReqOwnC l c := rfl
@[simp] theorem pbLeasePrimaryReqC_blank (l : Loc) :
    (pbLeasePrimaryReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.LeasePrimaryRequest)) := rfl
theorem pbLeasePrimaryReqC_ufValid (c : LeasePrimaryReqC) :
    (pbLeasePrimaryReqC (GF := GF)).data.ufValid c ↔ ufWire leasePrimaryReqSchema c.uf := by
  simp [PbModelC.ufValid, pbLeasePrimaryReqC, pbLeasePrimaryReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `LeasePrimaryRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem leasePrimaryReqOwnC_intro (l : Loc) (v : etcdserverpb.LeasePrimaryRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire leasePrimaryReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      leasePrimaryReqOwnC (GF := GF) l
        ⟨v.MemberId', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold leasePrimaryReqOwnC leasePrimaryReqOwnAt leasePrimaryReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem leasePrimaryReqOwnC_any (l : Loc) (c : LeasePrimaryReqC) : leasePrimaryReqOwnC (GF := GF) l c ⊢ leasePrimaryReqAny l := by
  unfold leasePrimaryReqOwnC leasePrimaryReqOwnAt leasePrimaryReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem leasePrimaryReqOwnC_uf (l : Loc) (c : LeasePrimaryReqC) :
    leasePrimaryReqOwnC (GF := GF) l c ⊢ ⌜ufWire leasePrimaryReqSchema c.uf⌝ := by
  unfold leasePrimaryReqOwnC leasePrimaryReqOwnAt leasePrimaryReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem leasePrimaryReqOwnAt_ownC (l : Loc) (c : LeasePrimaryReqC) (sc : w32) :
    leasePrimaryReqOwnAt (GF := GF) l c sc ⊢ leasePrimaryReqOwnC l c := by
  unfold leasePrimaryReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*LeasePrimaryRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def leasePrimaryReqDecSt (l : Loc) (c : LeasePrimaryReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeasePrimaryRequest,
    l ↦ v ∗ ⌜v.MemberId' = c.id⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem leasePrimaryReqDecSt_own (l : Loc) (c : LeasePrimaryReqC) (hu : ufWire leasePrimaryReqSchema c.uf) :
    leasePrimaryReqDecSt (GF := GF) l c ⊢ leasePrimaryReqOwnC l c := by
  unfold leasePrimaryReqDecSt leasePrimaryReqOwnC leasePrimaryReqOwnAt leasePrimaryReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem leasePrimaryReqDecSt_any (l : Loc) (c : LeasePrimaryReqC) : leasePrimaryReqDecSt (GF := GF) l c ⊢ leasePrimaryReqAny l := by
  unfold leasePrimaryReqDecSt leasePrimaryReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
