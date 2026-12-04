/-
**`etcdserverpb.LeaseLeasesRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without fields: `LeaseKeepAliveRequest`'s files
without its `ID`, the visible fields `True`): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbLeaseLeasesReqC`, and its owned predicates `pbLeaseLeasesReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbLeaseLeasesReqC` and `PbOwnedOk pbLeaseLeasesReqC pbLeaseLeasesReqO` are proved (`PbLeaseLeasesRequestCodecOk.lean`).

- **Frozen** (`leaseLeasesReqRoC l c`): the visible fields `↦□` (`leaseLeasesReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `leaseLeasesReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`leaseLeasesReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`leaseLeasesReqOwnC_intro`).
- **Decoded** (`leaseLeasesReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `leaseLeasesReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseLeasesRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.LeaseLeasesRequest :=
  ⟨etcdserverpb.LeaseLeasesRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*LeaseLeasesRequest`'s visible fields at `dq`**: none. -/
def leaseLeasesReqFields (_l : Loc) (_dq : DFrac) (_c : LeaseLeasesReqC) : IProp GF :=
  iprop(True)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def leaseLeasesReqCells (l : Loc) (c : LeaseLeasesReqC) : IProp GF :=
  leaseLeasesReqFields l DFrac.discard c

instance leaseLeasesReqFields_persistent (l : Loc) (c : LeaseLeasesReqC) :
    Persistent (leaseLeasesReqFields (GF := GF) l DFrac.discard  c) := by
  unfold leaseLeasesReqFields; infer_instance

instance leaseLeasesReqCells_persistent (l : Loc) (c : LeaseLeasesReqC) : Persistent (leaseLeasesReqCells (GF := GF) l c) := by
  unfold leaseLeasesReqCells; infer_instance

instance leaseLeasesReqCells_timeless (l : Loc) (c : LeaseLeasesReqC) : Timeless (leaseLeasesReqCells (GF := GF) l c) := by
  unfold leaseLeasesReqCells leaseLeasesReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem leaseLeasesReqCells_agree (l : Loc) (c1 c2 : LeaseLeasesReqC) :
    leaseLeasesReqCells (GF := GF) l c1 ⊢ leaseLeasesReqCells l c2 -∗ ⌜True⌝ := by
  iintro _ _
  ipureintro; trivial

theorem leaseLeasesReqSize_congr (c1 c2 : LeaseLeasesReqC) (_h : True) (hu : c1.uf = c2.uf) :
    leaseLeasesReqSize c1 = leaseLeasesReqSize c2 := by
  unfold leaseLeasesReqSize
  rw [hu]

end defs

open Iris.ProofMode in
/-- **`LeaseLeasesRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_leaseLeasesReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.LeaseLeasesRequest where
  cells l uf n := iprop(∃ c : LeaseLeasesReqC, leaseLeasesReqCells l c ∗ ⌜c.uf = uf ∧ leaseLeasesReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := leaseLeasesReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact leaseLeasesReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_leaseLeasesReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.LeaseLeasesRequest l uf n =
      iprop(∃ c : LeaseLeasesReqC, leaseLeasesReqCells l c ∗ ⌜c.uf = uf ∧ leaseLeasesReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*LeaseLeasesRequest` holding exactly `c`** (see the file header). -/
def leaseLeasesReqRoC (l : Loc) (c : LeaseLeasesReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ leaseLeasesReqCells l c ∗ pbMsg etcdserverpb.LeaseLeasesRequest l c.uf ∗ ⌜ufWire leaseLeasesReqSchema c.uf⌝)

instance leaseLeasesReqRoC_persistent (l : Loc) (c : LeaseLeasesReqC) : Persistent (leaseLeasesReqRoC (GF := GF) l c) := by
  unfold leaseLeasesReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbLeaseLeasesReqC`'s `PbCodecOk` witness). -/
def leaseLeasesReqFresh (l : Loc) (c : LeaseLeasesReqC) : IProp GF :=
  pbFresh etcdserverpb.LeaseLeasesRequest l c.uf (leaseLeasesReqSize c)

instance leaseLeasesReqFresh_persistent (l : Loc) (c : LeaseLeasesReqC) : Persistent (leaseLeasesReqFresh (GF := GF) l c) := by
  unfold leaseLeasesReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `LeaseLeasesRequest`'s visible fields are its carrier at its size. -/
theorem leaseLeasesReqRoC_cells (l : Loc) (c : LeaseLeasesReqC) :
    leaseLeasesReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.LeaseLeasesRequest l c.uf (leaseLeasesReqSize c) := by
  rw [pbCells_leaseLeasesReq]
  unfold leaseLeasesReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def leaseLeasesReqOwnV (v : etcdserverpb.LeaseLeasesRequest) (c : LeaseLeasesReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜ufWire leaseLeasesReqSchema c.uf⌝)

/-- **An owned `*LeaseLeasesRequest` holding `c`, its size cache `sc`.** -/
def leaseLeasesReqOwnAt (l : Loc) (c : LeaseLeasesReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseLeasesRequest, l ↦ v ∗ leaseLeasesReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*LeaseLeasesRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def leaseLeasesReqOwnC (l : Loc) (c : LeaseLeasesReqC) : IProp GF := iprop(∃ sc, leaseLeasesReqOwnAt l c sc)

/-- Any owned `*LeaseLeasesRequest` (`PbOwned`'s `anyC`). -/
def leaseLeasesReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.LeaseLeasesRequest, l ↦ v)

/-- **The store of a `LeaseLeasesRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def leaseLeasesReqTree (m : LeaseLeasesReqC) : VTree :=
  .strct etcdserverpb.LeaseLeasesRequest.ty
    []
    []

open Iris.ProofMode in
/-- **`LeaseLeasesRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbLeaseLeasesReqM : PbModelC GF where
  ty := etcdserverpb.LeaseLeasesRequest.ty
  M := LeaseLeasesReqC
  ro l m := iprop(∃ c, leaseLeasesReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := leaseLeasesReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseLeasesRequest))
  dec l m := iprop(∃ c, leaseLeasesReqOwnC l c ∗ ⌜id c = m⌝)
  C := LeaseLeasesReqC
  roC := leaseLeasesReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(leaseLeasesReqSchema, c.uf)]
  size := leaseLeasesReqSize
  tree := leaseLeasesReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold leaseLeasesReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := leaseLeasesReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`LeaseLeasesRequest`'s encoder**: `leaseLeasesReqEnc`, whose `enc_ok` is the round trip with `leaseLeasesReqEnc_length` (a
theorem: no axiom). -/
def pbLeaseLeasesReqC : PbTypeC GF where
  data := pbLeaseLeasesReqM
  encd := { enc := leaseLeasesReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := leaseLeasesReqEnc_length c
              have hs' : leaseLeasesReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show leaseLeasesReqDecodeC (leaseLeasesReqEnc c) = some c
              exact leaseLeasesReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`LeaseLeasesRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbLeaseLeasesReqO : PbOwned (pbLeaseLeasesReqC (GF := GF)) where
  ownC := leaseLeasesReqOwnC
  ownCFresh l c := leaseLeasesReqOwnAt l c (cacheStore (leaseLeasesReqSize c))
  anyC := leaseLeasesReqAny

@[simp] theorem pbEncC_pbLeaseLeasesReqC (c : LeaseLeasesReqC) : pbEncC (pbLeaseLeasesReqC (GF := GF)) c = leaseLeasesReqEnc c := rfl
@[simp] theorem pbLeaseLeasesReqC_ty : (pbLeaseLeasesReqC (GF := GF)).data.ty = etcdserverpb.LeaseLeasesRequest.ty := rfl
@[simp] theorem pbLeaseLeasesReqC_roC : (pbLeaseLeasesReqC (GF := GF)).data.roC = leaseLeasesReqRoC := rfl
@[simp] theorem pbLeaseLeasesReqC_size : (pbLeaseLeasesReqC (GF := GF)).data.size = leaseLeasesReqSize := rfl
@[simp] theorem pbLeaseLeasesReqC_decC (l : Loc) (c : LeaseLeasesReqC) :
    (pbLeaseLeasesReqC (GF := GF)).data.decC l c = leaseLeasesReqOwnC l c := rfl
@[simp] theorem pbLeaseLeasesReqC_blank (l : Loc) :
    (pbLeaseLeasesReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.LeaseLeasesRequest)) := rfl
theorem pbLeaseLeasesReqC_ufValid (c : LeaseLeasesReqC) :
    (pbLeaseLeasesReqC (GF := GF)).data.ufValid c ↔ ufWire leaseLeasesReqSchema c.uf := by
  simp [PbModelC.ufValid, pbLeaseLeasesReqC, pbLeaseLeasesReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `LeaseLeasesRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem leaseLeasesReqOwnC_intro (l : Loc) (v : etcdserverpb.LeaseLeasesRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire leaseLeasesReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      leaseLeasesReqOwnC (GF := GF) l
        ⟨uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold leaseLeasesReqOwnC leaseLeasesReqOwnAt leaseLeasesReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem leaseLeasesReqOwnC_any (l : Loc) (c : LeaseLeasesReqC) : leaseLeasesReqOwnC (GF := GF) l c ⊢ leaseLeasesReqAny l := by
  unfold leaseLeasesReqOwnC leaseLeasesReqOwnAt leaseLeasesReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem leaseLeasesReqOwnC_uf (l : Loc) (c : LeaseLeasesReqC) :
    leaseLeasesReqOwnC (GF := GF) l c ⊢ ⌜ufWire leaseLeasesReqSchema c.uf⌝ := by
  unfold leaseLeasesReqOwnC leaseLeasesReqOwnAt leaseLeasesReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H

open Iris.ProofMode in
theorem leaseLeasesReqOwnAt_ownC (l : Loc) (c : LeaseLeasesReqC) (sc : w32) :
    leaseLeasesReqOwnAt (GF := GF) l c sc ⊢ leaseLeasesReqOwnC l c := by
  unfold leaseLeasesReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*LeaseLeasesRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def leaseLeasesReqDecSt (l : Loc) (c : LeaseLeasesReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseLeasesRequest,
    l ↦ v ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem leaseLeasesReqDecSt_own (l : Loc) (c : LeaseLeasesReqC) (hu : ufWire leaseLeasesReqSchema c.uf) :
    leaseLeasesReqDecSt (GF := GF) l c ⊢ leaseLeasesReqOwnC l c := by
  unfold leaseLeasesReqDecSt leaseLeasesReqOwnC leaseLeasesReqOwnAt leaseLeasesReqOwnV
  iintro ⟨%v, Hl, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem leaseLeasesReqDecSt_any (l : Loc) (c : LeaseLeasesReqC) : leaseLeasesReqDecSt (GF := GF) l c ⊢ leaseLeasesReqAny l := by
  unfold leaseLeasesReqDecSt leaseLeasesReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
