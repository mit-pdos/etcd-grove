/-
**`etcdserverpb.StatusRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without fields: `LeaseKeepAliveRequest`'s files
without its `ID`, the visible fields `True`): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbStatusReqC`, and its owned predicates `pbStatusReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbStatusReqC` and `PbOwnedOk pbStatusReqC pbStatusReqO` are proved (`PbStatusRequestCodecOk.lean`).

- **Frozen** (`statusReqRoC l c`): the visible fields `↦□` (`statusReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `statusReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`statusReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`statusReqOwnC_intro`).
- **Decoded** (`statusReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `statusReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbStatusRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.StatusRequest :=
  ⟨etcdserverpb.StatusRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*StatusRequest`'s visible fields at `dq`**: none. -/
def statusReqFields (_l : Loc) (_dq : DFrac) (_c : StatusReqC) : IProp GF :=
  iprop(True)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def statusReqCells (l : Loc) (c : StatusReqC) : IProp GF :=
  statusReqFields l DFrac.discard c

instance statusReqFields_persistent (l : Loc) (c : StatusReqC) :
    Persistent (statusReqFields (GF := GF) l DFrac.discard  c) := by
  unfold statusReqFields; infer_instance

instance statusReqCells_persistent (l : Loc) (c : StatusReqC) : Persistent (statusReqCells (GF := GF) l c) := by
  unfold statusReqCells; infer_instance

instance statusReqCells_timeless (l : Loc) (c : StatusReqC) : Timeless (statusReqCells (GF := GF) l c) := by
  unfold statusReqCells statusReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem statusReqCells_agree (l : Loc) (c1 c2 : StatusReqC) :
    statusReqCells (GF := GF) l c1 ⊢ statusReqCells l c2 -∗ ⌜True⌝ := by
  iintro _ _
  ipureintro; trivial

theorem statusReqSize_congr (c1 c2 : StatusReqC) (_h : True) (hu : c1.uf = c2.uf) :
    statusReqSize c1 = statusReqSize c2 := by
  unfold statusReqSize
  rw [hu]

end defs

open Iris.ProofMode in
/-- **`StatusRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_statusReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.StatusRequest where
  cells l uf n := iprop(∃ c : StatusReqC, statusReqCells l c ∗ ⌜c.uf = uf ∧ statusReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := statusReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact statusReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_statusReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.StatusRequest l uf n =
      iprop(∃ c : StatusReqC, statusReqCells l c ∗ ⌜c.uf = uf ∧ statusReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*StatusRequest` holding exactly `c`** (see the file header). -/
def statusReqRoC (l : Loc) (c : StatusReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ statusReqCells l c ∗ pbMsg etcdserverpb.StatusRequest l c.uf ∗ ⌜ufWire statusReqSchema c.uf⌝)

instance statusReqRoC_persistent (l : Loc) (c : StatusReqC) : Persistent (statusReqRoC (GF := GF) l c) := by
  unfold statusReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbStatusReqC`'s `PbCodecOk` witness). -/
def statusReqFresh (l : Loc) (c : StatusReqC) : IProp GF :=
  pbFresh etcdserverpb.StatusRequest l c.uf (statusReqSize c)

instance statusReqFresh_persistent (l : Loc) (c : StatusReqC) : Persistent (statusReqFresh (GF := GF) l c) := by
  unfold statusReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `StatusRequest`'s visible fields are its carrier at its size. -/
theorem statusReqRoC_cells (l : Loc) (c : StatusReqC) :
    statusReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.StatusRequest l c.uf (statusReqSize c) := by
  rw [pbCells_statusReq]
  unfold statusReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def statusReqOwnV (v : etcdserverpb.StatusRequest) (c : StatusReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜ufWire statusReqSchema c.uf⌝)

/-- **An owned `*StatusRequest` holding `c`, its size cache `sc`.** -/
def statusReqOwnAt (l : Loc) (c : StatusReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.StatusRequest, l ↦ v ∗ statusReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*StatusRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def statusReqOwnC (l : Loc) (c : StatusReqC) : IProp GF := iprop(∃ sc, statusReqOwnAt l c sc)

/-- Any owned `*StatusRequest` (`PbOwned`'s `anyC`). -/
def statusReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.StatusRequest, l ↦ v)

/-- **The store of a `StatusRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def statusReqTree (m : StatusReqC) : VTree :=
  .strct etcdserverpb.StatusRequest.ty
    []
    []

open Iris.ProofMode in
/-- **`StatusRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbStatusReqM : PbModelC GF where
  ty := etcdserverpb.StatusRequest.ty
  M := StatusReqC
  ro l m := iprop(∃ c, statusReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := statusReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.StatusRequest))
  dec l m := iprop(∃ c, statusReqOwnC l c ∗ ⌜id c = m⌝)
  C := StatusReqC
  roC := statusReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(statusReqSchema, c.uf)]
  size := statusReqSize
  tree := statusReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold statusReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := statusReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`StatusRequest`'s encoder**: `statusReqEnc`, whose `enc_ok` is the round trip with `statusReqEnc_length` (a
theorem: no axiom). -/
def pbStatusReqC : PbTypeC GF where
  data := pbStatusReqM
  encd := { enc := statusReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := statusReqEnc_length c
              have hs' : statusReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show statusReqDecodeC (statusReqEnc c) = some c
              exact statusReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`StatusRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbStatusReqO : PbOwned (pbStatusReqC (GF := GF)) where
  ownC := statusReqOwnC
  ownCFresh l c := statusReqOwnAt l c (cacheStore (statusReqSize c))
  anyC := statusReqAny

@[simp] theorem pbEncC_pbStatusReqC (c : StatusReqC) : pbEncC (pbStatusReqC (GF := GF)) c = statusReqEnc c := rfl
@[simp] theorem pbStatusReqC_ty : (pbStatusReqC (GF := GF)).data.ty = etcdserverpb.StatusRequest.ty := rfl
@[simp] theorem pbStatusReqC_roC : (pbStatusReqC (GF := GF)).data.roC = statusReqRoC := rfl
@[simp] theorem pbStatusReqC_size : (pbStatusReqC (GF := GF)).data.size = statusReqSize := rfl
@[simp] theorem pbStatusReqC_decC (l : Loc) (c : StatusReqC) :
    (pbStatusReqC (GF := GF)).data.decC l c = statusReqOwnC l c := rfl
@[simp] theorem pbStatusReqC_blank (l : Loc) :
    (pbStatusReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.StatusRequest)) := rfl
theorem pbStatusReqC_ufValid (c : StatusReqC) :
    (pbStatusReqC (GF := GF)).data.ufValid c ↔ ufWire statusReqSchema c.uf := by
  simp [PbModelC.ufValid, pbStatusReqC, pbStatusReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `StatusRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem statusReqOwnC_intro (l : Loc) (v : etcdserverpb.StatusRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire statusReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      statusReqOwnC (GF := GF) l
        ⟨uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold statusReqOwnC statusReqOwnAt statusReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem statusReqOwnC_any (l : Loc) (c : StatusReqC) : statusReqOwnC (GF := GF) l c ⊢ statusReqAny l := by
  unfold statusReqOwnC statusReqOwnAt statusReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem statusReqOwnC_uf (l : Loc) (c : StatusReqC) :
    statusReqOwnC (GF := GF) l c ⊢ ⌜ufWire statusReqSchema c.uf⌝ := by
  unfold statusReqOwnC statusReqOwnAt statusReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H

open Iris.ProofMode in
theorem statusReqOwnAt_ownC (l : Loc) (c : StatusReqC) (sc : w32) :
    statusReqOwnAt (GF := GF) l c sc ⊢ statusReqOwnC l c := by
  unfold statusReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*StatusRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def statusReqDecSt (l : Loc) (c : StatusReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.StatusRequest,
    l ↦ v ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem statusReqDecSt_own (l : Loc) (c : StatusReqC) (hu : ufWire statusReqSchema c.uf) :
    statusReqDecSt (GF := GF) l c ⊢ statusReqOwnC l c := by
  unfold statusReqDecSt statusReqOwnC statusReqOwnAt statusReqOwnV
  iintro ⟨%v, Hl, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem statusReqDecSt_any (l : Loc) (c : StatusReqC) : statusReqDecSt (GF := GF) l c ⊢ statusReqAny l := by
  unfold statusReqDecSt statusReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
