/-
**`raxos.replica.src.DecideRequest` as a protobuf message type at its wire content** (#37 S4 QuePaxa,
2026-12-04, pb37-h-qpx; by the S4.1 recipe: `etcdserverpb.DeleteRangeRequest`'s files (a flat type with a
slice field) with its `Key` a `repeated string`, the elements' UTF-8 as `AuthRoleAddRequest`'s string): its
frozen, owned and decoded objects, its `PbModelC` data (its model its content), encoder and `PbTypeC`
instance `pbQpDecReqC`, and its owned predicates `pbQpDecReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbQpDecReqC` and `PbOwnedOk pbQpDecReqC pbQpDecReqO` are proved (`PbDecideRequestCodecOk.lean`).
A content **marshals** iff every element is valid UTF-8.

- **Frozen** (`qpDecReqRoC l c`): the visible field `Ids` `↦□` and its elements `↦*□` (`qpDecReqCells`, the
  carrier of the size cache's flag: `PbLevelCells`), the hidden fields in `pbMsg`; the content's validity at
  `qpDecReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`qpDecReqOwnAt l c sc`): the struct at `1`, its elements and unknown fields at any fractions, its
  size cache `sc`; a client's literal is one (`qpDecReqOwnC_intro`).
- **Decoded** (`qpDecReqDecSt l c`): the struct, the elements and the unknown fields owned with their
  capacities (the decoder and `MergeFrom` append to both); `qpDecReqDecSt_own` makes it the owned object.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecideRequestWire
public import Proof.go_etcd_io.raft.v3.InvPbCore
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import QuePaxa.GeneratedProof.raxos.replica.src

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

instance [GooseExts] [GoGlobalContext] : PbGoType raxos.replica.src.DecideRequest :=
  ⟨raxos.replica.src.DecideRequest.ty⟩

namespace QpxPb
open EtcdPb QpxPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*DecideRequest`'s visible field at `dq`**: the `Ids` slice `s1`. -/
def qpDecReqFields (l : Loc) (dq : DFrac) (s1 : GoSlice) (_c : QpDecReqC) : IProp GF :=
  iprop(l.[raxos.replica.src.DecideRequest, go!"Ids"] ↦{dq} s1)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def qpDecReqCells (l : Loc) (c : QpDecReqC) : IProp GF :=
  iprop(∃ s1 : GoSlice, qpDecReqFields l DFrac.discard s1 c ∗ s1 ↦*□ c.ids)

instance qpDecReqFields_persistent (l : Loc) (s1 : GoSlice) (c : QpDecReqC) :
    Persistent (qpDecReqFields (GF := GF) l DFrac.discard s1 c) := by
  unfold qpDecReqFields; infer_instance

instance qpDecReqCells_persistent (l : Loc) (c : QpDecReqC) : Persistent (qpDecReqCells (GF := GF) l c) := by
  unfold qpDecReqCells; infer_instance

instance qpDecReqCells_timeless (l : Loc) (c : QpDecReqC) : Timeless (qpDecReqCells (GF := GF) l c) := by
  unfold qpDecReqCells qpDecReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem qpDecReqCells_agree (l : Loc) (c1 c2 : QpDecReqC) :
    qpDecReqCells (GF := GF) l c1 ⊢ qpDecReqCells l c2 -∗ ⌜c1.ids = c2.ids⌝ := by
  unfold qpDecReqCells qpDecReqFields
  iintro ⟨%s1, HF1, HB1⟩ ⟨%s1', HF1', HB1'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  subst h1
  ihave %e1 := ownSlice_agree _ _ _ _ _ $$ HB1 HB1'
  ipureintro; exact e1

theorem qpDecReqSize_congr (c1 c2 : QpDecReqC) (h : c1.ids = c2.ids) (hu : c1.uf = c2.uf) :
    qpDecReqSize c1 = qpDecReqSize c2 := by
  unfold qpDecReqSize
  rw [h, hu]

end defs

open Iris.ProofMode in
/-- **`DecideRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_qpDecReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF raxos.replica.src.DecideRequest where
  cells l uf n := iprop(∃ c : QpDecReqC, qpDecReqCells l c ∗ ⌜c.uf = uf ∧ qpDecReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := qpDecReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact qpDecReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_qpDecReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raxos.replica.src.DecideRequest l uf n =
      iprop(∃ c : QpDecReqC, qpDecReqCells l c ∗ ⌜c.uf = uf ∧ qpDecReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*DecideRequest` holding exactly `c`** (see the file header). -/
def qpDecReqRoC (l : Loc) (c : QpDecReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ qpDecReqCells l c ∗ pbMsg raxos.replica.src.DecideRequest l c.uf ∗
    ⌜ufWire qpDecReqSchema c.uf⌝)

instance qpDecReqRoC_persistent (l : Loc) (c : QpDecReqC) : Persistent (qpDecReqRoC (GF := GF) l c) := by
  unfold qpDecReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbQpDecReqC`'s `PbCodecOk` witness). -/
def qpDecReqFresh (l : Loc) (c : QpDecReqC) : IProp GF :=
  pbFresh raxos.replica.src.DecideRequest l c.uf (qpDecReqSize c)

instance qpDecReqFresh_persistent (l : Loc) (c : QpDecReqC) : Persistent (qpDecReqFresh (GF := GF) l c) := by
  unfold qpDecReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `DecideRequest`'s visible fields are its carrier at its size. -/
theorem qpDecReqRoC_cells (l : Loc) (c : QpDecReqC) :
    qpDecReqRoC (GF := GF) l c ⊢ pbCells raxos.replica.src.DecideRequest l c.uf (qpDecReqSize c) := by
  rw [pbCells_qpDecReq]
  unfold qpDecReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the elements and the unknown fields' bytes at some fractions, the unknown
fields valid. -/
def qpDecReqOwnV (v : raxos.replica.src.DecideRequest) (c : QpDecReqC) : IProp GF :=
  iprop((∃ d, v.Ids' ↦*{d} c.ids) ∗ (∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜ufWire qpDecReqSchema c.uf⌝)

/-- **An owned `*DecideRequest` holding `c`, its size cache `sc`.** -/
def qpDecReqOwnAt (l : Loc) (c : QpDecReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : raxos.replica.src.DecideRequest, l ↦ v ∗ qpDecReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*DecideRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def qpDecReqOwnC (l : Loc) (c : QpDecReqC) : IProp GF := iprop(∃ sc, qpDecReqOwnAt l c sc)

/-- Any owned `*DecideRequest` (`PbOwned`'s `anyC`). -/
def qpDecReqAny (l : Loc) : IProp GF := iprop(∃ v : raxos.replica.src.DecideRequest, l ↦ v)

/-- **The store of a `DecideRequest`** (`Store.lean`): the elements a fresh slice, `nil` if none. The unknown
fields are not stored (a program's literal cannot set them). -/
def qpDecReqTree (m : QpDecReqC) : VTree :=
  .strct raxos.replica.src.DecideRequest.ty
    [(go!"Ids", go.GoType.SliceType go.string)]
    [bytesTree go.string m.ids]

open Iris.ProofMode in
/-- **`DecideRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbQpDecReqM : PbModelC GF where
  ty := raxos.replica.src.DecideRequest.ty
  M := QpDecReqC
  ro l m := iprop(∃ c, qpDecReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := ∀ s ∈ m.ids, models_lab.pbcodec.utf8Valid s = true
  wire m bs := qpDecReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val raxos.replica.src.DecideRequest))
  dec l m := iprop(∃ c, qpDecReqOwnC l c ∗ ⌜id c = m⌝)
  C := QpDecReqC
  roC := qpDecReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(qpDecReqSchema, c.uf)]
  size := qpDecReqSize
  tree := qpDecReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold qpDecReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := qpDecReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`DecideRequest`'s encoder**: `qpDecReqEnc`, whose `enc_ok` is the round trip with `qpDecReqEnc_length` (a
theorem: no axiom). -/
def pbQpDecReqC : PbTypeC GF where
  data := pbQpDecReqM
  encd := { enc := qpDecReqEnc
            enc_ok := fun c hm hu hs => by
              have hl := qpDecReqEnc_length c
              have hs' : qpDecReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show qpDecReqDecodeC (qpDecReqEnc c) = some c
              exact qpDecReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`DecideRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbQpDecReqO : PbOwned (pbQpDecReqC (GF := GF)) where
  ownC := qpDecReqOwnC
  ownCFresh l c := qpDecReqOwnAt l c (cacheStore (qpDecReqSize c))
  anyC := qpDecReqAny

@[simp] theorem pbEncC_pbQpDecReqC (c : QpDecReqC) : pbEncC (pbQpDecReqC (GF := GF)) c = qpDecReqEnc c := rfl
@[simp] theorem pbQpDecReqC_ty : (pbQpDecReqC (GF := GF)).data.ty = raxos.replica.src.DecideRequest.ty := rfl
@[simp] theorem pbQpDecReqC_roC : (pbQpDecReqC (GF := GF)).data.roC = qpDecReqRoC := rfl
@[simp] theorem pbQpDecReqC_size : (pbQpDecReqC (GF := GF)).data.size = qpDecReqSize := rfl
@[simp] theorem pbQpDecReqC_decC (l : Loc) (c : QpDecReqC) :
    (pbQpDecReqC (GF := GF)).data.decC l c = qpDecReqOwnC l c := rfl
@[simp] theorem pbQpDecReqC_blank (l : Loc) :
    (pbQpDecReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val raxos.replica.src.DecideRequest)) := rfl
theorem pbQpDecReqC_marshals (c : QpDecReqC) :
    (pbQpDecReqC (GF := GF)).data.marshals ((pbQpDecReqC (GF := GF)).data.modelOf c) ↔
      ∀ s ∈ c.ids, models_lab.pbcodec.utf8Valid s = true := .rfl
theorem pbQpDecReqC_ufValid (c : QpDecReqC) :
    (pbQpDecReqC (GF := GF)).data.ufValid c ↔ ufWire qpDecReqSchema c.uf := by
  simp [PbModelC.ufValid, pbQpDecReqC, pbQpDecReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `DecideRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its elements' and unknown fields' slices (a literal's unknown fields are nil: `ownSlice_nil`), any
size cache; the unknown fields valid (`[]` always is). -/
theorem qpDecReqOwnC_intro (l : Loc) (v : raxos.replica.src.DecideRequest) (d1 du : DFrac)
    (ids : List (List w8)) (uf : List w8) (hu : ufWire qpDecReqSchema uf) :
    l ↦ v ∗ v.Ids' ↦*{d1} ids ∗ v.unknownFields' ↦*{du} uf ⊢
      qpDecReqOwnC (GF := GF) l ⟨ids, uf⟩ := by
  iintro ⟨Hl, HB1, Hu⟩
  unfold qpDecReqOwnC qpDecReqOwnAt qpDecReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [HB1 Hu]
  · isplitl [HB1]
    · iexists d1; iexact HB1
    isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem qpDecReqOwnC_any (l : Loc) (c : QpDecReqC) : qpDecReqOwnC (GF := GF) l c ⊢ qpDecReqAny l := by
  unfold qpDecReqOwnC qpDecReqOwnAt qpDecReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem qpDecReqOwnC_uf (l : Loc) (c : QpDecReqC) :
    qpDecReqOwnC (GF := GF) l c ⊢ ⌜ufWire qpDecReqSchema c.uf⌝ := by
  unfold qpDecReqOwnC qpDecReqOwnAt qpDecReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, -, %H⟩, -⟩
  ipureintro; exact H

open Iris.ProofMode in
theorem qpDecReqOwnAt_ownC (l : Loc) (c : QpDecReqC) (sc : w32) :
    qpDecReqOwnAt (GF := GF) l c sc ⊢ qpDecReqOwnC l c := by
  unfold qpDecReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*DecideRequest` at `l` holding `c` while it is decoded**, owned whole (the elements and the unknown
fields with their capacities, so that they can be appended to). -/
def qpDecReqDecSt (l : Loc) (c : QpDecReqC) : IProp GF :=
  iprop(∃ v : raxos.replica.src.DecideRequest,
    l ↦ v ∗ v.Ids' ↦* c.ids ∗ ownSliceCap GoString v.Ids' (DFrac.own 1) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem qpDecReqDecSt_own (l : Loc) (c : QpDecReqC) (hu : ufWire qpDecReqSchema c.uf) :
    qpDecReqDecSt (GF := GF) l c ⊢ qpDecReqOwnC l c := by
  unfold qpDecReqDecSt qpDecReqOwnC qpDecReqOwnAt qpDecReqOwnV
  iintro ⟨%v, Hl, HB1, -, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [HB1]
    · iexists (DFrac.own 1); iexact HB1
    isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem qpDecReqDecSt_any (l : Loc) (c : QpDecReqC) : qpDecReqDecSt (GF := GF) l c ⊢ qpDecReqAny l := by
  unfold qpDecReqDecSt qpDecReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end QpxPb
end EtcdGrove
end Perennial
