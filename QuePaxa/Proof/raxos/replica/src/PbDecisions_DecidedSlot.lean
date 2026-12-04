/-
**`raxos.replica.src.Decisions_DecidedSlot` as a protobuf message type at its wire content** (#37 S4 QuePaxa,
2026-12-04, pb37-h-qpx; `PbDecideRequest.lean` with two `int64`s, `Index` and `Proposer`, around its
`Ids`): its frozen, owned and decoded objects, its `PbModelC` data (its model its content), encoder and
`PbTypeC` instance `pbQpDecSlotC`, and its owned predicates `pbQpDecSlotO` (`PbOwned`). Nothing is registered (there is no registry
since #37 S5); `PbCodecOk pbQpDecSlotC` and `PbOwnedOk pbQpDecSlotC pbQpDecSlotO` are proved
(`PbDecisions_DecidedSlotCodecOk.lean`). A content **marshals** iff every element of `Ids` is valid UTF-8.
Frozen, owned and decoded objects as `DecideRequest`'s, the scalars beside the slice.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecisions_DecidedSlotWire
public import Proof.go_etcd_io.raft.v3.InvPbCore
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import QuePaxa.GeneratedProof.raxos.replica.src

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

instance [GooseExts] [GoGlobalContext] : PbGoType raxos.replica.src.Decisions_DecidedSlot :=
  ⟨raxos.replica.src.Decisions_DecidedSlot.ty⟩

namespace QpxPb
open EtcdPb QpxPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*Decisions_DecidedSlot`'s visible fields at `dq`**: the scalars `c`'s, the `Ids` slice `s1`. -/
def qpDecSlotFields (l : Loc) (dq : DFrac) (s1 : GoSlice) (c : QpDecSlotC) : IProp GF :=
  iprop(l.[raxos.replica.src.Decisions_DecidedSlot, go!"Index"] ↦{dq} c.index ∗
    l.[raxos.replica.src.Decisions_DecidedSlot, go!"Ids"] ↦{dq} s1 ∗
    l.[raxos.replica.src.Decisions_DecidedSlot, go!"Proposer"] ↦{dq} c.proposer)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def qpDecSlotCells (l : Loc) (c : QpDecSlotC) : IProp GF :=
  iprop(∃ s1 : GoSlice, qpDecSlotFields l DFrac.discard s1 c ∗ s1 ↦*□ c.ids)

instance qpDecSlotFields_persistent (l : Loc) (s1 : GoSlice) (c : QpDecSlotC) :
    Persistent (qpDecSlotFields (GF := GF) l DFrac.discard s1 c) := by
  unfold qpDecSlotFields; infer_instance

instance qpDecSlotCells_persistent (l : Loc) (c : QpDecSlotC) : Persistent (qpDecSlotCells (GF := GF) l c) := by
  unfold qpDecSlotCells; infer_instance

instance qpDecSlotCells_timeless (l : Loc) (c : QpDecSlotC) : Timeless (qpDecSlotCells (GF := GF) l c) := by
  unfold qpDecSlotCells qpDecSlotFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem qpDecSlotCells_agree (l : Loc) (c1 c2 : QpDecSlotC) :
    qpDecSlotCells (GF := GF) l c1 ⊢ qpDecSlotCells l c2 -∗
      ⌜c1.index = c2.index ∧ c1.ids = c2.ids ∧ c1.proposer = c2.proposer⌝ := by
  unfold qpDecSlotCells qpDecSlotFields
  iintro ⟨%s1, ⟨HF1, HF2, HF3⟩, HB1⟩ ⟨%s1', ⟨HF1', HF2', HF3'⟩, HB1'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HF3 HF3'
  subst h2
  ihave %e1 := ownSlice_agree _ _ _ _ _ $$ HB1 HB1'
  ipureintro; exact ⟨h1, e1, h3⟩

theorem qpDecSlotSize_congr (c1 c2 : QpDecSlotC)
    (h : c1.index = c2.index ∧ c1.ids = c2.ids ∧ c1.proposer = c2.proposer) (hu : c1.uf = c2.uf) :
    qpDecSlotSize c1 = qpDecSlotSize c2 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold qpDecSlotSize
  rw [h1, h2, h3, hu]

end defs

open Iris.ProofMode in
/-- **`Decisions_DecidedSlot`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_qpDecSlot [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF raxos.replica.src.Decisions_DecidedSlot where
  cells l uf n := iprop(∃ c : QpDecSlotC, qpDecSlotCells l c ∗ ⌜c.uf = uf ∧ qpDecSlotSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := qpDecSlotCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact qpDecSlotSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_qpDecSlot [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raxos.replica.src.Decisions_DecidedSlot l uf n =
      iprop(∃ c : QpDecSlotC, qpDecSlotCells l c ∗ ⌜c.uf = uf ∧ qpDecSlotSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*Decisions_DecidedSlot` holding exactly `c`** (see the file header). -/
def qpDecSlotRoC (l : Loc) (c : QpDecSlotC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ qpDecSlotCells l c ∗ pbMsg raxos.replica.src.Decisions_DecidedSlot l c.uf ∗
    ⌜ufWire qpDecSlotSchema c.uf⌝)

instance qpDecSlotRoC_persistent (l : Loc) (c : QpDecSlotC) : Persistent (qpDecSlotRoC (GF := GF) l c) := by
  unfold qpDecSlotRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbQpDecSlotC`'s `PbCodecOk` witness). -/
def qpDecSlotFresh (l : Loc) (c : QpDecSlotC) : IProp GF :=
  pbFresh raxos.replica.src.Decisions_DecidedSlot l c.uf (qpDecSlotSize c)

instance qpDecSlotFresh_persistent (l : Loc) (c : QpDecSlotC) : Persistent (qpDecSlotFresh (GF := GF) l c) := by
  unfold qpDecSlotFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `Decisions_DecidedSlot`'s visible fields are its carrier at its size. -/
theorem qpDecSlotRoC_cells (l : Loc) (c : QpDecSlotC) :
    qpDecSlotRoC (GF := GF) l c ⊢ pbCells raxos.replica.src.Decisions_DecidedSlot l c.uf (qpDecSlotSize c) := by
  rw [pbCells_qpDecSlot]
  unfold qpDecSlotRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the elements and the unknown fields' bytes at some fractions, the unknown
fields valid. -/
def qpDecSlotOwnV (v : raxos.replica.src.Decisions_DecidedSlot) (c : QpDecSlotC) : IProp GF :=
  iprop((∃ d, v.Ids' ↦*{d} c.ids) ∗ (∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Index' = c.index ∧ v.Proposer' = c.proposer ∧ ufWire qpDecSlotSchema c.uf⌝)

/-- **An owned `*Decisions_DecidedSlot` holding `c`, its size cache `sc`.** -/
def qpDecSlotOwnAt (l : Loc) (c : QpDecSlotC) (sc : w32) : IProp GF :=
  iprop(∃ v : raxos.replica.src.Decisions_DecidedSlot, l ↦ v ∗ qpDecSlotOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*Decisions_DecidedSlot` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def qpDecSlotOwnC (l : Loc) (c : QpDecSlotC) : IProp GF := iprop(∃ sc, qpDecSlotOwnAt l c sc)

/-- Any owned `*Decisions_DecidedSlot` (`PbOwned`'s `anyC`). -/
def qpDecSlotAny (l : Loc) : IProp GF := iprop(∃ v : raxos.replica.src.Decisions_DecidedSlot, l ↦ v)

/-- **The store of a `Decisions_DecidedSlot`** (`Store.lean`): the elements a fresh slice, `nil` if none. The unknown
fields are not stored (a program's literal cannot set them). -/
def qpDecSlotTree (m : QpDecSlotC) : VTree :=
  .strct raxos.replica.src.Decisions_DecidedSlot.ty
    [(go!"Index", go.int64), (go!"Ids", go.GoType.SliceType go.string), (go!"Proposer", go.int64)]
    [.leaf #m.index, bytesTree go.string m.ids, .leaf #m.proposer]

open Iris.ProofMode in
/-- **`Decisions_DecidedSlot` at its wire content: the data** (no axiom). Its model is its content. -/
def pbQpDecSlotM : PbModelC GF where
  ty := raxos.replica.src.Decisions_DecidedSlot.ty
  M := QpDecSlotC
  ro l m := iprop(∃ c, qpDecSlotRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := ∀ s ∈ m.ids, models_lab.pbcodec.utf8Valid s = true
  wire m bs := qpDecSlotDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val raxos.replica.src.Decisions_DecidedSlot))
  dec l m := iprop(∃ c, qpDecSlotOwnC l c ∗ ⌜id c = m⌝)
  C := QpDecSlotC
  roC := qpDecSlotRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(qpDecSlotSchema, c.uf)]
  size := qpDecSlotSize
  tree := qpDecSlotTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold qpDecSlotRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := qpDecSlotOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`Decisions_DecidedSlot`'s encoder**: `qpDecSlotEnc`, whose `enc_ok` is the round trip with `qpDecSlotEnc_length` (a
theorem: no axiom). -/
def pbQpDecSlotC : PbTypeC GF where
  data := pbQpDecSlotM
  encd := { enc := qpDecSlotEnc
            enc_ok := fun c hm hu hs => by
              have hl := qpDecSlotEnc_length c
              have hs' : qpDecSlotSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show qpDecSlotDecodeC (qpDecSlotEnc c) = some c
              exact qpDecSlotDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`Decisions_DecidedSlot`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbQpDecSlotO : PbOwned (pbQpDecSlotC (GF := GF)) where
  ownC := qpDecSlotOwnC
  ownCFresh l c := qpDecSlotOwnAt l c (cacheStore (qpDecSlotSize c))
  anyC := qpDecSlotAny

@[simp] theorem pbEncC_pbQpDecSlotC (c : QpDecSlotC) : pbEncC (pbQpDecSlotC (GF := GF)) c = qpDecSlotEnc c := rfl
@[simp] theorem pbQpDecSlotC_ty : (pbQpDecSlotC (GF := GF)).data.ty = raxos.replica.src.Decisions_DecidedSlot.ty := rfl
@[simp] theorem pbQpDecSlotC_roC : (pbQpDecSlotC (GF := GF)).data.roC = qpDecSlotRoC := rfl
@[simp] theorem pbQpDecSlotC_size : (pbQpDecSlotC (GF := GF)).data.size = qpDecSlotSize := rfl
@[simp] theorem pbQpDecSlotC_decC (l : Loc) (c : QpDecSlotC) :
    (pbQpDecSlotC (GF := GF)).data.decC l c = qpDecSlotOwnC l c := rfl
@[simp] theorem pbQpDecSlotC_blank (l : Loc) :
    (pbQpDecSlotC (GF := GF)).data.blank l = iprop(l ↦ (zero_val raxos.replica.src.Decisions_DecidedSlot)) := rfl
theorem pbQpDecSlotC_marshals (c : QpDecSlotC) :
    (pbQpDecSlotC (GF := GF)).data.marshals ((pbQpDecSlotC (GF := GF)).data.modelOf c) ↔
      ∀ s ∈ c.ids, models_lab.pbcodec.utf8Valid s = true := .rfl
theorem pbQpDecSlotC_ufValid (c : QpDecSlotC) :
    (pbQpDecSlotC (GF := GF)).data.ufValid c ↔ ufWire qpDecSlotSchema c.uf := by
  simp [PbModelC.ufValid, pbQpDecSlotC, pbQpDecSlotM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `Decisions_DecidedSlot`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its elements' and unknown fields' slices (a literal's unknown fields are nil: `ownSlice_nil`), any
size cache; the unknown fields valid (`[]` always is). -/
theorem qpDecSlotOwnC_intro (l : Loc) (v : raxos.replica.src.Decisions_DecidedSlot) (d1 du : DFrac)
    (ids : List (List w8)) (uf : List w8) (hu : ufWire qpDecSlotSchema uf) :
    l ↦ v ∗ v.Ids' ↦*{d1} ids ∗ v.unknownFields' ↦*{du} uf ⊢
      qpDecSlotOwnC (GF := GF) l ⟨v.Index', ids, v.Proposer', uf⟩ := by
  iintro ⟨Hl, HB1, Hu⟩
  unfold qpDecSlotOwnC qpDecSlotOwnAt qpDecSlotOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [HB1 Hu]
  · isplitl [HB1]
    · iexists d1; iexact HB1
    isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem qpDecSlotOwnC_any (l : Loc) (c : QpDecSlotC) : qpDecSlotOwnC (GF := GF) l c ⊢ qpDecSlotAny l := by
  unfold qpDecSlotOwnC qpDecSlotOwnAt qpDecSlotAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem qpDecSlotOwnC_uf (l : Loc) (c : QpDecSlotC) :
    qpDecSlotOwnC (GF := GF) l c ⊢ ⌜ufWire qpDecSlotSchema c.uf⌝ := by
  unfold qpDecSlotOwnC qpDecSlotOwnAt qpDecSlotOwnV
  iintro ⟨%sc, %v, -, ⟨-, -, %H⟩, -⟩
  ipureintro; exact H.2.2

open Iris.ProofMode in
theorem qpDecSlotOwnAt_ownC (l : Loc) (c : QpDecSlotC) (sc : w32) :
    qpDecSlotOwnAt (GF := GF) l c sc ⊢ qpDecSlotOwnC l c := by
  unfold qpDecSlotOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*Decisions_DecidedSlot` at `l` holding `c` while it is decoded**, owned whole (the elements and the unknown
fields with their capacities, so that they can be appended to). -/
def qpDecSlotDecSt (l : Loc) (c : QpDecSlotC) : IProp GF :=
  iprop(∃ v : raxos.replica.src.Decisions_DecidedSlot,
    l ↦ v ∗ ⌜v.Index' = c.index ∧ v.Proposer' = c.proposer⌝ ∗
    v.Ids' ↦* c.ids ∗ ownSliceCap GoString v.Ids' (DFrac.own 1) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem qpDecSlotDecSt_own (l : Loc) (c : QpDecSlotC) (hu : ufWire qpDecSlotSchema c.uf) :
    qpDecSlotDecSt (GF := GF) l c ⊢ qpDecSlotOwnC l c := by
  unfold qpDecSlotDecSt qpDecSlotOwnC qpDecSlotOwnAt qpDecSlotOwnV
  iintro ⟨%v, Hl, %Hs, HB1, -, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [HB1]
    · iexists (DFrac.own 1); iexact HB1
    isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs.1, Hs.2, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem qpDecSlotDecSt_any (l : Loc) (c : QpDecSlotC) : qpDecSlotDecSt (GF := GF) l c ⊢ qpDecSlotAny l := by
  unfold qpDecSlotDecSt qpDecSlotAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end QpxPb
end EtcdGrove
end Perennial
