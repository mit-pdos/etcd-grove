/-
**`raxos.replica.src.ProposerMessage_DecidedSlot` as a protobuf message type at its wire content** (#37 S4 QuePaxa,
2026-12-04, pb37-h-qpx; `PbDecideRequest.lean` with two `int64`s, `Index` and `Proposer`, around its
`Ids`): its frozen, owned and decoded objects, its `PbModelC` data (its model its content), encoder and
`PbTypeC` instance `pbQpPmSlotC`, and its owned predicates `pbQpPmSlotO` (`PbOwned`). Nothing is registered (there is no registry
since #37 S5); `PbCodecOk pbQpPmSlotC` and `PbOwnedOk pbQpPmSlotC pbQpPmSlotO` are proved
(`PbProposerMessage_DecidedSlotCodecOk.lean`). A content **marshals** iff every element of `Ids` is valid UTF-8.
Frozen, owned and decoded objects as `DecideRequest`'s, the scalars beside the slice.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_DecidedSlotWire
public import Proof.go_etcd_io.raft.v3.InvPbCore
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import QuePaxa.GeneratedProof.raxos.replica.src

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

instance [GooseExts] [GoGlobalContext] : PbGoType raxos.replica.src.ProposerMessage_DecidedSlot :=
  ⟨raxos.replica.src.ProposerMessage_DecidedSlot.ty⟩

namespace QpxPb
open EtcdPb QpxPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*ProposerMessage_DecidedSlot`'s visible fields at `dq`**: the scalars `c`'s, the `Ids` slice `s1`. -/
def qpPmSlotFields (l : Loc) (dq : DFrac) (s1 : GoSlice) (c : QpPmSlotC) : IProp GF :=
  iprop(l.[raxos.replica.src.ProposerMessage_DecidedSlot, go!"Index"] ↦{dq} c.index ∗
    l.[raxos.replica.src.ProposerMessage_DecidedSlot, go!"Ids"] ↦{dq} s1 ∗
    l.[raxos.replica.src.ProposerMessage_DecidedSlot, go!"Proposer"] ↦{dq} c.proposer)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def qpPmSlotCells (l : Loc) (c : QpPmSlotC) : IProp GF :=
  iprop(∃ s1 : GoSlice, qpPmSlotFields l DFrac.discard s1 c ∗ s1 ↦*□ c.ids)

instance qpPmSlotFields_persistent (l : Loc) (s1 : GoSlice) (c : QpPmSlotC) :
    Persistent (qpPmSlotFields (GF := GF) l DFrac.discard s1 c) := by
  unfold qpPmSlotFields; infer_instance

instance qpPmSlotCells_persistent (l : Loc) (c : QpPmSlotC) : Persistent (qpPmSlotCells (GF := GF) l c) := by
  unfold qpPmSlotCells; infer_instance

instance qpPmSlotCells_timeless (l : Loc) (c : QpPmSlotC) : Timeless (qpPmSlotCells (GF := GF) l c) := by
  unfold qpPmSlotCells qpPmSlotFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem qpPmSlotCells_agree (l : Loc) (c1 c2 : QpPmSlotC) :
    qpPmSlotCells (GF := GF) l c1 ⊢ qpPmSlotCells l c2 -∗
      ⌜c1.index = c2.index ∧ c1.ids = c2.ids ∧ c1.proposer = c2.proposer⌝ := by
  unfold qpPmSlotCells qpPmSlotFields
  iintro ⟨%s1, ⟨HF1, HF2, HF3⟩, HB1⟩ ⟨%s1', ⟨HF1', HF2', HF3'⟩, HB1'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HF3 HF3'
  subst h2
  ihave %e1 := ownSlice_agree _ _ _ _ _ $$ HB1 HB1'
  ipureintro; exact ⟨h1, e1, h3⟩

theorem qpPmSlotSize_congr (c1 c2 : QpPmSlotC)
    (h : c1.index = c2.index ∧ c1.ids = c2.ids ∧ c1.proposer = c2.proposer) (hu : c1.uf = c2.uf) :
    qpPmSlotSize c1 = qpPmSlotSize c2 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold qpPmSlotSize
  rw [h1, h2, h3, hu]

end defs

open Iris.ProofMode in
/-- **`ProposerMessage_DecidedSlot`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_qpPmSlot [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF raxos.replica.src.ProposerMessage_DecidedSlot where
  cells l uf n := iprop(∃ c : QpPmSlotC, qpPmSlotCells l c ∗ ⌜c.uf = uf ∧ qpPmSlotSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := qpPmSlotCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact qpPmSlotSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_qpPmSlot [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raxos.replica.src.ProposerMessage_DecidedSlot l uf n =
      iprop(∃ c : QpPmSlotC, qpPmSlotCells l c ∗ ⌜c.uf = uf ∧ qpPmSlotSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*ProposerMessage_DecidedSlot` holding exactly `c`** (see the file header). -/
def qpPmSlotRoC (l : Loc) (c : QpPmSlotC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ qpPmSlotCells l c ∗ pbMsg raxos.replica.src.ProposerMessage_DecidedSlot l c.uf ∗
    ⌜ufWire qpPmSlotSchema c.uf⌝)

instance qpPmSlotRoC_persistent (l : Loc) (c : QpPmSlotC) : Persistent (qpPmSlotRoC (GF := GF) l c) := by
  unfold qpPmSlotRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbQpPmSlotC`'s `PbCodecOk` witness). -/
def qpPmSlotFresh (l : Loc) (c : QpPmSlotC) : IProp GF :=
  pbFresh raxos.replica.src.ProposerMessage_DecidedSlot l c.uf (qpPmSlotSize c)

instance qpPmSlotFresh_persistent (l : Loc) (c : QpPmSlotC) : Persistent (qpPmSlotFresh (GF := GF) l c) := by
  unfold qpPmSlotFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `ProposerMessage_DecidedSlot`'s visible fields are its carrier at its size. -/
theorem qpPmSlotRoC_cells (l : Loc) (c : QpPmSlotC) :
    qpPmSlotRoC (GF := GF) l c ⊢ pbCells raxos.replica.src.ProposerMessage_DecidedSlot l c.uf (qpPmSlotSize c) := by
  rw [pbCells_qpPmSlot]
  unfold qpPmSlotRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the elements and the unknown fields' bytes at some fractions, the unknown
fields valid. -/
def qpPmSlotOwnV (v : raxos.replica.src.ProposerMessage_DecidedSlot) (c : QpPmSlotC) : IProp GF :=
  iprop((∃ d, v.Ids' ↦*{d} c.ids) ∗ (∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Index' = c.index ∧ v.Proposer' = c.proposer ∧ ufWire qpPmSlotSchema c.uf⌝)

/-- **An owned `*ProposerMessage_DecidedSlot` holding `c`, its size cache `sc`.** -/
def qpPmSlotOwnAt (l : Loc) (c : QpPmSlotC) (sc : w32) : IProp GF :=
  iprop(∃ v : raxos.replica.src.ProposerMessage_DecidedSlot, l ↦ v ∗ qpPmSlotOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*ProposerMessage_DecidedSlot` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def qpPmSlotOwnC (l : Loc) (c : QpPmSlotC) : IProp GF := iprop(∃ sc, qpPmSlotOwnAt l c sc)

/-- Any owned `*ProposerMessage_DecidedSlot` (`PbOwned`'s `anyC`). -/
def qpPmSlotAny (l : Loc) : IProp GF := iprop(∃ v : raxos.replica.src.ProposerMessage_DecidedSlot, l ↦ v)

/-- **The store of a `ProposerMessage_DecidedSlot`** (`Store.lean`): the elements a fresh slice, `nil` if none. The unknown
fields are not stored (a program's literal cannot set them). -/
def qpPmSlotTree (m : QpPmSlotC) : VTree :=
  .strct raxos.replica.src.ProposerMessage_DecidedSlot.ty
    [(go!"Index", go.int64), (go!"Ids", go.GoType.SliceType go.string), (go!"Proposer", go.int64)]
    [.leaf #m.index, bytesTree go.string m.ids, .leaf #m.proposer]

open Iris.ProofMode in
/-- **`ProposerMessage_DecidedSlot` at its wire content: the data** (no axiom). Its model is its content. -/
def pbQpPmSlotM : PbModelC GF where
  ty := raxos.replica.src.ProposerMessage_DecidedSlot.ty
  M := QpPmSlotC
  ro l m := iprop(∃ c, qpPmSlotRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := ∀ s ∈ m.ids, models_lab.pbcodec.utf8Valid s = true
  wire m bs := qpPmSlotDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val raxos.replica.src.ProposerMessage_DecidedSlot))
  dec l m := iprop(∃ c, qpPmSlotOwnC l c ∗ ⌜id c = m⌝)
  C := QpPmSlotC
  roC := qpPmSlotRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(qpPmSlotSchema, c.uf)]
  size := qpPmSlotSize
  tree := qpPmSlotTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold qpPmSlotRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := qpPmSlotOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`ProposerMessage_DecidedSlot`'s encoder**: `qpPmSlotEnc`, whose `enc_ok` is the round trip with `qpPmSlotEnc_length` (a
theorem: no axiom). -/
def pbQpPmSlotC : PbTypeC GF where
  data := pbQpPmSlotM
  encd := { enc := qpPmSlotEnc
            enc_ok := fun c hm hu hs => by
              have hl := qpPmSlotEnc_length c
              have hs' : qpPmSlotSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show qpPmSlotDecodeC (qpPmSlotEnc c) = some c
              exact qpPmSlotDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`ProposerMessage_DecidedSlot`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbQpPmSlotO : PbOwned (pbQpPmSlotC (GF := GF)) where
  ownC := qpPmSlotOwnC
  ownCFresh l c := qpPmSlotOwnAt l c (cacheStore (qpPmSlotSize c))
  anyC := qpPmSlotAny

@[simp] theorem pbEncC_pbQpPmSlotC (c : QpPmSlotC) : pbEncC (pbQpPmSlotC (GF := GF)) c = qpPmSlotEnc c := rfl
@[simp] theorem pbQpPmSlotC_ty : (pbQpPmSlotC (GF := GF)).data.ty = raxos.replica.src.ProposerMessage_DecidedSlot.ty := rfl
@[simp] theorem pbQpPmSlotC_roC : (pbQpPmSlotC (GF := GF)).data.roC = qpPmSlotRoC := rfl
@[simp] theorem pbQpPmSlotC_size : (pbQpPmSlotC (GF := GF)).data.size = qpPmSlotSize := rfl
@[simp] theorem pbQpPmSlotC_decC (l : Loc) (c : QpPmSlotC) :
    (pbQpPmSlotC (GF := GF)).data.decC l c = qpPmSlotOwnC l c := rfl
@[simp] theorem pbQpPmSlotC_blank (l : Loc) :
    (pbQpPmSlotC (GF := GF)).data.blank l = iprop(l ↦ (zero_val raxos.replica.src.ProposerMessage_DecidedSlot)) := rfl
theorem pbQpPmSlotC_marshals (c : QpPmSlotC) :
    (pbQpPmSlotC (GF := GF)).data.marshals ((pbQpPmSlotC (GF := GF)).data.modelOf c) ↔
      ∀ s ∈ c.ids, models_lab.pbcodec.utf8Valid s = true := .rfl
theorem pbQpPmSlotC_ufValid (c : QpPmSlotC) :
    (pbQpPmSlotC (GF := GF)).data.ufValid c ↔ ufWire qpPmSlotSchema c.uf := by
  simp [PbModelC.ufValid, pbQpPmSlotC, pbQpPmSlotM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `ProposerMessage_DecidedSlot`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its elements' and unknown fields' slices (a literal's unknown fields are nil: `ownSlice_nil`), any
size cache; the unknown fields valid (`[]` always is). -/
theorem qpPmSlotOwnC_intro (l : Loc) (v : raxos.replica.src.ProposerMessage_DecidedSlot) (d1 du : DFrac)
    (ids : List (List w8)) (uf : List w8) (hu : ufWire qpPmSlotSchema uf) :
    l ↦ v ∗ v.Ids' ↦*{d1} ids ∗ v.unknownFields' ↦*{du} uf ⊢
      qpPmSlotOwnC (GF := GF) l ⟨v.Index', ids, v.Proposer', uf⟩ := by
  iintro ⟨Hl, HB1, Hu⟩
  unfold qpPmSlotOwnC qpPmSlotOwnAt qpPmSlotOwnV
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
theorem qpPmSlotOwnC_any (l : Loc) (c : QpPmSlotC) : qpPmSlotOwnC (GF := GF) l c ⊢ qpPmSlotAny l := by
  unfold qpPmSlotOwnC qpPmSlotOwnAt qpPmSlotAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem qpPmSlotOwnC_uf (l : Loc) (c : QpPmSlotC) :
    qpPmSlotOwnC (GF := GF) l c ⊢ ⌜ufWire qpPmSlotSchema c.uf⌝ := by
  unfold qpPmSlotOwnC qpPmSlotOwnAt qpPmSlotOwnV
  iintro ⟨%sc, %v, -, ⟨-, -, %H⟩, -⟩
  ipureintro; exact H.2.2

open Iris.ProofMode in
theorem qpPmSlotOwnAt_ownC (l : Loc) (c : QpPmSlotC) (sc : w32) :
    qpPmSlotOwnAt (GF := GF) l c sc ⊢ qpPmSlotOwnC l c := by
  unfold qpPmSlotOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*ProposerMessage_DecidedSlot` at `l` holding `c` while it is decoded**, owned whole (the elements and the unknown
fields with their capacities, so that they can be appended to). -/
def qpPmSlotDecSt (l : Loc) (c : QpPmSlotC) : IProp GF :=
  iprop(∃ v : raxos.replica.src.ProposerMessage_DecidedSlot,
    l ↦ v ∗ ⌜v.Index' = c.index ∧ v.Proposer' = c.proposer⌝ ∗
    v.Ids' ↦* c.ids ∗ ownSliceCap GoString v.Ids' (DFrac.own 1) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem qpPmSlotDecSt_own (l : Loc) (c : QpPmSlotC) (hu : ufWire qpPmSlotSchema c.uf) :
    qpPmSlotDecSt (GF := GF) l c ⊢ qpPmSlotOwnC l c := by
  unfold qpPmSlotDecSt qpPmSlotOwnC qpPmSlotOwnAt qpPmSlotOwnV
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
theorem qpPmSlotDecSt_any (l : Loc) (c : QpPmSlotC) : qpPmSlotDecSt (GF := GF) l c ⊢ qpPmSlotAny l := by
  unfold qpPmSlotDecSt qpPmSlotAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end QpxPb
end EtcdGrove
end Perennial
