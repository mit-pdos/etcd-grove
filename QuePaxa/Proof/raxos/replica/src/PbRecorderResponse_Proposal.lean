/-
**`raxos.replica.src.RecorderResponse_Proposal` as a protobuf message type at its wire content** (#37 S4 QuePaxa,
2026-12-04, pb37-h-qpx2; `PbDecisions_DecidedSlot.lean` with three `int64`s, `Priority`, `ProposerId` and `ThreadId`, before its
`Ids`): its frozen, owned and decoded objects, its `PbModelC` data (its model its content), encoder and
`PbTypeC` instance `pbQpRrPropC`, and its owned predicates `pbQpRrPropO` (`PbOwned`). Not registered
(`pbModelOf`); `PbCodecOk pbQpRrPropC` and `PbOwnedOk pbQpRrPropC pbQpRrPropO` are proved
(`PbRecorderResponse_ProposalCodecOk.lean`). A content **marshals** iff every element of `Ids` is valid UTF-8.
Frozen, owned and decoded objects as `Decisions_DecidedSlot`'s, the scalars beside the slice.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbRecorderResponse_ProposalWire
public import Proof.go_etcd_io.raft.v3.InvPbCore
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import QuePaxa.GeneratedProof.raxos.replica.src

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

instance [GooseExts] [GoGlobalContext] : PbGoType raxos.replica.src.RecorderResponse_Proposal :=
  ⟨raxos.replica.src.RecorderResponse_Proposal.ty⟩

namespace QpxPb
open EtcdPb QpxPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*RecorderResponse_Proposal`'s visible fields at `dq`**: the scalars `c`'s, the `Ids` slice `s1`. -/
def qpRrPropFields (l : Loc) (dq : DFrac) (s1 : GoSlice) (c : QpRrPropC) : IProp GF :=
  iprop(l.[raxos.replica.src.RecorderResponse_Proposal, go!"Priority"] ↦{dq} c.priority ∗
    l.[raxos.replica.src.RecorderResponse_Proposal, go!"ProposerId"] ↦{dq} c.proposerId ∗
    l.[raxos.replica.src.RecorderResponse_Proposal, go!"ThreadId"] ↦{dq} c.threadId ∗
    l.[raxos.replica.src.RecorderResponse_Proposal, go!"Ids"] ↦{dq} s1)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def qpRrPropCells (l : Loc) (c : QpRrPropC) : IProp GF :=
  iprop(∃ s1 : GoSlice, qpRrPropFields l DFrac.discard s1 c ∗ s1 ↦*□ c.ids)

instance qpRrPropFields_persistent (l : Loc) (s1 : GoSlice) (c : QpRrPropC) :
    Persistent (qpRrPropFields (GF := GF) l DFrac.discard s1 c) := by
  unfold qpRrPropFields; infer_instance

instance qpRrPropCells_persistent (l : Loc) (c : QpRrPropC) : Persistent (qpRrPropCells (GF := GF) l c) := by
  unfold qpRrPropCells; infer_instance

instance qpRrPropCells_timeless (l : Loc) (c : QpRrPropC) : Timeless (qpRrPropCells (GF := GF) l c) := by
  unfold qpRrPropCells qpRrPropFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem qpRrPropCells_agree (l : Loc) (c1 c2 : QpRrPropC) :
    qpRrPropCells (GF := GF) l c1 ⊢ qpRrPropCells l c2 -∗
      ⌜c1.priority = c2.priority ∧ c1.proposerId = c2.proposerId ∧ c1.threadId = c2.threadId ∧ c1.ids = c2.ids⌝ := by
  unfold qpRrPropCells qpRrPropFields
  iintro ⟨%s1, ⟨HF1, HF2, HF3, HF4⟩, HB1⟩ ⟨%s1', ⟨HF1', HF2', HF3', HF4'⟩, HB1'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HF3 HF3'
  ihave %h4 := typedPointsto_agree_wand _ _ _ _ _ $$ HF4 HF4'
  subst h4
  ihave %e1 := ownSlice_agree _ _ _ _ _ $$ HB1 HB1'
  ipureintro; exact ⟨h1, h2, h3, e1⟩

theorem qpRrPropSize_congr (c1 c2 : QpRrPropC)
    (h : c1.priority = c2.priority ∧ c1.proposerId = c2.proposerId ∧ c1.threadId = c2.threadId ∧ c1.ids = c2.ids) (hu : c1.uf = c2.uf) :
    qpRrPropSize c1 = qpRrPropSize c2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold qpRrPropSize
  rw [h1, h2, h3, h4, hu]

end defs

open Iris.ProofMode in
/-- **`RecorderResponse_Proposal`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_qpRrProp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF raxos.replica.src.RecorderResponse_Proposal where
  cells l uf n := iprop(∃ c : QpRrPropC, qpRrPropCells l c ∗ ⌜c.uf = uf ∧ qpRrPropSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := qpRrPropCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact qpRrPropSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_qpRrProp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raxos.replica.src.RecorderResponse_Proposal l uf n =
      iprop(∃ c : QpRrPropC, qpRrPropCells l c ∗ ⌜c.uf = uf ∧ qpRrPropSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*RecorderResponse_Proposal` holding exactly `c`** (see the file header). -/
def qpRrPropRoC (l : Loc) (c : QpRrPropC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ qpRrPropCells l c ∗ pbMsg raxos.replica.src.RecorderResponse_Proposal l c.uf ∗
    ⌜ufWire qpRrPropSchema c.uf⌝)

instance qpRrPropRoC_persistent (l : Loc) (c : QpRrPropC) : Persistent (qpRrPropRoC (GF := GF) l c) := by
  unfold qpRrPropRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbQpRrPropC`'s `PbCodecOk` witness). -/
def qpRrPropFresh (l : Loc) (c : QpRrPropC) : IProp GF :=
  pbFresh raxos.replica.src.RecorderResponse_Proposal l c.uf (qpRrPropSize c)

instance qpRrPropFresh_persistent (l : Loc) (c : QpRrPropC) : Persistent (qpRrPropFresh (GF := GF) l c) := by
  unfold qpRrPropFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `RecorderResponse_Proposal`'s visible fields are its carrier at its size. -/
theorem qpRrPropRoC_cells (l : Loc) (c : QpRrPropC) :
    qpRrPropRoC (GF := GF) l c ⊢ pbCells raxos.replica.src.RecorderResponse_Proposal l c.uf (qpRrPropSize c) := by
  rw [pbCells_qpRrProp]
  unfold qpRrPropRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the elements and the unknown fields' bytes at some fractions, the unknown
fields valid. -/
def qpRrPropOwnV (v : raxos.replica.src.RecorderResponse_Proposal) (c : QpRrPropC) : IProp GF :=
  iprop((∃ d, v.Ids' ↦*{d} c.ids) ∗ (∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Priority' = c.priority ∧ v.ProposerId' = c.proposerId ∧ v.ThreadId' = c.threadId ∧
      ufWire qpRrPropSchema c.uf⌝)

/-- **An owned `*RecorderResponse_Proposal` holding `c`, its size cache `sc`.** -/
def qpRrPropOwnAt (l : Loc) (c : QpRrPropC) (sc : w32) : IProp GF :=
  iprop(∃ v : raxos.replica.src.RecorderResponse_Proposal, l ↦ v ∗ qpRrPropOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*RecorderResponse_Proposal` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def qpRrPropOwnC (l : Loc) (c : QpRrPropC) : IProp GF := iprop(∃ sc, qpRrPropOwnAt l c sc)

/-- Any owned `*RecorderResponse_Proposal` (`PbOwned`'s `anyC`). -/
def qpRrPropAny (l : Loc) : IProp GF := iprop(∃ v : raxos.replica.src.RecorderResponse_Proposal, l ↦ v)

/-- **The store of a `RecorderResponse_Proposal`** (`Store.lean`): the elements a fresh slice, `nil` if none. The unknown
fields are not stored (a program's literal cannot set them). -/
def qpRrPropTree (m : QpRrPropC) : VTree :=
  .strct raxos.replica.src.RecorderResponse_Proposal.ty
    [(go!"Priority", go.int64), (go!"ProposerId", go.int64), (go!"ThreadId", go.int64),
     (go!"Ids", go.GoType.SliceType go.string)]
    [.leaf #m.priority, .leaf #m.proposerId, .leaf #m.threadId, bytesTree go.string m.ids]

open Iris.ProofMode in
/-- **`RecorderResponse_Proposal` at its wire content: the data** (no axiom). Its model is its content. -/
def pbQpRrPropM : PbModelC GF where
  ty := raxos.replica.src.RecorderResponse_Proposal.ty
  M := QpRrPropC
  ro l m := iprop(∃ c, qpRrPropRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := ∀ s ∈ m.ids, models_lab.pbcodec.utf8Valid s = true
  wire m bs := qpRrPropDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val raxos.replica.src.RecorderResponse_Proposal))
  dec l m := iprop(∃ c, qpRrPropOwnC l c ∗ ⌜id c = m⌝)
  C := QpRrPropC
  roC := qpRrPropRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(qpRrPropSchema, c.uf)]
  size := qpRrPropSize
  tree := qpRrPropTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold qpRrPropRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := qpRrPropOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`RecorderResponse_Proposal`'s encoder**: `qpRrPropEnc`, whose `enc_ok` is the round trip with `qpRrPropEnc_length` (a
theorem: no axiom). -/
def pbQpRrPropC : PbTypeC GF where
  data := pbQpRrPropM
  encd := { enc := qpRrPropEnc
            enc_ok := fun c hm hu hs => by
              have hl := qpRrPropEnc_length c
              have hs' : qpRrPropSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show qpRrPropDecodeC (qpRrPropEnc c) = some c
              exact qpRrPropDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`RecorderResponse_Proposal`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbQpRrPropO : PbOwned (pbQpRrPropC (GF := GF)) where
  ownC := qpRrPropOwnC
  ownCFresh l c := qpRrPropOwnAt l c (cacheStore (qpRrPropSize c))
  anyC := qpRrPropAny

@[simp] theorem pbEncC_pbQpRrPropC (c : QpRrPropC) : pbEncC (pbQpRrPropC (GF := GF)) c = qpRrPropEnc c := rfl
@[simp] theorem pbQpRrPropC_ty : (pbQpRrPropC (GF := GF)).data.ty = raxos.replica.src.RecorderResponse_Proposal.ty := rfl
@[simp] theorem pbQpRrPropC_roC : (pbQpRrPropC (GF := GF)).data.roC = qpRrPropRoC := rfl
@[simp] theorem pbQpRrPropC_size : (pbQpRrPropC (GF := GF)).data.size = qpRrPropSize := rfl
@[simp] theorem pbQpRrPropC_decC (l : Loc) (c : QpRrPropC) :
    (pbQpRrPropC (GF := GF)).data.decC l c = qpRrPropOwnC l c := rfl
@[simp] theorem pbQpRrPropC_blank (l : Loc) :
    (pbQpRrPropC (GF := GF)).data.blank l = iprop(l ↦ (zero_val raxos.replica.src.RecorderResponse_Proposal)) := rfl
theorem pbQpRrPropC_marshals (c : QpRrPropC) :
    (pbQpRrPropC (GF := GF)).data.marshals ((pbQpRrPropC (GF := GF)).data.modelOf c) ↔
      ∀ s ∈ c.ids, models_lab.pbcodec.utf8Valid s = true := .rfl
theorem pbQpRrPropC_ufValid (c : QpRrPropC) :
    (pbQpRrPropC (GF := GF)).data.ufValid c ↔ ufWire qpRrPropSchema c.uf := by
  simp [PbModelC.ufValid, pbQpRrPropC, pbQpRrPropM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `RecorderResponse_Proposal`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its elements' and unknown fields' slices (a literal's unknown fields are nil: `ownSlice_nil`), any
size cache; the unknown fields valid (`[]` always is). -/
theorem qpRrPropOwnC_intro (l : Loc) (v : raxos.replica.src.RecorderResponse_Proposal) (d1 du : DFrac)
    (ids : List (List w8)) (uf : List w8) (hu : ufWire qpRrPropSchema uf) :
    l ↦ v ∗ v.Ids' ↦*{d1} ids ∗ v.unknownFields' ↦*{du} uf ⊢
      qpRrPropOwnC (GF := GF) l ⟨v.Priority', v.ProposerId', v.ThreadId', ids, uf⟩ := by
  iintro ⟨Hl, HB1, Hu⟩
  unfold qpRrPropOwnC qpRrPropOwnAt qpRrPropOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [HB1 Hu]
  · isplitl [HB1]
    · iexists d1; iexact HB1
    isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, rfl, rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem qpRrPropOwnC_any (l : Loc) (c : QpRrPropC) : qpRrPropOwnC (GF := GF) l c ⊢ qpRrPropAny l := by
  unfold qpRrPropOwnC qpRrPropOwnAt qpRrPropAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem qpRrPropOwnC_uf (l : Loc) (c : QpRrPropC) :
    qpRrPropOwnC (GF := GF) l c ⊢ ⌜ufWire qpRrPropSchema c.uf⌝ := by
  unfold qpRrPropOwnC qpRrPropOwnAt qpRrPropOwnV
  iintro ⟨%sc, %v, -, ⟨-, -, %H⟩, -⟩
  ipureintro; exact H.2.2.2

open Iris.ProofMode in
theorem qpRrPropOwnAt_ownC (l : Loc) (c : QpRrPropC) (sc : w32) :
    qpRrPropOwnAt (GF := GF) l c sc ⊢ qpRrPropOwnC l c := by
  unfold qpRrPropOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*RecorderResponse_Proposal` at `l` holding `c` while it is decoded**, owned whole (the elements and the unknown
fields with their capacities, so that they can be appended to). -/
def qpRrPropDecSt (l : Loc) (c : QpRrPropC) : IProp GF :=
  iprop(∃ v : raxos.replica.src.RecorderResponse_Proposal,
    l ↦ v ∗ ⌜v.Priority' = c.priority ∧ v.ProposerId' = c.proposerId ∧ v.ThreadId' = c.threadId⌝ ∗
    v.Ids' ↦* c.ids ∗ ownSliceCap GoString v.Ids' (DFrac.own 1) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem qpRrPropDecSt_own (l : Loc) (c : QpRrPropC) (hu : ufWire qpRrPropSchema c.uf) :
    qpRrPropDecSt (GF := GF) l c ⊢ qpRrPropOwnC l c := by
  unfold qpRrPropDecSt qpRrPropOwnC qpRrPropOwnAt qpRrPropOwnV
  iintro ⟨%v, Hl, %Hs, HB1, -, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [HB1]
    · iexists (DFrac.own 1); iexact HB1
    isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs.1, Hs.2.1, Hs.2.2, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem qpRrPropDecSt_any (l : Loc) (c : QpRrPropC) : qpRrPropDecSt (GF := GF) l c ⊢ qpRrPropAny l := by
  unfold qpRrPropDecSt qpRrPropAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end QpxPb
end EtcdGrove
end Perennial
