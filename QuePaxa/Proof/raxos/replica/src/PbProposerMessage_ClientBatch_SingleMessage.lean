/-
**`raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage` as a protobuf message type at its wire content** (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.AuthRoleAddRequest's files renamed; by the
S4.1 recipe: `LeaseStatus`'s files with its `int64` a proto3 `string`, whose content **marshals** iff valid
UTF-8, as `LeaseGrantResponse`'s; batch D): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbQpPmSingleC`, and its owned predicates `pbQpPmSingleO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbQpPmSingleC` and `PbOwnedOk pbQpPmSingleC pbQpPmSingleO` are proved (`PbProposerMessage_ClientBatch_SingleMessageCodecOk.lean`).

- **Frozen** (`qpPmSingleRoC l c`): the visible fields `↦□` (`qpPmSingleCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `qpPmSingleSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`qpPmSingleOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`qpPmSingleOwnC_intro`).
- **Decoded** (`qpPmSingleDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `qpPmSingleDecSt_own` makes it the owned object.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_ClientBatch_SingleMessageWire
public import Proof.go_etcd_io.raft.v3.InvPbCore
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import QuePaxa.GeneratedProof.raxos.replica.src

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

instance [GooseExts] [GoGlobalContext] : PbGoType raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage :=
  ⟨raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage.ty⟩

namespace QpxPb
open EtcdPb QpxPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*ProposerMessage_ClientBatch_SingleMessage`'s visible fields at `dq`**. -/
def qpPmSingleFields (l : Loc) (dq : DFrac) (c : QpPmSingleC) : IProp GF :=
  iprop(l.[raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage, go!"Message"] ↦{dq} c.name)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def qpPmSingleCells (l : Loc) (c : QpPmSingleC) : IProp GF :=
  qpPmSingleFields l DFrac.discard c

instance qpPmSingleFields_persistent (l : Loc) (c : QpPmSingleC) :
    Persistent (qpPmSingleFields (GF := GF) l DFrac.discard  c) := by
  unfold qpPmSingleFields; infer_instance

instance qpPmSingleCells_persistent (l : Loc) (c : QpPmSingleC) : Persistent (qpPmSingleCells (GF := GF) l c) := by
  unfold qpPmSingleCells; infer_instance

instance qpPmSingleCells_timeless (l : Loc) (c : QpPmSingleC) : Timeless (qpPmSingleCells (GF := GF) l c) := by
  unfold qpPmSingleCells qpPmSingleFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem qpPmSingleCells_agree (l : Loc) (c1 c2 : QpPmSingleC) :
    qpPmSingleCells (GF := GF) l c1 ⊢ qpPmSingleCells l c2 -∗ ⌜c1.name = c2.name⌝ := by
  unfold qpPmSingleCells qpPmSingleFields
  iintro HF1 HF1'
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ipureintro; exact h1

theorem qpPmSingleSize_congr (c1 c2 : QpPmSingleC) (h : c1.name = c2.name) (hu : c1.uf = c2.uf) :
    qpPmSingleSize c1 = qpPmSingleSize c2 := by
  have h1 := h
  unfold qpPmSingleSize
  rw [h1, hu]

end defs

open Iris.ProofMode in
/-- **`ProposerMessage_ClientBatch_SingleMessage`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_qpPmSingle [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage where
  cells l uf n := iprop(∃ c : QpPmSingleC, qpPmSingleCells l c ∗ ⌜c.uf = uf ∧ qpPmSingleSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := qpPmSingleCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact qpPmSingleSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_qpPmSingle [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage l uf n =
      iprop(∃ c : QpPmSingleC, qpPmSingleCells l c ∗ ⌜c.uf = uf ∧ qpPmSingleSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*ProposerMessage_ClientBatch_SingleMessage` holding exactly `c`** (see the file header). -/
def qpPmSingleRoC (l : Loc) (c : QpPmSingleC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ qpPmSingleCells l c ∗ pbMsg raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage l c.uf ∗ ⌜ufWire qpPmSingleSchema c.uf⌝)

instance qpPmSingleRoC_persistent (l : Loc) (c : QpPmSingleC) : Persistent (qpPmSingleRoC (GF := GF) l c) := by
  unfold qpPmSingleRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbQpPmSingleC`'s `PbCodecOk` witness). -/
def qpPmSingleFresh (l : Loc) (c : QpPmSingleC) : IProp GF :=
  pbFresh raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage l c.uf (qpPmSingleSize c)

instance qpPmSingleFresh_persistent (l : Loc) (c : QpPmSingleC) : Persistent (qpPmSingleFresh (GF := GF) l c) := by
  unfold qpPmSingleFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `ProposerMessage_ClientBatch_SingleMessage`'s visible fields are its carrier at its size. -/
theorem qpPmSingleRoC_cells (l : Loc) (c : QpPmSingleC) :
    qpPmSingleRoC (GF := GF) l c ⊢ pbCells raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage l c.uf (qpPmSingleSize c) := by
  rw [pbCells_qpPmSingle]
  unfold qpPmSingleRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def qpPmSingleOwnV (v : raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage) (c : QpPmSingleC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Message' = c.name ∧ ufWire qpPmSingleSchema c.uf⌝)

/-- **An owned `*ProposerMessage_ClientBatch_SingleMessage` holding `c`, its size cache `sc`.** -/
def qpPmSingleOwnAt (l : Loc) (c : QpPmSingleC) (sc : w32) : IProp GF :=
  iprop(∃ v : raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage, l ↦ v ∗ qpPmSingleOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*ProposerMessage_ClientBatch_SingleMessage` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def qpPmSingleOwnC (l : Loc) (c : QpPmSingleC) : IProp GF := iprop(∃ sc, qpPmSingleOwnAt l c sc)

/-- Any owned `*ProposerMessage_ClientBatch_SingleMessage` (`PbOwned`'s `anyC`). -/
def qpPmSingleAny (l : Loc) : IProp GF := iprop(∃ v : raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage, l ↦ v)

/-- **The store of a `ProposerMessage_ClientBatch_SingleMessage`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def qpPmSingleTree (m : QpPmSingleC) : VTree :=
  .strct raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage.ty
    [(go!"Message", go.string)]
    [.leaf #m.name]

open Iris.ProofMode in
/-- **`ProposerMessage_ClientBatch_SingleMessage` at its wire content: the data** (no axiom). Its model is its content. -/
def pbQpPmSingleM : PbModelC GF where
  ty := raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage.ty
  M := QpPmSingleC
  ro l m := iprop(∃ c, qpPmSingleRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := models_lab.pbcodec.utf8Valid m.name = true
  wire m bs := qpPmSingleDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage))
  dec l m := iprop(∃ c, qpPmSingleOwnC l c ∗ ⌜id c = m⌝)
  C := QpPmSingleC
  roC := qpPmSingleRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(qpPmSingleSchema, c.uf)]
  size := qpPmSingleSize
  tree := qpPmSingleTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold qpPmSingleRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := qpPmSingleOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`ProposerMessage_ClientBatch_SingleMessage`'s encoder**: `qpPmSingleEnc`, whose `enc_ok` is the round trip with `qpPmSingleEnc_length` (a
theorem: no axiom). -/
def pbQpPmSingleC : PbTypeC GF where
  data := pbQpPmSingleM
  encd := { enc := qpPmSingleEnc
            enc_ok := fun c hm hu hs => by
              have hl := qpPmSingleEnc_length c
              have hs' : qpPmSingleSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show qpPmSingleDecodeC (qpPmSingleEnc c) = some c
              exact qpPmSingleDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`ProposerMessage_ClientBatch_SingleMessage`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbQpPmSingleO : PbOwned (pbQpPmSingleC (GF := GF)) where
  ownC := qpPmSingleOwnC
  ownCFresh l c := qpPmSingleOwnAt l c (cacheStore (qpPmSingleSize c))
  anyC := qpPmSingleAny

@[simp] theorem pbEncC_pbQpPmSingleC (c : QpPmSingleC) : pbEncC (pbQpPmSingleC (GF := GF)) c = qpPmSingleEnc c := rfl
@[simp] theorem pbQpPmSingleC_ty : (pbQpPmSingleC (GF := GF)).data.ty = raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage.ty := rfl
@[simp] theorem pbQpPmSingleC_roC : (pbQpPmSingleC (GF := GF)).data.roC = qpPmSingleRoC := rfl
@[simp] theorem pbQpPmSingleC_size : (pbQpPmSingleC (GF := GF)).data.size = qpPmSingleSize := rfl
@[simp] theorem pbQpPmSingleC_decC (l : Loc) (c : QpPmSingleC) :
    (pbQpPmSingleC (GF := GF)).data.decC l c = qpPmSingleOwnC l c := rfl
@[simp] theorem pbQpPmSingleC_blank (l : Loc) :
    (pbQpPmSingleC (GF := GF)).data.blank l = iprop(l ↦ (zero_val raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage)) := rfl
theorem pbQpPmSingleC_marshals (c : QpPmSingleC) :
    (pbQpPmSingleC (GF := GF)).data.marshals ((pbQpPmSingleC (GF := GF)).data.modelOf c) ↔
      models_lab.pbcodec.utf8Valid c.name = true := .rfl
theorem pbQpPmSingleC_ufValid (c : QpPmSingleC) :
    (pbQpPmSingleC (GF := GF)).data.ufValid c ↔ ufWire qpPmSingleSchema c.uf := by
  simp [PbModelC.ufValid, pbQpPmSingleC, pbQpPmSingleM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `ProposerMessage_ClientBatch_SingleMessage`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem qpPmSingleOwnC_intro (l : Loc) (v : raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage) (du : DFrac)
    (uf : List w8) (hu : ufWire qpPmSingleSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      qpPmSingleOwnC (GF := GF) l
        ⟨v.Message', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold qpPmSingleOwnC qpPmSingleOwnAt qpPmSingleOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem qpPmSingleOwnC_any (l : Loc) (c : QpPmSingleC) : qpPmSingleOwnC (GF := GF) l c ⊢ qpPmSingleAny l := by
  unfold qpPmSingleOwnC qpPmSingleOwnAt qpPmSingleAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem qpPmSingleOwnC_uf (l : Loc) (c : QpPmSingleC) :
    qpPmSingleOwnC (GF := GF) l c ⊢ ⌜ufWire qpPmSingleSchema c.uf⌝ := by
  unfold qpPmSingleOwnC qpPmSingleOwnAt qpPmSingleOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem qpPmSingleOwnAt_ownC (l : Loc) (c : QpPmSingleC) (sc : w32) :
    qpPmSingleOwnAt (GF := GF) l c sc ⊢ qpPmSingleOwnC l c := by
  unfold qpPmSingleOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*ProposerMessage_ClientBatch_SingleMessage` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def qpPmSingleDecSt (l : Loc) (c : QpPmSingleC) : IProp GF :=
  iprop(∃ v : raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage,
    l ↦ v ∗ ⌜v.Message' = c.name⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem qpPmSingleDecSt_own (l : Loc) (c : QpPmSingleC) (hu : ufWire qpPmSingleSchema c.uf) :
    qpPmSingleDecSt (GF := GF) l c ⊢ qpPmSingleOwnC l c := by
  unfold qpPmSingleDecSt qpPmSingleOwnC qpPmSingleOwnAt qpPmSingleOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem qpPmSingleDecSt_any (l : Loc) (c : QpPmSingleC) : qpPmSingleDecSt (GF := GF) l c ⊢ qpPmSingleAny l := by
  unfold qpPmSingleDecSt qpPmSingleAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end QpxPb
end EtcdGrove
end Perennial
