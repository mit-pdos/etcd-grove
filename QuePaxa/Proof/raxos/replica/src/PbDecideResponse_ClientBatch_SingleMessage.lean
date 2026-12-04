/-
**`raxos.replica.src.DecideResponse_ClientBatch_SingleMessage` as a protobuf message type at its wire content** (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.AuthRoleAddRequest's files renamed; by the
S4.1 recipe: `LeaseStatus`'s files with its `int64` a proto3 `string`, whose content **marshals** iff valid
UTF-8, as `LeaseGrantResponse`'s; batch D): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbQpDrSingleC`, and its owned predicates `pbQpDrSingleO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbQpDrSingleC` and `PbOwnedOk pbQpDrSingleC pbQpDrSingleO` are proved (`PbDecideResponse_ClientBatch_SingleMessageCodecOk.lean`).

- **Frozen** (`qpDrSingleRoC l c`): the visible fields `↦□` (`qpDrSingleCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `qpDrSingleSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`qpDrSingleOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`qpDrSingleOwnC_intro`).
- **Decoded** (`qpDrSingleDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `qpDrSingleDecSt_own` makes it the owned object.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecideResponse_ClientBatch_SingleMessageWire
public import Proof.go_etcd_io.raft.v3.InvPbCore
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import QuePaxa.GeneratedProof.raxos.replica.src

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

instance [GooseExts] [GoGlobalContext] : PbGoType raxos.replica.src.DecideResponse_ClientBatch_SingleMessage :=
  ⟨raxos.replica.src.DecideResponse_ClientBatch_SingleMessage.ty⟩

namespace QpxPb
open EtcdPb QpxPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*DecideResponse_ClientBatch_SingleMessage`'s visible fields at `dq`**. -/
def qpDrSingleFields (l : Loc) (dq : DFrac) (c : QpDrSingleC) : IProp GF :=
  iprop(l.[raxos.replica.src.DecideResponse_ClientBatch_SingleMessage, go!"Message"] ↦{dq} c.name)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def qpDrSingleCells (l : Loc) (c : QpDrSingleC) : IProp GF :=
  qpDrSingleFields l DFrac.discard c

instance qpDrSingleFields_persistent (l : Loc) (c : QpDrSingleC) :
    Persistent (qpDrSingleFields (GF := GF) l DFrac.discard  c) := by
  unfold qpDrSingleFields; infer_instance

instance qpDrSingleCells_persistent (l : Loc) (c : QpDrSingleC) : Persistent (qpDrSingleCells (GF := GF) l c) := by
  unfold qpDrSingleCells; infer_instance

instance qpDrSingleCells_timeless (l : Loc) (c : QpDrSingleC) : Timeless (qpDrSingleCells (GF := GF) l c) := by
  unfold qpDrSingleCells qpDrSingleFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem qpDrSingleCells_agree (l : Loc) (c1 c2 : QpDrSingleC) :
    qpDrSingleCells (GF := GF) l c1 ⊢ qpDrSingleCells l c2 -∗ ⌜c1.name = c2.name⌝ := by
  unfold qpDrSingleCells qpDrSingleFields
  iintro HF1 HF1'
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ipureintro; exact h1

theorem qpDrSingleSize_congr (c1 c2 : QpDrSingleC) (h : c1.name = c2.name) (hu : c1.uf = c2.uf) :
    qpDrSingleSize c1 = qpDrSingleSize c2 := by
  have h1 := h
  unfold qpDrSingleSize
  rw [h1, hu]

end defs

open Iris.ProofMode in
/-- **`DecideResponse_ClientBatch_SingleMessage`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_qpDrSingle [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF raxos.replica.src.DecideResponse_ClientBatch_SingleMessage where
  cells l uf n := iprop(∃ c : QpDrSingleC, qpDrSingleCells l c ∗ ⌜c.uf = uf ∧ qpDrSingleSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := qpDrSingleCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact qpDrSingleSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_qpDrSingle [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raxos.replica.src.DecideResponse_ClientBatch_SingleMessage l uf n =
      iprop(∃ c : QpDrSingleC, qpDrSingleCells l c ∗ ⌜c.uf = uf ∧ qpDrSingleSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*DecideResponse_ClientBatch_SingleMessage` holding exactly `c`** (see the file header). -/
def qpDrSingleRoC (l : Loc) (c : QpDrSingleC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ qpDrSingleCells l c ∗ pbMsg raxos.replica.src.DecideResponse_ClientBatch_SingleMessage l c.uf ∗ ⌜ufWire qpDrSingleSchema c.uf⌝)

instance qpDrSingleRoC_persistent (l : Loc) (c : QpDrSingleC) : Persistent (qpDrSingleRoC (GF := GF) l c) := by
  unfold qpDrSingleRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbQpDrSingleC`'s `PbCodecOk` witness). -/
def qpDrSingleFresh (l : Loc) (c : QpDrSingleC) : IProp GF :=
  pbFresh raxos.replica.src.DecideResponse_ClientBatch_SingleMessage l c.uf (qpDrSingleSize c)

instance qpDrSingleFresh_persistent (l : Loc) (c : QpDrSingleC) : Persistent (qpDrSingleFresh (GF := GF) l c) := by
  unfold qpDrSingleFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `DecideResponse_ClientBatch_SingleMessage`'s visible fields are its carrier at its size. -/
theorem qpDrSingleRoC_cells (l : Loc) (c : QpDrSingleC) :
    qpDrSingleRoC (GF := GF) l c ⊢ pbCells raxos.replica.src.DecideResponse_ClientBatch_SingleMessage l c.uf (qpDrSingleSize c) := by
  rw [pbCells_qpDrSingle]
  unfold qpDrSingleRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def qpDrSingleOwnV (v : raxos.replica.src.DecideResponse_ClientBatch_SingleMessage) (c : QpDrSingleC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Message' = c.name ∧ ufWire qpDrSingleSchema c.uf⌝)

/-- **An owned `*DecideResponse_ClientBatch_SingleMessage` holding `c`, its size cache `sc`.** -/
def qpDrSingleOwnAt (l : Loc) (c : QpDrSingleC) (sc : w32) : IProp GF :=
  iprop(∃ v : raxos.replica.src.DecideResponse_ClientBatch_SingleMessage, l ↦ v ∗ qpDrSingleOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*DecideResponse_ClientBatch_SingleMessage` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def qpDrSingleOwnC (l : Loc) (c : QpDrSingleC) : IProp GF := iprop(∃ sc, qpDrSingleOwnAt l c sc)

/-- Any owned `*DecideResponse_ClientBatch_SingleMessage` (`PbOwned`'s `anyC`). -/
def qpDrSingleAny (l : Loc) : IProp GF := iprop(∃ v : raxos.replica.src.DecideResponse_ClientBatch_SingleMessage, l ↦ v)

/-- **The store of a `DecideResponse_ClientBatch_SingleMessage`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def qpDrSingleTree (m : QpDrSingleC) : VTree :=
  .strct raxos.replica.src.DecideResponse_ClientBatch_SingleMessage.ty
    [(go!"Message", go.string)]
    [.leaf #m.name]

open Iris.ProofMode in
/-- **`DecideResponse_ClientBatch_SingleMessage` at its wire content: the data** (no axiom). Its model is its content. -/
def pbQpDrSingleM : PbModelC GF where
  ty := raxos.replica.src.DecideResponse_ClientBatch_SingleMessage.ty
  M := QpDrSingleC
  ro l m := iprop(∃ c, qpDrSingleRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := models_lab.pbcodec.utf8Valid m.name = true
  wire m bs := qpDrSingleDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val raxos.replica.src.DecideResponse_ClientBatch_SingleMessage))
  dec l m := iprop(∃ c, qpDrSingleOwnC l c ∗ ⌜id c = m⌝)
  C := QpDrSingleC
  roC := qpDrSingleRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(qpDrSingleSchema, c.uf)]
  size := qpDrSingleSize
  tree := qpDrSingleTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold qpDrSingleRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := qpDrSingleOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`DecideResponse_ClientBatch_SingleMessage`'s encoder**: `qpDrSingleEnc`, whose `enc_ok` is the round trip with `qpDrSingleEnc_length` (a
theorem: no axiom). -/
def pbQpDrSingleC : PbTypeC GF where
  data := pbQpDrSingleM
  encd := { enc := qpDrSingleEnc
            enc_ok := fun c hm hu hs => by
              have hl := qpDrSingleEnc_length c
              have hs' : qpDrSingleSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show qpDrSingleDecodeC (qpDrSingleEnc c) = some c
              exact qpDrSingleDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`DecideResponse_ClientBatch_SingleMessage`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbQpDrSingleO : PbOwned (pbQpDrSingleC (GF := GF)) where
  ownC := qpDrSingleOwnC
  ownCFresh l c := qpDrSingleOwnAt l c (cacheStore (qpDrSingleSize c))
  anyC := qpDrSingleAny

@[simp] theorem pbEncC_pbQpDrSingleC (c : QpDrSingleC) : pbEncC (pbQpDrSingleC (GF := GF)) c = qpDrSingleEnc c := rfl
@[simp] theorem pbQpDrSingleC_ty : (pbQpDrSingleC (GF := GF)).data.ty = raxos.replica.src.DecideResponse_ClientBatch_SingleMessage.ty := rfl
@[simp] theorem pbQpDrSingleC_roC : (pbQpDrSingleC (GF := GF)).data.roC = qpDrSingleRoC := rfl
@[simp] theorem pbQpDrSingleC_size : (pbQpDrSingleC (GF := GF)).data.size = qpDrSingleSize := rfl
@[simp] theorem pbQpDrSingleC_decC (l : Loc) (c : QpDrSingleC) :
    (pbQpDrSingleC (GF := GF)).data.decC l c = qpDrSingleOwnC l c := rfl
@[simp] theorem pbQpDrSingleC_blank (l : Loc) :
    (pbQpDrSingleC (GF := GF)).data.blank l = iprop(l ↦ (zero_val raxos.replica.src.DecideResponse_ClientBatch_SingleMessage)) := rfl
theorem pbQpDrSingleC_marshals (c : QpDrSingleC) :
    (pbQpDrSingleC (GF := GF)).data.marshals ((pbQpDrSingleC (GF := GF)).data.modelOf c) ↔
      models_lab.pbcodec.utf8Valid c.name = true := .rfl
theorem pbQpDrSingleC_ufValid (c : QpDrSingleC) :
    (pbQpDrSingleC (GF := GF)).data.ufValid c ↔ ufWire qpDrSingleSchema c.uf := by
  simp [PbModelC.ufValid, pbQpDrSingleC, pbQpDrSingleM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `DecideResponse_ClientBatch_SingleMessage`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem qpDrSingleOwnC_intro (l : Loc) (v : raxos.replica.src.DecideResponse_ClientBatch_SingleMessage) (du : DFrac)
    (uf : List w8) (hu : ufWire qpDrSingleSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      qpDrSingleOwnC (GF := GF) l
        ⟨v.Message', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold qpDrSingleOwnC qpDrSingleOwnAt qpDrSingleOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem qpDrSingleOwnC_any (l : Loc) (c : QpDrSingleC) : qpDrSingleOwnC (GF := GF) l c ⊢ qpDrSingleAny l := by
  unfold qpDrSingleOwnC qpDrSingleOwnAt qpDrSingleAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem qpDrSingleOwnC_uf (l : Loc) (c : QpDrSingleC) :
    qpDrSingleOwnC (GF := GF) l c ⊢ ⌜ufWire qpDrSingleSchema c.uf⌝ := by
  unfold qpDrSingleOwnC qpDrSingleOwnAt qpDrSingleOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem qpDrSingleOwnAt_ownC (l : Loc) (c : QpDrSingleC) (sc : w32) :
    qpDrSingleOwnAt (GF := GF) l c sc ⊢ qpDrSingleOwnC l c := by
  unfold qpDrSingleOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*DecideResponse_ClientBatch_SingleMessage` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def qpDrSingleDecSt (l : Loc) (c : QpDrSingleC) : IProp GF :=
  iprop(∃ v : raxos.replica.src.DecideResponse_ClientBatch_SingleMessage,
    l ↦ v ∗ ⌜v.Message' = c.name⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem qpDrSingleDecSt_own (l : Loc) (c : QpDrSingleC) (hu : ufWire qpDrSingleSchema c.uf) :
    qpDrSingleDecSt (GF := GF) l c ⊢ qpDrSingleOwnC l c := by
  unfold qpDrSingleDecSt qpDrSingleOwnC qpDrSingleOwnAt qpDrSingleOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem qpDrSingleDecSt_any (l : Loc) (c : QpDrSingleC) : qpDrSingleDecSt (GF := GF) l c ⊢ qpDrSingleAny l := by
  unfold qpDrSingleDecSt qpDrSingleAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end QpxPb
end EtcdGrove
end Perennial
