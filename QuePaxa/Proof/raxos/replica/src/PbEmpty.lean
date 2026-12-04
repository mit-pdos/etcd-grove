/-
**`raxos.replica.src.Empty` as a protobuf message type at its wire content** (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.LeaseLeasesRequest's files renamed; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without fields: `LeaseKeepAliveRequest`'s files
without its `ID`, the visible fields `True`): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbQpEmptyC`, and its owned predicates `pbQpEmptyO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbQpEmptyC` and `PbOwnedOk pbQpEmptyC pbQpEmptyO` are proved (`PbEmptyCodecOk.lean`).

- **Frozen** (`qpEmptyRoC l c`): the visible fields `↦□` (`qpEmptyCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `qpEmptySchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`qpEmptyOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`qpEmptyOwnC_intro`).
- **Decoded** (`qpEmptyDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `qpEmptyDecSt_own` makes it the owned object.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbEmptyWire
public import Proof.go_etcd_io.raft.v3.InvPbCore
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import QuePaxa.GeneratedProof.raxos.replica.src

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

instance [GooseExts] [GoGlobalContext] : PbGoType raxos.replica.src.Empty :=
  ⟨raxos.replica.src.Empty.ty⟩

namespace QpxPb
open EtcdPb QpxPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*Empty`'s visible fields at `dq`**: none. -/
def qpEmptyFields (_l : Loc) (_dq : DFrac) (_c : QpEmptyC) : IProp GF :=
  iprop(True)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def qpEmptyCells (l : Loc) (c : QpEmptyC) : IProp GF :=
  qpEmptyFields l DFrac.discard c

instance qpEmptyFields_persistent (l : Loc) (c : QpEmptyC) :
    Persistent (qpEmptyFields (GF := GF) l DFrac.discard  c) := by
  unfold qpEmptyFields; infer_instance

instance qpEmptyCells_persistent (l : Loc) (c : QpEmptyC) : Persistent (qpEmptyCells (GF := GF) l c) := by
  unfold qpEmptyCells; infer_instance

instance qpEmptyCells_timeless (l : Loc) (c : QpEmptyC) : Timeless (qpEmptyCells (GF := GF) l c) := by
  unfold qpEmptyCells qpEmptyFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem qpEmptyCells_agree (l : Loc) (c1 c2 : QpEmptyC) :
    qpEmptyCells (GF := GF) l c1 ⊢ qpEmptyCells l c2 -∗ ⌜True⌝ := by
  iintro _ _
  ipureintro; trivial

theorem qpEmptySize_congr (c1 c2 : QpEmptyC) (_h : True) (hu : c1.uf = c2.uf) :
    qpEmptySize c1 = qpEmptySize c2 := by
  unfold qpEmptySize
  rw [hu]

end defs

open Iris.ProofMode in
/-- **`Empty`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_qpEmpty [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF raxos.replica.src.Empty where
  cells l uf n := iprop(∃ c : QpEmptyC, qpEmptyCells l c ∗ ⌜c.uf = uf ∧ qpEmptySize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := qpEmptyCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact qpEmptySize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_qpEmpty [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raxos.replica.src.Empty l uf n =
      iprop(∃ c : QpEmptyC, qpEmptyCells l c ∗ ⌜c.uf = uf ∧ qpEmptySize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*Empty` holding exactly `c`** (see the file header). -/
def qpEmptyRoC (l : Loc) (c : QpEmptyC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ qpEmptyCells l c ∗ pbMsg raxos.replica.src.Empty l c.uf ∗ ⌜ufWire qpEmptySchema c.uf⌝)

instance qpEmptyRoC_persistent (l : Loc) (c : QpEmptyC) : Persistent (qpEmptyRoC (GF := GF) l c) := by
  unfold qpEmptyRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbQpEmptyC`'s `PbCodecOk` witness). -/
def qpEmptyFresh (l : Loc) (c : QpEmptyC) : IProp GF :=
  pbFresh raxos.replica.src.Empty l c.uf (qpEmptySize c)

instance qpEmptyFresh_persistent (l : Loc) (c : QpEmptyC) : Persistent (qpEmptyFresh (GF := GF) l c) := by
  unfold qpEmptyFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `Empty`'s visible fields are its carrier at its size. -/
theorem qpEmptyRoC_cells (l : Loc) (c : QpEmptyC) :
    qpEmptyRoC (GF := GF) l c ⊢ pbCells raxos.replica.src.Empty l c.uf (qpEmptySize c) := by
  rw [pbCells_qpEmpty]
  unfold qpEmptyRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def qpEmptyOwnV (v : raxos.replica.src.Empty) (c : QpEmptyC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜ufWire qpEmptySchema c.uf⌝)

/-- **An owned `*Empty` holding `c`, its size cache `sc`.** -/
def qpEmptyOwnAt (l : Loc) (c : QpEmptyC) (sc : w32) : IProp GF :=
  iprop(∃ v : raxos.replica.src.Empty, l ↦ v ∗ qpEmptyOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*Empty` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def qpEmptyOwnC (l : Loc) (c : QpEmptyC) : IProp GF := iprop(∃ sc, qpEmptyOwnAt l c sc)

/-- Any owned `*Empty` (`PbOwned`'s `anyC`). -/
def qpEmptyAny (l : Loc) : IProp GF := iprop(∃ v : raxos.replica.src.Empty, l ↦ v)

/-- **The store of a `Empty`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def qpEmptyTree (m : QpEmptyC) : VTree :=
  .strct raxos.replica.src.Empty.ty
    []
    []

open Iris.ProofMode in
/-- **`Empty` at its wire content: the data** (no axiom). Its model is its content. -/
def pbQpEmptyM : PbModelC GF where
  ty := raxos.replica.src.Empty.ty
  M := QpEmptyC
  ro l m := iprop(∃ c, qpEmptyRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := qpEmptyDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val raxos.replica.src.Empty))
  dec l m := iprop(∃ c, qpEmptyOwnC l c ∗ ⌜id c = m⌝)
  C := QpEmptyC
  roC := qpEmptyRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(qpEmptySchema, c.uf)]
  size := qpEmptySize
  tree := qpEmptyTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold qpEmptyRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := qpEmptyOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`Empty`'s encoder**: `qpEmptyEnc`, whose `enc_ok` is the round trip with `qpEmptyEnc_length` (a
theorem: no axiom). -/
def pbQpEmptyC : PbTypeC GF where
  data := pbQpEmptyM
  encd := { enc := qpEmptyEnc
            enc_ok := fun c _ hu hs => by
              have hl := qpEmptyEnc_length c
              have hs' : qpEmptySize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show qpEmptyDecodeC (qpEmptyEnc c) = some c
              exact qpEmptyDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`Empty`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbQpEmptyO : PbOwned (pbQpEmptyC (GF := GF)) where
  ownC := qpEmptyOwnC
  ownCFresh l c := qpEmptyOwnAt l c (cacheStore (qpEmptySize c))
  anyC := qpEmptyAny

@[simp] theorem pbEncC_pbQpEmptyC (c : QpEmptyC) : pbEncC (pbQpEmptyC (GF := GF)) c = qpEmptyEnc c := rfl
@[simp] theorem pbQpEmptyC_ty : (pbQpEmptyC (GF := GF)).data.ty = raxos.replica.src.Empty.ty := rfl
@[simp] theorem pbQpEmptyC_roC : (pbQpEmptyC (GF := GF)).data.roC = qpEmptyRoC := rfl
@[simp] theorem pbQpEmptyC_size : (pbQpEmptyC (GF := GF)).data.size = qpEmptySize := rfl
@[simp] theorem pbQpEmptyC_decC (l : Loc) (c : QpEmptyC) :
    (pbQpEmptyC (GF := GF)).data.decC l c = qpEmptyOwnC l c := rfl
@[simp] theorem pbQpEmptyC_blank (l : Loc) :
    (pbQpEmptyC (GF := GF)).data.blank l = iprop(l ↦ (zero_val raxos.replica.src.Empty)) := rfl
theorem pbQpEmptyC_ufValid (c : QpEmptyC) :
    (pbQpEmptyC (GF := GF)).data.ufValid c ↔ ufWire qpEmptySchema c.uf := by
  simp [PbModelC.ufValid, pbQpEmptyC, pbQpEmptyM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `Empty`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem qpEmptyOwnC_intro (l : Loc) (v : raxos.replica.src.Empty) (du : DFrac)
    (uf : List w8) (hu : ufWire qpEmptySchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      qpEmptyOwnC (GF := GF) l
        ⟨uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold qpEmptyOwnC qpEmptyOwnAt qpEmptyOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem qpEmptyOwnC_any (l : Loc) (c : QpEmptyC) : qpEmptyOwnC (GF := GF) l c ⊢ qpEmptyAny l := by
  unfold qpEmptyOwnC qpEmptyOwnAt qpEmptyAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem qpEmptyOwnC_uf (l : Loc) (c : QpEmptyC) :
    qpEmptyOwnC (GF := GF) l c ⊢ ⌜ufWire qpEmptySchema c.uf⌝ := by
  unfold qpEmptyOwnC qpEmptyOwnAt qpEmptyOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H

open Iris.ProofMode in
theorem qpEmptyOwnAt_ownC (l : Loc) (c : QpEmptyC) (sc : w32) :
    qpEmptyOwnAt (GF := GF) l c sc ⊢ qpEmptyOwnC l c := by
  unfold qpEmptyOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*Empty` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def qpEmptyDecSt (l : Loc) (c : QpEmptyC) : IProp GF :=
  iprop(∃ v : raxos.replica.src.Empty,
    l ↦ v ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem qpEmptyDecSt_own (l : Loc) (c : QpEmptyC) (hu : ufWire qpEmptySchema c.uf) :
    qpEmptyDecSt (GF := GF) l c ⊢ qpEmptyOwnC l c := by
  unfold qpEmptyDecSt qpEmptyOwnC qpEmptyOwnAt qpEmptyOwnV
  iintro ⟨%v, Hl, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem qpEmptyDecSt_any (l : Loc) (c : QpEmptyC) : qpEmptyDecSt (GF := GF) l c ⊢ qpEmptyAny l := by
  unfold qpEmptyDecSt qpEmptyAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end QpxPb
end EtcdGrove
end Perennial
