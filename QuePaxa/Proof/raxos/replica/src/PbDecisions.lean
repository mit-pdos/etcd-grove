/-
**`raxos.replica.src.Decisions` as a protobuf message type at its wire content** (#37 S4 QuePaxa, 2026-12-04,
pb37-h-qpx; `etcdserverpb.LeaseLeasesResponse`'s files without its `Header`, the elements
`Decisions_DecidedSlot`s): the elements of `DecidedSlots` are always **frozen** (`qpDecSlotRoC`), in the
frozen message and in the owned one alike; the decoder and `Clone` freeze the elements they build before
handing the message out. A content **marshals** iff every element does (its `ids` valid UTF-8).

- **The carrier**: the level's visible field `↦□` (`DecidedSlots`), the slice's element pointers `↦*□`,
  each element's frozen fields (`qpDecSlotFz`): timeless, and two carriers agree structurally
  (`qpDecSlotsFz_agree`).
- **The witness** `qpDecsFresh l c`: the level's flag and every element's (`qpDecsSubFresh`).
- **Owned** (`qpDecsOwnP l c sc ss ps`): the struct at `1`, its slice `ss` holding the element pointers `ps`
  at some fraction (frozen elements), its unknown fields at some fraction.
- **Decoded** (`qpDecsDecSt`): the struct and every element owned whole (`qpDecSlotDecSt`), the slice owned
  with its capacity (the decoder appends to it).
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecisionsWire
public import QuePaxa.Proof.raxos.replica.src.PbDecisions_DecidedSlot

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

instance [GooseExts] [GoGlobalContext] : PbGoType raxos.replica.src.Decisions :=
  ⟨raxos.replica.src.Decisions.ty⟩

theorem pbSchemaOf_qpDecSlot [GooseExts] [GoGlobalContext] :
    pbSchemaOf raxos.replica.src.Decisions_DecidedSlot.ty = [] := by
  unfold pbSchemaOf raxos.replica.src.Decisions_DecidedSlot.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

namespace QpxPb
open EtcdPb QpxPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ### A `Decisions_DecidedSlot` element (as `PbLeaseLeasesResponse.lean`'s `leaseStatusFz`) -/

/-- **A `Decisions_DecidedSlot`'s frozen fields and unknown fields** (its frozen object without the
hidden-field invariant: timeless, what the parent's carrier holds). -/
def qpDecSlotFz (p : Loc) (k : QpDecSlotC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ qpDecSlotCells p k ∗
    ∃ us : GoSlice, p.[raxos.replica.src.Decisions_DecidedSlot, go!"unknownFields"] ↦□ us ∗ us ↦*□ k.uf)

open Iris.ProofMode in
theorem qpDecSlotRoC_fz (p : Loc) (k : QpDecSlotC) : qpDecSlotRoC (GF := GF) p k ⊢ qpDecSlotFz p k := by
  unfold qpDecSlotRoC qpDecSlotFz pbMsg
  iintro ⟨%Hp, #Hc, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩
  isplitr
  · ipureintro; exact Hp
  isplitr
  · iexact Hc
  iexists us
  isplitr
  · iexact HU
  iexact HUs

open Iris.ProofMode in
/-- **A decoded `Decisions_DecidedSlot`, frozen** (its unknown fields valid). -/
theorem qpDecSlotDecSt_freeze (l : Loc) (c : QpDecSlotC) (hu : ufWire qpDecSlotSchema c.uf) (E : CoPset) :
    qpDecSlotDecSt (GF := GF) l c ⊢ |={E}=> qpDecSlotRoC l c := by
  unfold qpDecSlotDecSt qpDecSlotRoC qpDecSlotCells qpDecSlotFields
  iintro ⟨%v, Hl, %Hv, HB1, -, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, sc, us, a1, ids, a3⟩
  simp only at Hv ⊢
  obtain ⟨h1, h3⟩ := Hv
  subst h1 h3
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Index with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Ids with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Proposer with #H3
  imod ownSlice_persist _ _ _ $$ HB1 with #HB1
  imod pbMsg_alloc raxos.replica.src.Decisions_DecidedSlot l st sc us c.uf E
    (by show ufWire (pbSchemaOf raxos.replica.src.Decisions_DecidedSlot.ty) c.uf
        rw [pbSchemaOf_qpDecSlot]; exact qpUfWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists ids
    iframe H1 H2 H3 HB1
  isplitr
  · iexact Hpb
  ipureintro; exact hu

/-! ### Lists of `Decisions_DecidedSlot`s (as `LeaseLeasesResponse`'s lists of `LeaseStatus`es) -/

instance qpDecSlotFz_persistent (p : Loc) (k : QpDecSlotC) : Persistent (qpDecSlotFz (GF := GF) p k) := by
  unfold qpDecSlotFz; infer_instance

instance qpDecSlotFz_timeless (p : Loc) (k : QpDecSlotC) : Timeless (qpDecSlotFz (GF := GF) p k) := by
  unfold qpDecSlotFz qpDecSlotCells qpDecSlotFields; infer_instance

open Iris.ProofMode in
theorem qpDecSlotFz_agree (p : Loc) (k1 k2 : QpDecSlotC) : qpDecSlotFz (GF := GF) p k1 ⊢ qpDecSlotFz p k2 -∗ ⌜k1 = k2⌝ := by
  unfold qpDecSlotFz
  iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
  ihave %Ha := qpDecSlotCells_agree _ k1 k2 $$ H1 H2
  ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
  subst hu
  ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
  ipureintro
  obtain ⟨a1, a2, a3⟩ := Ha
  rcases k1 with ⟨_, _, _, _⟩
  rcases k2 with ⟨_, _, _, _⟩
  simp_all

open Iris.ProofMode in
/-- Two frozen element lists at the same pointers agree. -/
theorem qpDecSlotsFz_agree (ps : List Loc) : ∀ ks1 ks2 : List QpDecSlotC,
    ([∗list] p;k ∈ ps;ks1, qpDecSlotFz (GF := GF) p k) ⊢ ([∗list] p;k ∈ ps;ks2, qpDecSlotFz p k) -∗ ⌜ks1 = ks2⌝ := by
  induction ps with
  | nil =>
    intro ks1 ks2
    iintro H1 H2
    ihave %h1 := BigSepL2.bigSepL2_nil_inv_left $$ H1
    ihave %h2 := BigSepL2.bigSepL2_nil_inv_left $$ H2
    ipureintro; rw [h1, h2]
  | cons p ps ih =>
    intro ks1 ks2
    iintro H1 H2
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H1 with ⟨%k1, %ks1', %e1, H1, H1s⟩
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H2 with ⟨%k2, %ks2', %e2, H2, H2s⟩
    ihave %a := qpDecSlotFz_agree p k1 k2 $$ H1 H2
    ihave %b := ih ks1' ks2' $$ H1s H2s
    ipureintro; subst e1 e2 a b; rfl

open Iris.ProofMode in
/-- Frozen elements give their frozen fields. -/
theorem qpDecSlotsRoC_fz (ps : List Loc) (ks : List QpDecSlotC) :
    ([∗list] p;k ∈ ps;ks, qpDecSlotRoC (GF := GF) p k) ⊢ [∗list] p;k ∈ ps;ks, qpDecSlotFz p k := by
  apply BigSepL2.bigSepL2_mono
  intro _ p k _ _
  exact qpDecSlotRoC_fz p k

open Iris.ProofMode in
/-- Frozen elements' unknown fields are valid. -/
theorem qpDecSlotsRoC_valid (ps : List Loc) : ∀ ks : List QpDecSlotC,
    ([∗list] p;k ∈ ps;ks, qpDecSlotRoC (GF := GF) p k) ⊢ ⌜∀ k ∈ ks, ufWire qpDecSlotSchema k.uf⌝ := by
  induction ps with
  | nil =>
    intro ks
    iintro H
    ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H
    ipureintro; subst h; intro k hk; cases hk
  | cons p ps ih =>
    intro ks
    iintro H
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%k, %ks', %e, H1, Hs⟩
    ihave %a := ih ks' $$ Hs
    iunfold qpDecSlotRoC at H1
    icases H1 with ⟨-, -, -, %Hu⟩
    ipureintro; subst e
    intro k' hk'
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact Hu
    · exact a k' hk'

open Iris.ProofMode in
/-- **Decoded elements frozen** (an update, as `qpDecSlotDecSt_freeze`). -/
theorem qpDecSlotsDec_freeze (ps : List Loc) (E : CoPset) : ∀ ks : List QpDecSlotC, (∀ k ∈ ks, ufWire qpDecSlotSchema k.uf) →
    ([∗list] p;k ∈ ps;ks, qpDecSlotDecSt (GF := GF) p k) ⊢ |={E}=> [∗list] p;k ∈ ps;ks, qpDecSlotRoC p k := by
  induction ps with
  | nil =>
    intro ks _
    iintro H
    ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H
    subst h
    imodintro
    iapply BigSepL2.bigSepL2_nil.2; itrivial
  | cons p ps ih =>
    intro ks hu
    iintro H
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%k, %ks', %e, H1, Hs⟩
    subst e
    imod (qpDecSlotDecSt_freeze p k (hu k (List.mem_cons_self ..)) E) $$ H1 with H1
    imod (ih ks' (fun k' hk' => hu k' (List.mem_cons_of_mem _ hk'))) $$ Hs with Hs
    imodintro
    iapply BigSepL2.bigSepL2_cons.2
    iframe

/-! ### The carrier -/

/-- **The level's visible field frozen, with its elements' frozen fields** (the carrier). -/
def qpDecsCells (l : Loc) (c : QpDecsC) : IProp GF :=
  iprop(∃ (ss : GoSlice) (ps : List Loc),
    l.[raxos.replica.src.Decisions, go!"DecidedSlots"] ↦□ ss ∗ ss ↦*□ ps ∗
    [∗list] p;k ∈ ps;c.slots, qpDecSlotFz p k)

/-- **The level's visible field frozen, with its frozen elements.** -/
def qpDecsSubs (l : Loc) (c : QpDecsC) : IProp GF :=
  iprop(∃ (ss : GoSlice) (ps : List Loc),
    l.[raxos.replica.src.Decisions, go!"DecidedSlots"] ↦□ ss ∗ ss ↦*□ ps ∗
    [∗list] p;k ∈ ps;c.slots, qpDecSlotRoC p k)

instance qpDecsCells_persistent (l : Loc) (c : QpDecsC) :
    Persistent (qpDecsCells (GF := GF) l c) := by
  unfold qpDecsCells; infer_instance

instance qpDecsSubs_persistent (l : Loc) (c : QpDecsC) :
    Persistent (qpDecsSubs (GF := GF) l c) := by
  unfold qpDecsSubs; infer_instance

instance qpDecsCells_timeless (l : Loc) (c : QpDecsC) :
    Timeless (qpDecsCells (GF := GF) l c) := by
  unfold qpDecsCells; infer_instance

open Iris.ProofMode in
theorem qpDecsCells_agree (l : Loc) (c1 c2 : QpDecsC) :
    qpDecsCells (GF := GF) l c1 ⊢ qpDecsCells l c2 -∗ ⌜c1.slots = c2.slots⌝ := by
  unfold qpDecsCells
  iintro ⟨%ss, %ps, H3, H4, Hk⟩ ⟨%ss', %ps', H3', H4', Hk'⟩
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  subst e3
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ H4 H4'
  subst e4
  ihave %a2 := qpDecSlotsFz_agree _ _ _ $$ Hk Hk'
  ipureintro; exact a2

end defs

open Iris.ProofMode in
instance pbLevelCells_qpDecs [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF raxos.replica.src.Decisions where
  cells l uf n := iprop(∃ c : QpDecsC, qpDecsCells l c ∗ ⌜c.uf = uf ∧ qpDecsSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := qpDecsCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold qpDecsSize
    rw [Ha, h1.1, h2.1]

theorem pbCells_qpDecs [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raxos.replica.src.Decisions l uf n =
      iprop(∃ c : QpDecsC, qpDecsCells l c ∗ ⌜c.uf = uf ∧ qpDecsSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*Decisions` holding exactly `c`.** -/
def qpDecsRoC (l : Loc) (c : QpDecsC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ qpDecsSubs l c ∗ pbMsg raxos.replica.src.Decisions l c.uf ∗
    ⌜ufWire qpDecsSchema c.uf⌝)

instance qpDecsRoC_persistent (l : Loc) (c : QpDecsC) :
    Persistent (qpDecsRoC (GF := GF) l c) := by
  unfold qpDecsRoC; infer_instance

/-- The elements' size caches fresh, for good. -/
def qpDecsSubFresh (ps : List Loc) (c : QpDecsC) : IProp GF :=
  iprop([∗list] p;k ∈ ps;c.slots, qpDecSlotFresh p k)

instance qpDecsSubFresh_persistent (ps : List Loc) (c : QpDecsC) :
    Persistent (qpDecsSubFresh (GF := GF) ps c) := by
  unfold qpDecsSubFresh; infer_instance

/-- **The size caches of the frozen message and its elements fresh, for good** (`pbQpDecsC`'s `PbCodecOk`
witness). -/
def qpDecsFresh (l : Loc) (c : QpDecsC) : IProp GF :=
  iprop(pbFresh raxos.replica.src.Decisions l c.uf (qpDecsSize c) ∗
    ∃ (ss : GoSlice) (ps : List Loc), l.[raxos.replica.src.Decisions, go!"DecidedSlots"] ↦□ ss ∗
      ss ↦*□ ps ∗ qpDecsSubFresh ps c)

instance qpDecsFresh_persistent (l : Loc) (c : QpDecsC) :
    Persistent (qpDecsFresh (GF := GF) l c) := by
  unfold qpDecsFresh; infer_instance

open Iris.ProofMode in
theorem qpDecsRoC_cells (l : Loc) (c : QpDecsC) :
    qpDecsRoC (GF := GF) l c ⊢
      pbCells raxos.replica.src.Decisions l c.uf (qpDecsSize c) := by
  rw [pbCells_qpDecs]
  unfold qpDecsRoC qpDecsSubs
  iintro ⟨-, ⟨%ss, %ps, #H3, #H4, #Hk⟩, -, -⟩
  iexists c
  isplitl
  · unfold qpDecsCells
    iexists ss, ps
    iframe H3 H4
    iapply qpDecSlotsRoC_fz; iexact Hk
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*Decisions` holding `c`**, its cache `sc`, its slice `ss` of frozen elements `ps`. -/
def qpDecsOwnP (l : Loc) (c : QpDecsC) (sc : w32) (ss : GoSlice) (ps : List Loc) : IProp GF :=
  iprop(∃ v : raxos.replica.src.Decisions, l ↦ v ∗
    ⌜v.DecidedSlots' = ss ∧ v.sizeCache' = sc ∧ ufWire qpDecsSchema c.uf⌝ ∗
    (∃ ds, ss ↦*{ds} ps) ∗ ([∗list] p;k ∈ ps;c.slots, qpDecSlotRoC p k) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*Decisions` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def qpDecsOwnC (l : Loc) (c : QpDecsC) : IProp GF :=
  iprop(∃ (sc : w32) (ss : GoSlice) (ps : List Loc), qpDecsOwnP l c sc ss ps)

/-- An owned `*Decisions` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def qpDecsOwnFresh (l : Loc) (c : QpDecsC) : IProp GF :=
  iprop(∃ (ss : GoSlice) (ps : List Loc),
      qpDecsOwnP l c (cacheStore (qpDecsSize c)) ss ps ∗ qpDecsSubFresh ps c)

/-- Any owned `*Decisions`. -/
def qpDecsAny (l : Loc) : IProp GF := iprop(∃ v : raxos.replica.src.Decisions, l ↦ v)

/-- **A `*Decisions` at `l` holding `c` while it is decoded or merged into**, its elements and its slice
owned. -/
def qpDecsDecSt (l : Loc) (c : QpDecsC) : IProp GF :=
  iprop(∃ v : raxos.replica.src.Decisions,
    l ↦ v ∗
    (∃ ps : List Loc, v.DecidedSlots' ↦* ps ∗ ownSliceCap Loc v.DecidedSlots' (DFrac.own 1) ∗
      [∗list] p;k ∈ ps;c.slots, qpDecSlotDecSt p k) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its elements frozen**: the owned object. -/
theorem qpDecsDecSt_freeze (l : Loc) (c : QpDecsC) (hu : qpDecsUfValid c) (E : CoPset) :
    qpDecsDecSt (GF := GF) l c ⊢ |={E}=> qpDecsOwnC l c := by
  obtain ⟨hu0, hu2⟩ := hu
  unfold qpDecsDecSt qpDecsOwnC qpDecsOwnP
  iintro ⟨%v, Hl, ⟨%ps, Hps, -, Hks⟩, HUs, -⟩
  imod (qpDecSlotsDec_freeze ps E c.slots hu2) $$ Hks with Hks
  imodintro
  iexists v.sizeCache', v.DecidedSlots', ps, v
  iframe Hl Hks
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu0⟩
  isplitl [Hps]
  · iexists (DFrac.own 1); iexact Hps
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem qpDecsDecSt_any (l : Loc) (c : QpDecsC) :
    qpDecsDecSt (GF := GF) l c ⊢ qpDecsAny l := by
  unfold qpDecsDecSt qpDecsAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): each element of `src`'s `DecidedSlots` cloned and
appended, `src`'s unknown fields appended. -/
def qpDecsMergeC (c src : QpDecsC) : QpDecsC :=
  ⟨c.slots ++ src.slots, c.uf ++ src.uf⟩

theorem qpDecsMergeC_empty (src : QpDecsC) : qpDecsMergeC qpDecsEmpty src = src := by
  rcases src with ⟨ks, u⟩
  simp only [qpDecsMergeC, qpDecsEmpty, List.nil_append]

/-- **The store of a `Decisions`** (`Store.lean`): each element a pointer to its store (`nil` if none). The
unknown fields are not stored. -/
def qpDecsTree (m : QpDecsC) : VTree :=
  .strct raxos.replica.src.Decisions.ty
    [(go!"DecidedSlots", go.GoType.SliceType (go.GoType.PointerType raxos.replica.src.Decisions_DecidedSlot.ty))]
    [sliceTree (go.GoType.PointerType raxos.replica.src.Decisions_DecidedSlot.ty)
      (m.slots.map fun k => .ptr raxos.replica.src.Decisions_DecidedSlot.ty (qpDecSlotTree k))]

/-- The levels of a `Decisions`: its own, each element's. -/
def qpDecsLevels (c : QpDecsC) : List (FieldSchema × List w8) :=
  (qpDecsSchema, c.uf) :: c.slots.map fun k => (qpDecSlotSchema, k.uf)

theorem qpDecsLevels_valid (c : QpDecsC) :
    (∀ p ∈ qpDecsLevels c, ufWire p.1 p.2) ↔ qpDecsUfValid c := by
  rcases c with ⟨ks, u⟩; simp [qpDecsLevels, qpDecsUfValid, qpDecSlotUfValid]

open Iris.ProofMode in
theorem qpDecsRoC_valid (l : Loc) (c : QpDecsC) :
    qpDecsRoC (GF := GF) l c ⊢ ⌜qpDecsUfValid c⌝ := by
  unfold qpDecsRoC qpDecsSubs
  iintro ⟨-, ⟨%ss, %ps, -, -, Hk⟩, -, %Hu⟩
  ihave %H2 := qpDecSlotsRoC_valid ps c.slots $$ Hk
  ipureintro; exact ⟨Hu, H2⟩

open Iris.ProofMode in
/-- **`Decisions` at its wire content: the data** (no axiom). Its model is its content. -/
def pbQpDecsM : PbModelC GF where
  ty := raxos.replica.src.Decisions.ty
  M := QpDecsC
  ro l m := iprop(∃ c, qpDecsRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := ∀ k ∈ m.slots, ∀ s ∈ k.ids, models_lab.pbcodec.utf8Valid s = true
  wire m bs := qpDecsDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val raxos.replica.src.Decisions))
  dec l m := iprop(∃ c, qpDecsOwnC l c ∗ ⌜id c = m⌝)
  C := QpDecsC
  roC := qpDecsRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := qpDecsLevels
  size := qpDecsSize
  tree := qpDecsTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := qpDecsRoC_valid l c $$ H
    ipureintro
    exact (qpDecsLevels_valid c).2 Hu
  decC := qpDecsOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`Decisions`'s encoder**: `qpDecsEnc`, its `enc_ok` the round trip (a theorem). -/
def pbQpDecsC : PbTypeC GF where
  data := pbQpDecsM
  encd := { enc := qpDecsEnc
            enc_ok := fun c hm hu hs =>
              ⟨qpDecsDecodeC_enc c ((qpDecsLevels_valid c).1 hu) hm hs, qpDecsEnc_length c⟩ }

/-- **`Decisions`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbQpDecsO : PbOwned (pbQpDecsC (GF := GF)) where
  ownC := qpDecsOwnC
  ownCFresh := qpDecsOwnFresh
  anyC := qpDecsAny

@[simp] theorem pbEncC_pbQpDecsC (c : QpDecsC) :
    pbEncC (pbQpDecsC (GF := GF)) c = qpDecsEnc c := rfl
@[simp] theorem pbQpDecsC_ty :
    (pbQpDecsC (GF := GF)).data.ty = raxos.replica.src.Decisions.ty := rfl
@[simp] theorem pbQpDecsC_roC : (pbQpDecsC (GF := GF)).data.roC = qpDecsRoC := rfl
@[simp] theorem pbQpDecsC_size : (pbQpDecsC (GF := GF)).data.size = qpDecsSize := rfl
@[simp] theorem pbQpDecsC_decC (l : Loc) (c : QpDecsC) :
    (pbQpDecsC (GF := GF)).data.decC l c = qpDecsOwnC l c := rfl
@[simp] theorem pbQpDecsC_blank (l : Loc) :
    (pbQpDecsC (GF := GF)).data.blank l = iprop(l ↦ (zero_val raxos.replica.src.Decisions)) := rfl
theorem pbQpDecsC_marshals (c : QpDecsC) :
    (pbQpDecsC (GF := GF)).data.marshals ((pbQpDecsC (GF := GF)).data.modelOf c) ↔
      ∀ k ∈ c.slots, ∀ s ∈ k.ids, models_lab.pbcodec.utf8Valid s = true := .rfl
theorem pbQpDecsC_ufValid (c : QpDecsC) :
    (pbQpDecsC (GF := GF)).data.ufValid c ↔ qpDecsUfValid c := qpDecsLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with frozen elements is an owned `Decisions`** (`ownC`'s intro law, as
`leaseLeasesRespOwnC_intro`): the elements of its `DecidedSlots` frozen first. -/
theorem qpDecsOwnC_intro (l : Loc) (v : raxos.replica.src.Decisions)
    (ps : List Loc) (ks : List QpDecSlotC) (ds du : DFrac) (uf : List w8) (hu : ufWire qpDecsSchema uf) :
    l ↦ v ∗ v.DecidedSlots' ↦*{ds} ps ∗ ([∗list] p;k ∈ ps;ks, qpDecSlotRoC p k) ∗
      v.unknownFields' ↦*{du} uf ⊢
      qpDecsOwnC (GF := GF) l ⟨ks, uf⟩ := by
  iintro ⟨Hl, Hps, Hks, Hu⟩
  unfold qpDecsOwnC qpDecsOwnP
  iexists v.sizeCache', v.DecidedSlots', ps, v
  iframe Hl Hks
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  isplitl [Hps]
  · iexists ds; iexact Hps
  iexists du; iexact Hu

end defs2

end QpxPb
end EtcdGrove
end Perennial
