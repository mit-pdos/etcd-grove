-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/PbLevelCells.lean` (etc/copy-part.py; rerun it, do not edit).
/-
**The frozen visible fields of a raftpb message level, per type: the carrier of `pbMsg`'s size-cache
flag** (#37 S5, 2026-12-03; `notes/decisions.md`, "raft's `pbMsg` with a size-cache flag").

`pbMsg T l uf` (`InvPbCore.lean`) holds the level's `sizeCache` in an invariant with a monotone flag:
unset until any recomputing `PbModelSize` of the frozen level (uncached, or cached reading 0) sets it to
the size `n` it stored, from then on the cache holds `cacheStore n`. Every later store must keep that claim, so the storer must know that
the size it computed is `n`; what fixes the size is the level's frozen visible fields. The flag
therefore carries them: `PbLevelCells.cells T l uf n`, the visible fields of the level at `l` frozen
(`↦□`) at a content of size `n` with unknown fields `uf`, persistent and timeless, two of which agree
on `n` (`cells_agree`). `pbMsg` is generic over the Go type `T` and defined before the content forms
(`entRoC`, `ccsPtsC`, ...), which contain it, so the cells are a class, one instance per raftpb type,
over the pure contents moved here from `PbContentCore.lean` (`EntryC`, `entrySize`, `optCell`,
`bytesC`).

- **Real carriers**: `Entry` (`entCells`, at `EntryC`), `ConfChangeSingle` (`ccsCells`, its two
  optional scalars), `HardState` (`hsFieldCells`, its three optional scalars, at size `hsSizeR`, since
  2026-12-03) and `ConfState` (`csFieldCells`, its four lists, `AutoLeave` and its unknown fields, at
  `csSize`, since 2026-12-03; `CSC`, `csSize` moved here from `PbContent.lean`). A frozen level of these
  types can be made fresh (`pbFresh`, `InvPbCore.lean`) by its uncached `PbModelSize`; `PbCodecOk` is proved
  at the registered `Entry` and `HardState` (`pbEntryC_codecOk`, `pbHsC_codecOk`). Outside raft, walpb's
  `Snapshot` has one too (`pbLevelCells_walSnapshot`, `walpb/PbSnapshot.lean`): the first type with a
  message field, whose carrier holds its conf state's (`csFieldCells`) structurally.
- **`False` carriers** (the flag is never set; every store keeps the invariant): the other raftpb types,
  `ConfChange`, `ConfChangeV2`, `SnapshotMetadata`, `Snapshot`, `Message`. Of these only
  `Message` is a registered type, whose `PbCodecOk` is claimed by `pbRegistryOk` and not proved (until
  2026-12-03 `HardState` was the other); the rest are not registered and have no `PbCodecOk` at all. A
  real carrier for a type with message fields must also hold its nested levels' cells (a recursive cells
  form for `Message`), and its cached `PbModelSize` without the witness would then have to be excluded (a
  cached recompute reads the children's caches: see the decisions section; walpb's `Snapshot` does both).
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.PbModel
public import KvRaft.Proof.go_etcd_io.raft.v3.PbWireRaft
public import KvRaft.GeneratedProof.go_etcd_io.raft.v3.raftpb

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

/-! ## `Entry`'s content (moved from `PbContentCore.lean`) -/

/-- **An `Entry`'s wire content** (see `PbContentCore.lean`'s header). -/
structure EntryC [GooseExts] where
  term : Option w64
  index : Option w64
  type : Option raftpb.EntryType
  data : Option (List w8)
  uf : List w8

/-- What the getters read of a wire content. -/
def EntryC.model [GooseExts] (c : EntryC) : EntryM :=
  ⟨c.term.getD (zero_val w64), c.index.getD (zero_val w64), c.type.getD (zero_val raftpb.EntryType),
    c.data.getD []⟩

/-- An optional varint field's size: its tag and its value. -/
def optVarintSize (o : Option Nat) : Nat := match o with | none => 0 | some n => 1 + varintSize n

/-- **protobuf's size of an `Entry`** (an enum is an `int32`, sign-extended to 64 bits). -/
def entrySize [GooseExts] (c : EntryC) : Nat :=
  optVarintSize (c.type.map fun t => (uint.Z (W64 (sint.Z t))).toNat) +
  optVarintSize (c.term.map fun v => (uint.Z v).toNat) +
  optVarintSize (c.index.map fun v => (uint.Z v).toNat) +
  (match c.data with | none => 0 | some bs => 1 + varintSize bs.length + bs.length) +
  c.uf.length

/-- **`ConfChangeSingle.PbModelSize`'s value** over the two fields' presence and the unknown fields
(`ccsSize c` is `ccsSizeR c.type c.nodeId c.uf`, by definition). -/
def ccsSizeR [GooseExts] (t : Option w32) (nd : Option w64) (uf : List w8) : Nat :=
  optVarintSize (t.map enumVarint) + optVarintSize (nd.map fun v => (uint.Z v).toNat) + uf.length

/-- **`HardState.PbModelSize`'s value** over the three fields' presence and the unknown fields (the
WAL's `hsSize c`, the length of `hsEnc c`, is `hsSizeR c.term c.vote c.commit c.uf`: `hsSize_eq_R`). -/
def hsSizeR (t v c : Option w64) (uf : List w8) : Nat :=
  optVarintSize (t.map fun x => uint.nat x) + optVarintSize (v.map fun x => uint.nat x) +
    optVarintSize (c.map fun x => uint.nat x) + uf.length

/-! ## `ConfState`'s content (moved from `PbContent.lean`) -/

/-- **A `ConfState`'s wire content.** The repeated fields need no presence: an empty list encodes
to nothing, `nil` or not. -/
structure CSC where
  voters : List w64
  learners : List w64
  votersOutgoing : List w64
  learnersNext : List w64
  autoLeave : Option Bool
  uf : List w8

def optBoolSize : Option Bool → Nat
  | none => 0
  | some _ => 2

/-- An unpacked repeated `uint64`: a tag and a varint per element. -/
def repW64Size (xs : List w64) : Nat := (xs.map fun v => 1 + varintSize (uint.Z v).toNat).sum

/-- **protobuf's size of a `ConfState`** (each list element a tag and a varint, `AutoLeave` a tag and a
varint, the unknown fields). -/
def csSize (c : CSC) : Nat :=
  repW64Size c.voters + repW64Size c.learners + repW64Size c.votersOutgoing +
  repW64Size c.learnersNext + optBoolSize c.autoLeave + c.uf.length

/-- **A level's frozen visible fields, at a content of size `n`** (see the file header): the carrier of
`pbMsg`'s size-cache flag at the Go type `T`. -/
class PbLevelCells (GF : BundledGFunctors) (T : Type) where
  cells : Loc → List w8 → Nat → IProp GF
  cells_persistent : ∀ l uf n, Persistent (cells l uf n)
  cells_timeless : ∀ l uf n, Timeless (cells l uf n)
  cells_agree : ∀ l uf n m, cells l uf n ⊢ cells l uf m -∗ ⌜n = m⌝

section cells
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ## Frozen cells -/

/-- A proto2 optional scalar's cell, frozen: `nil`, or set (possibly to zero). -/
def optCell {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (p : Loc) : Option V → IProp GF
  | none => iprop(⌜p = null⌝)
  | some v => iprop(p ↦□ v)

/-- A `bytes` field, frozen: `nil`, or a non-nil slice holding the bytes. -/
def bytesC (ds : GoSlice) : Option (List w8) → IProp GF
  | none => iprop(⌜ds = slice.nil⌝)
  | some bs => iprop(⌜ds ≠ slice.nil⌝ ∗ ds ↦*□ bs)

instance optCell_persistent {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (p : Loc)
    (o : Option V) : Persistent (optCell (GF := GF) p o) := by
  cases o <;> unfold optCell <;> infer_instance

instance bytesC_persistent (ds : GoSlice) (o : Option (List w8)) :
    Persistent (bytesC (GF := GF) ds o) := by
  cases o <;> unfold bytesC <;> infer_instance

instance optCell_timeless {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (p : Loc)
    (o : Option V) : Timeless (optCell (GF := GF) p o) := by
  cases o <;> unfold optCell <;> infer_instance

instance bytesC_timeless (ds : GoSlice) (o : Option (List w8)) :
    Timeless (bytesC (GF := GF) ds o) := by
  cases o <;> unfold bytesC <;> infer_instance

open Iris.ProofMode in
theorem optCell_agree {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (p : Loc)
    (o1 o2 : Option V) : optCell (GF := GF) p o1 ⊢ optCell p o2 -∗ ⌜o1 = o2⌝ := by
  cases o1 <;> cases o2 <;> unfold optCell
  · iintro _ _; ipureintro; rfl
  · iintro %h H
    ihave %hn := typedPointsto_not_null _ _ _ $$ H
    exact absurd h hn
  · iintro H %h
    ihave %hn := typedPointsto_not_null _ _ _ $$ H
    exact absurd h hn
  · iintro H1 H2
    ihave %h := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H2
    ipureintro; rw [h]

open Iris.ProofMode in
theorem bytesC_agree (ds : GoSlice) (o1 o2 : Option (List w8)) :
    bytesC (GF := GF) ds o1 ⊢ bytesC ds o2 -∗ ⌜o1 = o2⌝ := by
  cases o1 <;> cases o2 <;> unfold bytesC
  · iintro _ _; ipureintro; rfl
  · iintro %h ⟨%h', -⟩
    exact absurd h h'
  · iintro ⟨%h', -⟩ %h
    exact absurd h h'
  · iintro ⟨-, H1⟩ ⟨-, H2⟩
    ihave %h := ownSlice_agree _ _ _ _ _ $$ H1 H2
    ipureintro; rw [h]

/-! ## The class -/

/-- The cells of `T`'s level at `l` (`PbLevelCells.cells`). -/
abbrev pbCells (T : Type) [PbLevelCells GF T] (l : Loc) (uf : List w8) (n : Nat) : IProp GF :=
  PbLevelCells.cells (GF := GF) (T := T) l uf n

instance pbCells_persistent (T : Type) [PbLevelCells GF T] (l : Loc) (uf : List w8) (n : Nat) :
    Persistent (pbCells (GF := GF) T l uf n) := PbLevelCells.cells_persistent l uf n

instance pbCells_timeless (T : Type) [PbLevelCells GF T] (l : Loc) (uf : List w8) (n : Nat) :
    Timeless (pbCells (GF := GF) T l uf n) := PbLevelCells.cells_timeless l uf n

/-- **A carrier that is never there**: the flag is never set (the types whose carrier is not defined
yet; see the file header). -/
@[instance_reducible] def pbLevelCellsFalse (T : Type) : PbLevelCells GF T where
  cells _ _ _ := iprop(False)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree _ _ _ _ := by
    open Iris.ProofMode in
    iintro %h; exact h.elim

/-! ## `Entry` -/

/-- **An `*Entry`'s visible fields frozen at `c`'s** (`entRoC` without the hidden fields). -/
def entCells (l : Loc) (c : EntryC) : IProp GF :=
  iprop(∃ (pt pi pty : Loc) (ds : GoSlice),
    l.[raftpb.Entry, go!"Term"] ↦□ pt ∗ optCell pt c.term ∗
    l.[raftpb.Entry, go!"Index"] ↦□ pi ∗ optCell pi c.index ∗
    l.[raftpb.Entry, go!"Type"] ↦□ pty ∗ optCell pty c.type ∗
    l.[raftpb.Entry, go!"Data"] ↦□ ds ∗ bytesC ds c.data)

instance entCells_persistent (l : Loc) (c : EntryC) : Persistent (entCells (GF := GF) l c) := by
  unfold entCells; infer_instance

instance entCells_timeless (l : Loc) (c : EntryC) : Timeless (entCells (GF := GF) l c) := by
  unfold entCells; infer_instance

open Iris.ProofMode in
/-- Two frozen views of an entry's visible fields agree. -/
theorem entCells_agree (l : Loc) (c1 c2 : EntryC) :
    entCells (GF := GF) l c1 ⊢ entCells l c2 -∗
      ⌜c1.term = c2.term ∧ c1.index = c2.index ∧ c1.type = c2.type ∧ c1.data = c2.data⌝ := by
  unfold entCells
  iintro ⟨%pt, %pi, %pty, %ds, HT, HTc, HI, HIc, HY, HYc, HD, HDc⟩
    ⟨%pt', %pi', %pty', %ds', HT', HTc', HI', HIc', HY', HYc', HD', HDc'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HT HT'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HI HI'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HY HY'
  ihave %h4 := typedPointsto_agree_wand _ _ _ _ _ $$ HD HD'
  subst h1 h2 h3 h4
  ihave %e1 := optCell_agree _ _ _ $$ HTc HTc'
  ihave %e2 := optCell_agree _ _ _ $$ HIc HIc'
  ihave %e3 := optCell_agree _ _ _ $$ HYc HYc'
  ihave %e4 := bytesC_agree _ _ _ $$ HDc HDc'
  ipureintro; exact ⟨e1, e2, e3, e4⟩

theorem entrySize_congr (c1 c2 : EntryC)
    (h : c1.term = c2.term ∧ c1.index = c2.index ∧ c1.type = c2.type ∧ c1.data = c2.data)
    (hu : c1.uf = c2.uf) : entrySize c1 = entrySize c2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold entrySize
  rw [h1, h2, h3, h4, hu]

open Iris.ProofMode in
/-- **`Entry`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_entry : PbLevelCells GF raftpb.Entry where
  cells l uf n := iprop(∃ c : EntryC, entCells l c ∗ ⌜c.uf = uf ∧ entrySize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := entCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact entrySize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_entry (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raftpb.Entry l uf n =
      iprop(∃ c : EntryC, entCells l c ∗ ⌜c.uf = uf ∧ entrySize c = n⌝) := rfl

/-! ## `ConfChangeSingle` -/

/-- **A `*ConfChangeSingle`'s visible fields frozen** at `Type` `t` and `NodeId` `nd` (each's presence). -/
def ccsCells (l : Loc) (t : Option w32) (nd : Option w64) : IProp GF :=
  iprop(∃ (pt pn : Loc),
    l.[raftpb.ConfChangeSingle, go!"Type"] ↦□ pt ∗ optCell pt t ∗
    l.[raftpb.ConfChangeSingle, go!"NodeId"] ↦□ pn ∗ optCell pn nd)

instance ccsCells_persistent (l : Loc) (t : Option w32) (nd : Option w64) :
    Persistent (ccsCells (GF := GF) l t nd) := by
  unfold ccsCells; infer_instance

instance ccsCells_timeless (l : Loc) (t : Option w32) (nd : Option w64) :
    Timeless (ccsCells (GF := GF) l t nd) := by
  unfold ccsCells; infer_instance

open Iris.ProofMode in
/-- Two frozen views of a change's visible fields agree (at any fraction of the second's field cells). -/
theorem ccsCells_agree_dq (l : Loc) (t1 t2 : Option w32) (nd1 nd2 : Option w64) (dq : DFrac)
    (pt pn : Loc) :
    ccsCells (GF := GF) l t1 nd1 ⊢
      (l.[raftpb.ConfChangeSingle, go!"Type"] ↦{dq} pt -∗ optCell pt t2 -∗
       l.[raftpb.ConfChangeSingle, go!"NodeId"] ↦{dq} pn -∗ optCell pn nd2 -∗
       l.[raftpb.ConfChangeSingle, go!"Type"] ↦{dq} pt ∗ l.[raftpb.ConfChangeSingle, go!"NodeId"] ↦{dq} pn ∗
         ⌜t1 = t2 ∧ nd1 = nd2⌝) := by
  unfold ccsCells
  iintro ⟨%pt', %pn', #HT', #HTc', #HN', #HNc'⟩ HT #HTc HN #HNc
  icombine HT' HT gives %h1
  icombine HN' HN gives %h2
  subst h1 h2
  ihave %e1 := optCell_agree _ _ _ $$ HTc' HTc
  ihave %e2 := optCell_agree _ _ _ $$ HNc' HNc
  iframe HT HN
  ipureintro; exact ⟨e1, e2⟩

open Iris.ProofMode in
/-- **`ConfChangeSingle`'s carrier.** -/
instance pbLevelCells_ccs : PbLevelCells GF raftpb.ConfChangeSingle where
  cells l uf n := iprop(∃ (t : Option w32) (nd : Option w64), ccsCells l t nd ∗ ⌜ccsSizeR t nd uf = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%t1, %nd1, H1, %h1⟩ ⟨%t2, %nd2, H2, %h2⟩
    iunfold ccsCells at H2
    icases H2 with ⟨%pt, %pn, HT, HTc, HN, HNc⟩
    ihave ⟨-, -, %Ha⟩ := ccsCells_agree_dq l t1 t2 nd1 nd2 DFrac.discard pt pn $$ H1 HT HTc HN HNc
    obtain ⟨e1, e2⟩ := Ha
    subst e1 e2
    ipureintro; rw [← h1, ← h2]

theorem pbCells_ccs (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raftpb.ConfChangeSingle l uf n =
      iprop(∃ (t : Option w32) (nd : Option w64), ccsCells l t nd ∗ ⌜ccsSizeR t nd uf = n⌝) := rfl

/-! ## `HardState` -/

/-- **A `*HardState`'s visible fields frozen** at `Term` `t`, `Vote` `v` and `Commit` `c` (each's
presence; the WAL's `hsCells l c` is this at `c`'s three fields, with `l ≠ null`). -/
def hsFieldCells (l : Loc) (t v c : Option w64) : IProp GF :=
  iprop(∃ (pt pv pc : Loc),
    l.[raftpb.HardState, go!"Term"] ↦□ pt ∗ optCell pt t ∗
    l.[raftpb.HardState, go!"Vote"] ↦□ pv ∗ optCell pv v ∗
    l.[raftpb.HardState, go!"Commit"] ↦□ pc ∗ optCell pc c)

instance hsFieldCells_persistent (l : Loc) (t v c : Option w64) :
    Persistent (hsFieldCells (GF := GF) l t v c) := by
  unfold hsFieldCells; infer_instance

instance hsFieldCells_timeless (l : Loc) (t v c : Option w64) :
    Timeless (hsFieldCells (GF := GF) l t v c) := by
  unfold hsFieldCells; infer_instance

open Iris.ProofMode in
/-- Two frozen views of a hard state's visible fields agree. -/
theorem hsFieldCells_agree (l : Loc) (t1 t2 v1 v2 c1 c2 : Option w64) :
    hsFieldCells (GF := GF) l t1 v1 c1 ⊢ hsFieldCells l t2 v2 c2 -∗ ⌜t1 = t2 ∧ v1 = v2 ∧ c1 = c2⌝ := by
  unfold hsFieldCells
  iintro ⟨%pt, %pv, %pc, HT, HTc, HV, HVc, HC, HCc⟩ ⟨%pt', %pv', %pc', HT', HTc', HV', HVc', HC', HCc'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HT HT'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HV HV'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HC HC'
  subst h1 h2 h3
  ihave %e1 := optCell_agree _ _ _ $$ HTc HTc'
  ihave %e2 := optCell_agree _ _ _ $$ HVc HVc'
  ihave %e3 := optCell_agree _ _ _ $$ HCc HCc'
  ipureintro; exact ⟨e1, e2, e3⟩

open Iris.ProofMode in
/-- **`HardState`'s carrier**: its three optional scalars frozen at a content of size `n` with unknown
fields `uf`. -/
instance pbLevelCells_hardState : PbLevelCells GF raftpb.HardState where
  cells l uf n := iprop(∃ (t v c : Option w64), hsFieldCells l t v c ∗ ⌜hsSizeR t v c uf = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%t1, %v1, %c1, H1, %h1⟩ ⟨%t2, %v2, %c2, H2, %h2⟩
    ihave %Ha := hsFieldCells_agree l t1 t2 v1 v2 c1 c2 $$ H1 H2
    obtain ⟨e1, e2, e3⟩ := Ha
    subst e1 e2 e3
    ipureintro; rw [← h1, ← h2]

theorem pbCells_hardState (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raftpb.HardState l uf n =
      iprop(∃ (t v c : Option w64), hsFieldCells l t v c ∗ ⌜hsSizeR t v c uf = n⌝) := rfl

/-! ## `ConfState` -/

/-- **A `*ConfState`'s fields frozen at `c`**: its four lists, `AutoLeave`'s presence and its unknown
fields (the last also frozen in `pbMsg`; here so that a parent's carrier, which holds this one, fixes the
conf state's whole size: walpb's `Snapshot`). -/
def csFieldCells (l : Loc) (c : CSC) : IProp GF :=
  iprop(∃ (sv sl so sn : GoSlice) (pa : Loc) (us : GoSlice),
    l.[raftpb.ConfState, go!"Voters"] ↦□ sv ∗ sv ↦*□ c.voters ∗
    l.[raftpb.ConfState, go!"Learners"] ↦□ sl ∗ sl ↦*□ c.learners ∗
    l.[raftpb.ConfState, go!"VotersOutgoing"] ↦□ so ∗ so ↦*□ c.votersOutgoing ∗
    l.[raftpb.ConfState, go!"LearnersNext"] ↦□ sn ∗ sn ↦*□ c.learnersNext ∗
    l.[raftpb.ConfState, go!"AutoLeave"] ↦□ pa ∗ optCell pa c.autoLeave ∗
    l.[raftpb.ConfState, go!"unknownFields"] ↦□ us ∗ us ↦*□ c.uf)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
instance csFieldCells_persistent (l : Loc) (c : CSC) : Persistent (csFieldCells (GF := GF) l c) := by
  unfold csFieldCells; infer_instance

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
instance csFieldCells_timeless (l : Loc) (c : CSC) : Timeless (csFieldCells (GF := GF) l c) := by
  unfold csFieldCells; infer_instance

open Iris.ProofMode in
/-- Two frozen views of a conf state's fields agree. -/
theorem csFieldCells_agree (l : Loc) (c1 c2 : CSC) :
    csFieldCells (GF := GF) l c1 ⊢ csFieldCells l c2 -∗ ⌜c1 = c2⌝ := by
  unfold csFieldCells
  iintro ⟨%sv, %sl, %so, %sn, %pa, %us, HV, Hv, HL, Hl, HO, Ho, HN, Hn, HA, HAc, HU, Hu⟩
    ⟨%sv', %sl', %so', %sn', %pa', %us', HV', Hv', HL', Hl', HO', Ho', HN', Hn', HA', HAc', HU', Hu'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HV HV'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HL HL'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HO HO'
  ihave %h4 := typedPointsto_agree_wand _ _ _ _ _ $$ HN HN'
  ihave %h5 := typedPointsto_agree_wand _ _ _ _ _ $$ HA HA'
  ihave %h6 := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
  subst h1 h2 h3 h4 h5 h6
  ihave %e1 := ownSlice_agree _ _ _ _ _ $$ Hv Hv'
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ Hl Hl'
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ Ho Ho'
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ Hn Hn'
  ihave %e5 := optCell_agree _ _ _ $$ HAc HAc'
  ihave %e6 := ownSlice_agree _ _ _ _ _ $$ Hu Hu'
  ipureintro
  rcases c1 with ⟨_, _, _, _, _, _⟩
  rcases c2 with ⟨_, _, _, _, _, _⟩
  simp only at e1 e2 e3 e4 e5 e6
  subst e1 e2 e3 e4 e5 e6
  rfl

open Iris.ProofMode in
/-- **`ConfState`'s carrier** (since 2026-12-03): its fields frozen at a content of size `n` with unknown
fields `uf`. -/
instance pbLevelCells_confState : PbLevelCells GF raftpb.ConfState where
  cells l uf n := iprop(∃ c : CSC, csFieldCells l c ∗ ⌜c.uf = uf ∧ csSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := csFieldCells_agree l c1 c2 $$ H1 H2
    subst Ha
    ipureintro; rw [← h1.2, ← h2.2]

theorem pbCells_confState (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raftpb.ConfState l uf n =
      iprop(∃ c : CSC, csFieldCells l c ∗ ⌜c.uf = uf ∧ csSize c = n⌝) := rfl

/-! ## The other types: no carrier yet -/

instance pbLevelCells_confChange : PbLevelCells GF raftpb.ConfChange := pbLevelCellsFalse _
instance pbLevelCells_confChangeV2 : PbLevelCells GF raftpb.ConfChangeV2 := pbLevelCellsFalse _
instance pbLevelCells_snapshotMetadata : PbLevelCells GF raftpb.SnapshotMetadata := pbLevelCellsFalse _
instance pbLevelCells_snapshot : PbLevelCells GF raftpb.Snapshot := pbLevelCellsFalse _
instance pbLevelCells_message : PbLevelCells GF raftpb.Message := pbLevelCellsFalse _

end cells

end EtcdGrove
end Perennial
