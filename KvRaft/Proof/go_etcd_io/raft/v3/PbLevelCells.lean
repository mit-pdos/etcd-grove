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

- **Real carriers**: `Entry` (`entCells`, at an `EntryC`), `ConfChangeSingle` (`ccsCells`, its two
  optional scalars), `HardState` (`hsFieldCells`, its three optional scalars, at size `hsSizeR`, since
  2026-12-03) and `ConfState` (`csFieldCells`, its four lists, `AutoLeave` and its unknown fields, at
  `csSize`, since 2026-12-03; `CSC`, `csSize` moved here from `PbContent.lean`): flat types. Since 2026-12-03
  (pb37-h-msgcar) also the types with message fields, each holding its nested levels' carriers
  structurally (never their witnesses, which two of cannot be related): `SnapshotMetadata` (`metaFieldCells`,
  its conf state's `csFieldCells`, at `metaSize`), `Snapshot` (`snapCCells`, its metadata's, at `snapSize`) and
  `Message` (`msgCells`, by structural recursion on the content: its entries' `entCellsU`, its snapshot's
  `snapCCells`, each response's `msgCells`, at `msgSize`); their contents (`SnapMetaC`, `SnapC`, `MsgFC`,
  `MsgC`) and sizes moved here from `PbContent.lean`, names unchanged. A frozen level of these types can be
  made fresh (`pbFresh`, `InvPbCore.lean`) by its uncached `PbModelSize`; at a type with message fields a cached
  `PbModelSize` without the witness is excluded by its spec (a cached recompute reads the nested levels' caches:
  `notes/decisions.md`, "raft's `pbMsg` with a size-cache flag" and "real carriers at raft's nested types").
  `PbCodecOk` is proved at the registered `Entry` and `HardState` (`pbEntryC_codecOk`, `pbHsC_codecOk`) and,
  but for its decoder conjunct, at `Message` (`pbMessageC_codecOk_of`, rafthttp). Outside raft, walpb's
  `Snapshot` has one too (`pbLevelCells_walSnapshot`, `walpb/PbSnapshot.lean`).
- **`False` carriers** (the flag is never set; every store keeps the invariant): `ConfChange`, `ConfChangeV2`,
  neither registered (no `PbCodecOk`).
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

/-! ## The other contents and sizes (moved from `PbContent.lean`, 2026-12-03) -/


/-- **A `SnapshotMetadata`'s wire content.** -/
structure SnapMetaC [GooseExts] where
  confState : Option CSC
  index : Option w64
  term : Option w64
  uf : List w8

/-- **A `Snapshot`'s wire content.** -/
structure SnapC [GooseExts] where
  data : Option (List w8)
  metadata : Option SnapMetaC
  uf : List w8

/-- **A `Message`'s own fields' wire content** (all but `Responses`). -/
structure MsgFC [GooseExts] where
  type : Option raftpb.MessageType
  to : Option w64
  frm : Option w64
  term : Option w64
  logTerm : Option w64
  index : Option w64
  entries : List EntryC
  commit : Option w64
  vote : Option w64
  snapshot : Option SnapC
  reject : Option Bool
  rejectHint : Option w64
  context : Option (List w8)
  uf : List w8

/-- **A `Message`'s wire content**: its own fields and its responses (each response's pointer and
content; see the file header). -/
inductive MsgC [GooseExts] where
  | mk (f : MsgFC) (resps : List (Loc × MsgC))

/-- The message's own fields. -/
def MsgC.f [GooseExts] : MsgC → MsgFC
  | .mk f _ => f

/-- The message's responses. -/
def MsgC.resps [GooseExts] : MsgC → List (Loc × MsgC)
  | .mk _ rs => rs


section sizes
variable [GooseExts]

/-- A length-delimited field's size: its tag (one byte), its length, its bytes. -/
def lenSize (n : Nat) : Nat := 1 + varintSize n + n

def optBytesSize : Option (List w8) → Nat
  | none => 0
  | some bs => lenSize bs.length

def optW64Size (o : Option w64) : Nat := optVarintSize (o.map fun v => (uint.Z v).toNat)

def metaSize (m : SnapMetaC) : Nat :=
  (match m.confState with | none => 0 | some c => lenSize (csSize c)) +
  optW64Size m.index + optW64Size m.term + m.uf.length

def snapSize (s : SnapC) : Nat :=
  optBytesSize s.data + (match s.metadata with | none => 0 | some m => lenSize (metaSize m)) +
  s.uf.length

/-- A message's own fields' size (an enum is an `int32`, sign-extended to 64 bits). -/
def MsgFC.size (f : MsgFC) : Nat :=
  optVarintSize (f.type.map fun t => (uint.Z (W64 (sint.Z t))).toNat) +
  optW64Size f.to + optW64Size f.frm + optW64Size f.term + optW64Size f.logTerm +
  optW64Size f.index + (f.entries.map fun e => lenSize (entrySize e)).sum +
  optW64Size f.commit + optW64Size f.vote +
  (match f.snapshot with | none => 0 | some s => lenSize (snapSize s)) +
  optBoolSize f.reject + optW64Size f.rejectHint + optBytesSize f.context + f.uf.length

mutual
/-- **protobuf's size of a message**, its responses' included. -/
def msgSize : MsgC → Nat
  | .mk f rs => f.size + respsSize rs
def respsSize : List (Loc × MsgC) → Nat
  | [] => 0
  | (_, c) :: rs => lenSize (msgSize c) + respsSize rs
end


end sizes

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

/-! ## `SnapshotMetadata` (since 2026-12-03: nested, its conf state's fields held structurally) -/

/-- **A conf state pointer's fields frozen** (in a metadata's carrier): nil, or a non-nil `*ConfState`
whose fields are frozen at `c` (`csFieldCells`: the conf state's own carrier held structurally, not its
witness, so that two of them agree; as walpb's `walCsOptCells`). -/
def csOptCells (p : Loc) : Option CSC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some c => iprop(⌜p ≠ null⌝ ∗ csFieldCells p c)

instance csOptCells_persistent (p : Loc) (o : Option CSC) : Persistent (csOptCells (GF := GF) p o) := by
  cases o <;> unfold csOptCells <;> infer_instance

instance csOptCells_timeless (p : Loc) (o : Option CSC) : Timeless (csOptCells (GF := GF) p o) := by
  cases o <;> unfold csOptCells <;> infer_instance

open Iris.ProofMode in
theorem csOptCells_agree (p : Loc) : ∀ o1 o2 : Option CSC,
    csOptCells (GF := GF) p o1 ⊢ csOptCells p o2 -∗ ⌜o1 = o2⌝
  | none, none => by unfold csOptCells; iintro _ _; ipureintro; rfl
  | none, some _ => by unfold csOptCells; iintro %h ⟨%h', -⟩; exact absurd h h'
  | some _, none => by unfold csOptCells; iintro ⟨%h', -⟩ %h; exact absurd h h'
  | some a, some b => by
    unfold csOptCells
    iintro ⟨-, H1⟩ ⟨-, H2⟩
    ihave %h := csFieldCells_agree _ _ _ $$ H1 H2
    ipureintro; rw [h]

/-- **A `*SnapshotMetadata`'s fields frozen at `m`**: the conf state pointer with the conf state's fields
(`csOptCells`), `Index`, `Term`, and its unknown fields (also frozen in `pbMsg`; here so that a parent's
carrier fixes the metadata's whole size). -/
def metaFieldCells (l : Loc) (m : SnapMetaC) : IProp GF :=
  iprop(∃ (pc pi pt : Loc) (us : GoSlice),
    l.[raftpb.SnapshotMetadata, go!"ConfState"] ↦□ pc ∗ csOptCells pc m.confState ∗
    l.[raftpb.SnapshotMetadata, go!"Index"] ↦□ pi ∗ optCell pi m.index ∗
    l.[raftpb.SnapshotMetadata, go!"Term"] ↦□ pt ∗ optCell pt m.term ∗
    l.[raftpb.SnapshotMetadata, go!"unknownFields"] ↦□ us ∗ us ↦*□ m.uf)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
instance metaFieldCells_persistent (l : Loc) (m : SnapMetaC) :
    Persistent (metaFieldCells (GF := GF) l m) := by
  unfold metaFieldCells; infer_instance

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
instance metaFieldCells_timeless (l : Loc) (m : SnapMetaC) :
    Timeless (metaFieldCells (GF := GF) l m) := by
  unfold metaFieldCells; infer_instance

open Iris.ProofMode in
/-- Two frozen views of a metadata's fields agree. -/
theorem metaFieldCells_agree (l : Loc) (m1 m2 : SnapMetaC) :
    metaFieldCells (GF := GF) l m1 ⊢ metaFieldCells l m2 -∗ ⌜m1 = m2⌝ := by
  unfold metaFieldCells
  iintro ⟨%pc, %pi, %pt, %us, HC, HCc, HI, HIc, HT, HTc, HU, Hu⟩
    ⟨%pc', %pi', %pt', %us', HC', HCc', HI', HIc', HT', HTc', HU', Hu'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HC HC'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HI HI'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HT HT'
  ihave %h4 := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
  subst h1 h2 h3 h4
  ihave %e1 := csOptCells_agree _ _ _ $$ HCc HCc'
  ihave %e2 := optCell_agree _ _ _ $$ HIc HIc'
  ihave %e3 := optCell_agree _ _ _ $$ HTc HTc'
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ Hu Hu'
  ipureintro
  rcases m1 with ⟨_, _, _, _⟩
  rcases m2 with ⟨_, _, _, _⟩
  simp only at e1 e2 e3 e4
  subst e1 e2 e3 e4
  rfl

open Iris.ProofMode in
/-- **`SnapshotMetadata`'s carrier** (since 2026-12-03; until then `pbLevelCellsFalse`): its fields frozen,
its conf state's among them (`metaFieldCells`), at a content of size `n` with unknown fields `uf`. A cached
`PbModelSize` that recomputes reads the conf state's cache, so it is specified only for a caller holding the
witness (`smFresh`, `PbSnapEnc.lean`; `notes/decisions.md`, "raft's `pbMsg` with a size-cache flag"). -/
instance pbLevelCells_snapshotMetadata : PbLevelCells GF raftpb.SnapshotMetadata where
  cells l uf n := iprop(∃ m : SnapMetaC, metaFieldCells l m ∗ ⌜m.uf = uf ∧ metaSize m = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := metaFieldCells_agree l c1 c2 $$ H1 H2
    subst Ha
    ipureintro; rw [← h1.2, ← h2.2]

theorem pbCells_snapshotMetadata (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raftpb.SnapshotMetadata l uf n =
      iprop(∃ m : SnapMetaC, metaFieldCells l m ∗ ⌜m.uf = uf ∧ metaSize m = n⌝) := rfl

/-! ## `Snapshot` (since 2026-12-03: nested, its metadata's fields held structurally) -/

/-- **A metadata pointer's fields frozen** (in a snapshot's carrier). -/
def metaOptCells (p : Loc) : Option SnapMetaC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some m => iprop(⌜p ≠ null⌝ ∗ metaFieldCells p m)

instance metaOptCells_persistent (p : Loc) (o : Option SnapMetaC) :
    Persistent (metaOptCells (GF := GF) p o) := by
  cases o <;> unfold metaOptCells <;> infer_instance

instance metaOptCells_timeless (p : Loc) (o : Option SnapMetaC) :
    Timeless (metaOptCells (GF := GF) p o) := by
  cases o <;> unfold metaOptCells <;> infer_instance

open Iris.ProofMode in
theorem metaOptCells_agree (p : Loc) : ∀ o1 o2 : Option SnapMetaC,
    metaOptCells (GF := GF) p o1 ⊢ metaOptCells p o2 -∗ ⌜o1 = o2⌝
  | none, none => by unfold metaOptCells; iintro _ _; ipureintro; rfl
  | none, some _ => by unfold metaOptCells; iintro %h ⟨%h', -⟩; exact absurd h h'
  | some _, none => by unfold metaOptCells; iintro ⟨%h', -⟩ %h; exact absurd h h'
  | some a, some b => by
    unfold metaOptCells
    iintro ⟨-, H1⟩ ⟨-, H2⟩
    ihave %h := metaFieldCells_agree _ _ _ $$ H1 H2
    ipureintro; rw [h]

/-- **A raftpb `*Snapshot`'s fields frozen at `s`**: `Data`, the metadata pointer with the metadata's fields
(`metaOptCells`), and its unknown fields. -/
def snapCCells (l : Loc) (s : SnapC) : IProp GF :=
  iprop(∃ (ds : GoSlice) (pm : Loc) (us : GoSlice),
    l.[raftpb.Snapshot, go!"Data"] ↦□ ds ∗ bytesC ds s.data ∗
    l.[raftpb.Snapshot, go!"Metadata"] ↦□ pm ∗ metaOptCells pm s.metadata ∗
    l.[raftpb.Snapshot, go!"unknownFields"] ↦□ us ∗ us ↦*□ s.uf)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
instance snapCCells_persistent (l : Loc) (s : SnapC) : Persistent (snapCCells (GF := GF) l s) := by
  unfold snapCCells; infer_instance

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
instance snapCCells_timeless (l : Loc) (s : SnapC) : Timeless (snapCCells (GF := GF) l s) := by
  unfold snapCCells; infer_instance

open Iris.ProofMode in
/-- Two frozen views of a snapshot's fields agree. -/
theorem snapCCells_agree (l : Loc) (s1 s2 : SnapC) :
    snapCCells (GF := GF) l s1 ⊢ snapCCells l s2 -∗ ⌜s1 = s2⌝ := by
  unfold snapCCells
  iintro ⟨%ds, %pm, %us, HD, HDc, HM, HMc, HU, Hu⟩ ⟨%ds', %pm', %us', HD', HDc', HM', HMc', HU', Hu'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HD HD'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HM HM'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
  subst h1 h2 h3
  ihave %e1 := bytesC_agree _ _ _ $$ HDc HDc'
  ihave %e2 := metaOptCells_agree _ _ _ $$ HMc HMc'
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ Hu Hu'
  ipureintro
  rcases s1 with ⟨_, _, _⟩
  rcases s2 with ⟨_, _, _⟩
  simp only at e1 e2 e3
  subst e1 e2 e3
  rfl

open Iris.ProofMode in
/-- **`Snapshot`'s carrier** (since 2026-12-03): its fields frozen, its metadata's (and its conf state's)
among them (`snapCCells`), at a content of size `n` with unknown fields `uf`. As `SnapshotMetadata`'s, its
cached `PbModelSize` is specified only for a caller holding the witness (`rsnapFresh`). -/
instance pbLevelCells_snapshot : PbLevelCells GF raftpb.Snapshot where
  cells l uf n := iprop(∃ s : SnapC, snapCCells l s ∗ ⌜s.uf = uf ∧ snapSize s = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := snapCCells_agree l c1 c2 $$ H1 H2
    subst Ha
    ipureintro; rw [← h1.2, ← h2.2]

theorem pbCells_snapshot (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raftpb.Snapshot l uf n =
      iprop(∃ s : SnapC, snapCCells l s ∗ ⌜s.uf = uf ∧ snapSize s = n⌝) := rfl

/-! ## `Message` (since 2026-12-03: recursive, every nested level's fields held structurally) -/

/-- **A snapshot pointer's fields frozen** (in a message's carrier). -/
def snapOptCells (p : Loc) : Option SnapC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some s => iprop(⌜p ≠ null⌝ ∗ snapCCells p s)

instance snapOptCells_persistent (p : Loc) (o : Option SnapC) :
    Persistent (snapOptCells (GF := GF) p o) := by
  cases o <;> unfold snapOptCells <;> infer_instance

instance snapOptCells_timeless (p : Loc) (o : Option SnapC) :
    Timeless (snapOptCells (GF := GF) p o) := by
  cases o <;> unfold snapOptCells <;> infer_instance

open Iris.ProofMode in
theorem snapOptCells_agree (p : Loc) : ∀ o1 o2 : Option SnapC,
    snapOptCells (GF := GF) p o1 ⊢ snapOptCells p o2 -∗ ⌜o1 = o2⌝
  | none, none => by unfold snapOptCells; iintro _ _; ipureintro; rfl
  | none, some _ => by unfold snapOptCells; iintro %h ⟨%h', -⟩; exact absurd h h'
  | some _, none => by unfold snapOptCells; iintro ⟨%h', -⟩ %h; exact absurd h h'
  | some a, some b => by
    unfold snapOptCells
    iintro ⟨-, H1⟩ ⟨-, H2⟩
    ihave %h := snapCCells_agree _ _ _ $$ H1 H2
    ipureintro; rw [h]

/-- **An `*Entry`'s fields frozen at `c`, its unknown fields included** (in a message's carrier, which must
fix each entry's whole size). -/
def entCellsU (l : Loc) (c : EntryC) : IProp GF :=
  iprop(entCells l c ∗ ∃ us : GoSlice, l.[raftpb.Entry, go!"unknownFields"] ↦□ us ∗ us ↦*□ c.uf)

instance entCellsU_persistent (l : Loc) (c : EntryC) : Persistent (entCellsU (GF := GF) l c) := by
  unfold entCellsU; infer_instance

instance entCellsU_timeless (l : Loc) (c : EntryC) : Timeless (entCellsU (GF := GF) l c) := by
  unfold entCellsU; infer_instance

open Iris.ProofMode in
theorem entCellsU_agree (l : Loc) (c1 c2 : EntryC) :
    entCellsU (GF := GF) l c1 ⊢ entCellsU l c2 -∗ ⌜c1 = c2⌝ := by
  unfold entCellsU
  iintro ⟨H1, %us, HU, Hu⟩ ⟨H2, %us', HU', Hu'⟩
  ihave %Ha := entCells_agree l c1 c2 $$ H1 H2
  ihave %h := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
  subst h
  ihave %e := ownSlice_agree _ _ _ _ _ $$ Hu Hu'
  ipureintro
  obtain ⟨e1, e2, e3, e4⟩ := Ha
  rcases c1 with ⟨_, _, _, _, _⟩
  rcases c2 with ⟨_, _, _, _, _⟩
  simp only at e1 e2 e3 e4 e
  subst e1 e2 e3 e4 e
  rfl

open Iris.ProofMode in
theorem entsCellsU_agree : ∀ (els : List Loc) (es1 es2 : List EntryC),
    ([∗list] p;e ∈ els;es1, entCellsU (GF := GF) p e) ⊢
      ([∗list] p;e ∈ els;es2, entCellsU (GF := GF) p e) -∗ ⌜es1 = es2⌝
  | [], [], [] => by iintro _ _; ipureintro; rfl
  | [], _ :: _, _ => by iintro H; ihave %h := BigSepL2.bigSepL2_length $$ H; simp at h
  | [], [], _ :: _ => by iintro _ H; ihave %h := BigSepL2.bigSepL2_length $$ H; simp at h
  | _ :: _, [], _ => by iintro H; ihave %h := BigSepL2.bigSepL2_length $$ H; simp at h
  | _ :: _, _ :: _, [] => by iintro _ H; ihave %h := BigSepL2.bigSepL2_length $$ H; simp at h
  | p :: els, e1 :: es1, e2 :: es2 => by
    iintro Ha Hb
    icases (BigSepL2.bigSepL2_cons (Φ := fun _ p e => entCellsU (GF := GF) p e)).1 $$ Ha with ⟨H1, Hs1⟩
    icases (BigSepL2.bigSepL2_cons (Φ := fun _ p e => entCellsU (GF := GF) p e)).1 $$ Hb with ⟨H2, Hs2⟩
    ihave %h1 := entCellsU_agree p e1 e2 $$ H1 H2
    ihave %h2 := entsCellsU_agree els es1 es2 $$ Hs1 Hs2
    ipureintro; rw [h1, h2]

/-- **A `*Message`'s own fields frozen at `f`**, its `Responses` slice holding `rps`, its unknown fields
included (`msgFRoC` without the hidden fields' invariant, each nested object by its fields: the entries'
`entCellsU`, the snapshot's `snapOptCells`). -/
def msgFCells (l : Loc) (f : MsgFC) (rps : List Loc) : IProp GF :=
  iprop(∃ (pty pto pfr pte plt pix pco pvo prj prh : Loc) (es : GoSlice) (els : List Loc)
      (ps : Loc) (cs rs us : GoSlice),
    l.[raftpb.Message, go!"Type"] ↦□ pty ∗ optCell pty f.type ∗
    l.[raftpb.Message, go!"To"] ↦□ pto ∗ optCell pto f.to ∗
    l.[raftpb.Message, go!"From"] ↦□ pfr ∗ optCell pfr f.frm ∗
    l.[raftpb.Message, go!"Term"] ↦□ pte ∗ optCell pte f.term ∗
    l.[raftpb.Message, go!"LogTerm"] ↦□ plt ∗ optCell plt f.logTerm ∗
    l.[raftpb.Message, go!"Index"] ↦□ pix ∗ optCell pix f.index ∗
    l.[raftpb.Message, go!"Commit"] ↦□ pco ∗ optCell pco f.commit ∗
    l.[raftpb.Message, go!"Vote"] ↦□ pvo ∗ optCell pvo f.vote ∗
    l.[raftpb.Message, go!"Reject"] ↦□ prj ∗ optCell prj f.reject ∗
    l.[raftpb.Message, go!"RejectHint"] ↦□ prh ∗ optCell prh f.rejectHint ∗
    l.[raftpb.Message, go!"Entries"] ↦□ es ∗ es ↦*□ els ∗
      ([∗list] p;e ∈ els;f.entries, entCellsU p e) ∗
    l.[raftpb.Message, go!"Snapshot"] ↦□ ps ∗ snapOptCells ps f.snapshot ∗
    l.[raftpb.Message, go!"Context"] ↦□ cs ∗ bytesC cs f.context ∗
    l.[raftpb.Message, go!"Responses"] ↦□ rs ∗ rs ↦*□ rps ∗
    l.[raftpb.Message, go!"unknownFields"] ↦□ us ∗ us ↦*□ f.uf)

instance msgFCells_persistent (l : Loc) (f : MsgFC) (rps : List Loc) :
    Persistent (msgFCells (GF := GF) l f rps) := by
  unfold msgFCells
  repeat (first
    | refine @exists_persistent _ _ _ _ (fun _ => ?_)
    | refine @sep_persistent _ _ _ _ ?_ ?_
    | infer_instance)

instance msgFCells_timeless (l : Loc) (f : MsgFC) (rps : List Loc) :
    Timeless (msgFCells (GF := GF) l f rps) := by
  unfold msgFCells
  repeat (first
    | refine @exists_timeless _ _ _ _ (fun _ => ?_)
    | refine @sep_timeless _ _ _ _ ?_ ?_
    | infer_instance)

open Iris.ProofMode in
/-- Two frozen views of a message's own fields agree. -/
theorem msgFCells_agree (l : Loc) (f1 f2 : MsgFC) (r1 r2 : List Loc) :
    msgFCells (GF := GF) l f1 r1 ⊢ msgFCells l f2 r2 -∗ ⌜f1 = f2 ∧ r1 = r2⌝ := by
  unfold msgFCells
  iintro ⟨%pty, %pto, %pfr, %pte, %plt, %pix, %pco, %pvo, %prj, %prh, %es, %els, %ps, %cs, %rs, %us,
      HTy, CTy, HTo, CTo, HFr, CFr, HTe, CTe, HLt, CLt, HIx, CIx, HCo, CCo, HVo, CVo, HRj, CRj, HRh, CRh,
      HE, He, Hents, HS, Hs, HC, Cc, HR, Hr, HU, Hu⟩
    ⟨%pty', %pto', %pfr', %pte', %plt', %pix', %pco', %pvo', %prj', %prh', %es', %els', %ps', %cs', %rs',
      %us', HTy', CTy', HTo', CTo', HFr', CFr', HTe', CTe', HLt', CLt', HIx', CIx', HCo', CCo', HVo', CVo',
      HRj', CRj', HRh', CRh', HE', He', Hents', HS', Hs', HC', Cc', HR', Hr', HU', Hu'⟩
  ihave %a1 := typedPointsto_agree_wand _ _ _ _ _ $$ HTy HTy'
  ihave %a2 := typedPointsto_agree_wand _ _ _ _ _ $$ HTo HTo'
  ihave %a3 := typedPointsto_agree_wand _ _ _ _ _ $$ HFr HFr'
  ihave %a4 := typedPointsto_agree_wand _ _ _ _ _ $$ HTe HTe'
  ihave %a5 := typedPointsto_agree_wand _ _ _ _ _ $$ HLt HLt'
  ihave %a6 := typedPointsto_agree_wand _ _ _ _ _ $$ HIx HIx'
  ihave %a7 := typedPointsto_agree_wand _ _ _ _ _ $$ HCo HCo'
  ihave %a8 := typedPointsto_agree_wand _ _ _ _ _ $$ HVo HVo'
  ihave %a9 := typedPointsto_agree_wand _ _ _ _ _ $$ HRj HRj'
  ihave %a10 := typedPointsto_agree_wand _ _ _ _ _ $$ HRh HRh'
  ihave %a11 := typedPointsto_agree_wand _ _ _ _ _ $$ HE HE'
  ihave %a12 := typedPointsto_agree_wand _ _ _ _ _ $$ HS HS'
  ihave %a13 := typedPointsto_agree_wand _ _ _ _ _ $$ HC HC'
  ihave %a14 := typedPointsto_agree_wand _ _ _ _ _ $$ HR HR'
  ihave %a15 := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
  subst a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  ihave %b1 := optCell_agree _ _ _ $$ CTy CTy'
  ihave %b2 := optCell_agree _ _ _ $$ CTo CTo'
  ihave %b3 := optCell_agree _ _ _ $$ CFr CFr'
  ihave %b4 := optCell_agree _ _ _ $$ CTe CTe'
  ihave %b5 := optCell_agree _ _ _ $$ CLt CLt'
  ihave %b6 := optCell_agree _ _ _ $$ CIx CIx'
  ihave %b7 := optCell_agree _ _ _ $$ CCo CCo'
  ihave %b8 := optCell_agree _ _ _ $$ CVo CVo'
  ihave %b9 := optCell_agree _ _ _ $$ CRj CRj'
  ihave %b10 := optCell_agree _ _ _ $$ CRh CRh'
  ihave %b11 := ownSlice_agree _ _ _ _ _ $$ He He'
  subst b11
  ihave %b12 := entsCellsU_agree _ _ _ $$ Hents Hents'
  ihave %b13 := snapOptCells_agree _ _ _ $$ Hs Hs'
  ihave %b14 := bytesC_agree _ _ _ $$ Cc Cc'
  ihave %b15 := ownSlice_agree _ _ _ _ _ $$ Hr Hr'
  ihave %b16 := ownSlice_agree _ _ _ _ _ $$ Hu Hu'
  ipureintro
  refine ⟨?_, b15⟩
  rcases f1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases f2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  simp only at b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b12 b13 b14 b16
  subst b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b12 b13 b14 b16
  rfl

mutual
/-- **A `*Message`'s fields frozen at `c`**, its responses' too, each at its content (`msgRoC` without
the hidden fields' invariants). -/
def msgCells : Loc → MsgC → IProp GF
  | l, .mk f rs => iprop(msgFCells l f (rs.map Prod.fst) ∗ respsCells rs)
/-- The responses' fields, each frozen at its content. -/
def respsCells : List (Loc × MsgC) → IProp GF
  | [] => iprop(emp)
  | (p, c) :: rs => iprop(msgCells p c ∗ respsCells rs)
end

mutual
theorem msgCells_persistent : ∀ (l : Loc) (c : MsgC), Persistent (msgCells (GF := GF) l c)
  | l, .mk f rs => by
    have := respsCells_persistent rs
    simp only [msgCells]; infer_instance
theorem respsCells_persistent : ∀ rs : List (Loc × MsgC), Persistent (respsCells (GF := GF) rs)
  | [] => by simp only [respsCells]; infer_instance
  | (p, c) :: rs => by
    have := msgCells_persistent p c
    have := respsCells_persistent rs
    simp only [respsCells]; infer_instance
end

mutual
theorem msgCells_timeless : ∀ (l : Loc) (c : MsgC), Timeless (msgCells (GF := GF) l c)
  | l, .mk f rs => by
    have := respsCells_timeless rs
    simp only [msgCells]; infer_instance
theorem respsCells_timeless : ∀ rs : List (Loc × MsgC), Timeless (respsCells (GF := GF) rs)
  | [] => by simp only [respsCells]; infer_instance
  | (p, c) :: rs => by
    have := msgCells_timeless p c
    have := respsCells_timeless rs
    simp only [respsCells]; infer_instance
end

instance msgCells_persistent' (l : Loc) (c : MsgC) : Persistent (msgCells (GF := GF) l c) :=
  msgCells_persistent l c

instance msgCells_timeless' (l : Loc) (c : MsgC) : Timeless (msgCells (GF := GF) l c) :=
  msgCells_timeless l c

instance respsCells_persistent' (rs : List (Loc × MsgC)) : Persistent (respsCells (GF := GF) rs) :=
  respsCells_persistent rs

open Iris.ProofMode in
mutual
/-- Two frozen views of a message agree, its responses included. -/
theorem msgCells_agree : ∀ (l : Loc) (c1 c2 : MsgC),
    msgCells (GF := GF) l c1 ⊢ msgCells l c2 -∗ ⌜c1 = c2⌝
  | l, .mk f1 rs1, .mk f2 rs2 => by
    simp only [msgCells]
    iintro ⟨H1, Hr1⟩ ⟨H2, Hr2⟩
    ihave %h := msgFCells_agree l f1 f2 _ _ $$ H1 H2
    obtain ⟨hf, hr⟩ := h
    subst hf
    ihave %hrs := respsCells_agree rs1 rs2 hr $$ Hr1 Hr2
    ipureintro; rw [hrs]
theorem respsCells_agree : ∀ (rs1 rs2 : List (Loc × MsgC)), rs1.map Prod.fst = rs2.map Prod.fst →
    respsCells (GF := GF) rs1 ⊢ respsCells rs2 -∗ ⌜rs1 = rs2⌝
  | [], [], _ => by iintro _ _; ipureintro; rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (p1, c1) :: rs1, (p2, c2) :: rs2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hp, hrs⟩ := h
    subst hp
    simp only [respsCells]
    iintro ⟨H1, Hr1⟩ ⟨H2, Hr2⟩
    ihave %e1 := msgCells_agree p1 c1 c2 $$ H1 H2
    ihave %e2 := respsCells_agree rs1 rs2 hrs $$ Hr1 Hr2
    ipureintro; rw [e1, e2]
end

open Iris.ProofMode in
/-- **`Message`'s carrier** (since 2026-12-03; until then `pbLevelCellsFalse`): its fields frozen, every
nested level's among them, its responses' recursively (`msgCells`, by structural recursion on the content),
at a content of size `n` with unknown fields `uf`. Its cached `PbModelSize` is specified only for a caller
holding the witness (`msgFresh`, `PbMsgEnc.lean`). -/
instance pbLevelCells_message : PbLevelCells GF raftpb.Message where
  cells l uf n := iprop(∃ c : MsgC, msgCells l c ∗ ⌜c.f.uf = uf ∧ msgSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := msgCells_agree l c1 c2 $$ H1 H2
    subst Ha
    ipureintro; rw [← h1.2, ← h2.2]

theorem pbCells_message (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raftpb.Message l uf n =
      iprop(∃ c : MsgC, msgCells l c ∗ ⌜c.f.uf = uf ∧ msgSize c = n⌝) := rfl

/-! ## The other types: no carrier yet -/

instance pbLevelCells_confChange : PbLevelCells GF raftpb.ConfChange := pbLevelCellsFalse _
instance pbLevelCells_confChangeV2 : PbLevelCells GF raftpb.ConfChangeV2 := pbLevelCellsFalse _

end cells

end EtcdGrove
end Perennial
