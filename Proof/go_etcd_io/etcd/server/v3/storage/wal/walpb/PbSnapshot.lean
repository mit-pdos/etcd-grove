/-
**`walpb.Snapshot` as a registered protobuf message type at its wire content**, and the WAL's
snapshot pointer predicates over it (W6 of `notes/wal-fsext-plan.md`, `SaveSnapshot`'s content
model; the pattern of `PbRecord.lean`).

- The wire content is `WalEnc.WalSnapC` (`Proof/go_etcd_io/etcd/server/v3/storage/WalPbSnapWire.lean`):
  `Index`, `Term` nil or set, `ConfState` nil or a `raftpb.ConfState`'s content (`WalCsC`), the
  unknown fields of both levels. Its model is `SnapshotMetadataM` (`WalSnapC.model`: what the getters
  read, a nil conf state as the zero one).
- `walSnapRoC l c`: a frozen `*walpb.Snapshot` holding exactly `c` (field-wise persistent points-tos, its
  conf state frozen too, `walCsRoC`), each level's hidden fields raft's `pbMsg` (`snapHidden` =
  `pbMsg walpb.Snapshot`, `walCsHidden` = `pbMsg raftpb.ConfState`: `state` and `sizeCache` in the
  protobuf invariant, the unknown fields frozen beside it; the conf state the server passes is raft's
  own snapshot metadata's, `storage.go:62-66` `ConfState: snap.Metadata.GetConfState()`). Until
  2026-12-03 `snapHidden` was an invariant of its own holding the unknown fields too
  (`notes/axiom-review/walsnap-uf-frozen.md`).
- `snapOwnC l c`: the decoded object, owned whole (as `recOwnC`): what `proto.Unmarshal` leaves.
- **The encoder is a transparent Lean function** (`WalEnc.snapEnc`), and so is the decoder `snapDecode`:
  the model of `wsnapDecodeC` (`PbSnapshotDecCore.lean`, `Wire.lean`'s decoder, which the generated
  `PbModelUnmarshal` is proved to run). `snapEncC_ok`, the round trip (protobuf-go decodes `snapEnc c` back
  to `c`'s model when both levels' unknown fields are valid at their schemas), is a theorem
  (`wsnapDecodeC_snapEnc`, from `Wire.decode_encode`); until 2026-12-03 `snapDecode` was opaque and
  `snapEncC_ok` an axiom, measured by `examples/stdlib/walpb/snapshot_test.go` (`TestSnapshotEncoder`,
  `TestSnapshotSchema`) and `snapshot_adv_test.go` (axiom review 2026-11-21,
  `notes/axiom-review/wal-pb-fmt.md`), which still check `snapEnc`/`walSnapSize` against protobuf-go.

**Trusted**: nothing (#37 S5, 2026-12-03; until then the registration `pbSnapC_reg`, `pbModelOf GF
walpb.Snapshot.ty = some …`: the generic `proto` specs take `PbCodecOk pbSnapC`, proved, `PbSnapshotCodecOk.lean`).

**The WAL's snapshot predicates** (the part's, in place of the main tree's `WalDisk.lean` ones, which
`etc/gen-part-copies.py` omits from the part's copy; same names):
- `walSnapAt Mr sp md al cs`: a frozen snapshot at a content `c` of model `md`, `Index` and `Term` set,
  conf state non-nil iff `cs`, **whose encoding is `Mr.encSnap md al`** (the marshaller parameter is the
  client's: one wire form per snapshot metadata, an obligation of the server at C6, ledger
  2026-11-13 "`walSnapAt` ties the object's encoding to `Mr.encSnap`");
- `walSnapIdTerm sp s`: a frozen snapshot whose getters read index and term `s`;
- `walSnapsAt ps snaps`: a list of those.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbRecord
public import Proof.go_etcd_io.etcd.server.v3.storage.WalEncRecs
public import Proof.go_etcd_io.etcd.server.v3.storage.WalPbSnapWire
public import Proof.go_etcd_io.raft.v3.InvPbCore
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotDecCore

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.wal go_etcd_io.raft.v3 WalEnc

/-! ## The model -/

/-- The zero conf state (what a nil one reads as). -/
def walCsZero : ConfStateM := ConfStateM.mk [] [] [] [] false

/-- **A conf state's model**: the lists, `AutoLeave` false if nil. -/
def WalEnc.WalCsC.model (c : WalCsC) : ConfStateM :=
  ⟨c.voters, c.learners, c.votersOutgoing, c.learnersNext, c.autoLeave.getD false⟩

/-- **A `walpb.Snapshot`'s model**: what `GetConfState()`, `GetIndex()`, `GetTerm()` read. -/
def WalEnc.WalSnapC.model (s : WalSnapC) : SnapshotMetadataM :=
  ⟨(s.confState.map WalCsC.model).getD walCsZero, s.index.getD (W64 0), s.term.getD (W64 0)⟩

/-- **Decoding a `walpb.Snapshot`'s bytes** (`proto.Unmarshal`): the model (what the getters read) of
`wsnapDecodeC bs` (`PbSnapshotDecCore.lean`, the decoder `PbModelUnmarshal` is proved to run), or `none`.
(Until 2026-12-03 opaque, its round trip the axiom `snapEncC_ok`.) -/
def snapDecode (bs : List w8) : Option SnapshotMetadataM := (wsnapDecodeC bs).map WalSnapC.model

/-- **`walpb.Snapshot`'s encoding round-trips** (until 2026-12-03 the axiom at the trust boundary; now a
theorem, from `wsnapDecodeC_snapEnc`; statement unchanged, the size premise bounding the conf state's
encoding). -/
theorem snapEncC_ok (c : WalSnapC) : (∀ p ∈ c.levels, ufWire p.1 p.2) → walSnapSize c < 2 ^ 63 →
    snapDecode (snapEnc c) = some c.model := by
  intro hu hs
  have hl : ∀ w ∈ c.confState, (csEnc w).length < 2 ^ 64 := by
    intro w hw
    have : (csEnc w).length ≤ walSnapSize c := by
      rcases c with ⟨ix, tm, cs, uf⟩
      simp only [Option.mem_def] at hw
      subst hw
      simp [walSnapSize, snapEnc, optBytesField]
      omega
    omega
  simp only [snapDecode, wsnapDecodeC_snapEnc c hu hl, Option.map_some]

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ## The frozen object -/

/-- **`walpb.Snapshot`'s Go type, for raft's `pbMsg`** (its schema `walSnapSchema`, `pbSchemaOf`). -/
instance : PbGoType walpb.Snapshot := ⟨walpb.Snapshot.ty⟩

/-- **A conf state pointer's fields frozen** (in a snapshot's carrier): nil, or a non-nil `*ConfState`
whose fields are frozen at `c` (raft's `csFieldCells`: the conf state's own carrier held structurally, not
its witness, so that two of them agree). -/
def walCsOptCells (p : Loc) : Option WalCsC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some c => iprop(⌜p ≠ null⌝ ∗ csFieldCells p c.toCSC)

instance walCsOptCells_persistent (p : Loc) (o : Option WalCsC) :
    Persistent (walCsOptCells (GF := GF) p o) := by
  cases o <;> unfold walCsOptCells <;> infer_instance

instance walCsOptCells_timeless (p : Loc) (o : Option WalCsC) :
    Timeless (walCsOptCells (GF := GF) p o) := by
  cases o <;> unfold walCsOptCells <;> infer_instance

open Iris.ProofMode in
theorem walCsOptCells_agree (p : Loc) : ∀ o1 o2 : Option WalCsC,
    walCsOptCells (GF := GF) p o1 ⊢ walCsOptCells p o2 -∗ ⌜o1 = o2⌝
  | none, none => by unfold walCsOptCells; iintro _ _; ipureintro; rfl
  | none, some _ => by unfold walCsOptCells; iintro %h ⟨%h', -⟩; exact absurd h h'
  | some _, none => by unfold walCsOptCells; iintro ⟨%h', -⟩ %h; exact absurd h h'
  | some a, some b => by
    unfold walCsOptCells
    iintro ⟨-, H1⟩ ⟨-, H2⟩
    ihave %h := csFieldCells_agree _ _ _ $$ H1 H2
    ipureintro
    rw [← WalCsC.ofCSC_toCSC a, ← WalCsC.ofCSC_toCSC b, h]

/-- **A `*walpb.Snapshot`'s visible fields frozen at `c`'s**: `Index`, `Term`, and the conf state pointer
with the conf state's fields (`walCsOptCells`). -/
def snapFieldCells (l : Loc) (c : WalSnapC) : IProp GF :=
  iprop(∃ (pi pt pc : Loc),
    l.[walpb.Snapshot, go!"Index"] ↦□ pi ∗ recCell pi c.index ∗
    l.[walpb.Snapshot, go!"Term"] ↦□ pt ∗ recCell pt c.term ∗
    l.[walpb.Snapshot, go!"ConfState"] ↦□ pc ∗ walCsOptCells pc c.confState)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
instance snapFieldCells_persistent (l : Loc) (c : WalSnapC) :
    Persistent (snapFieldCells (GF := GF) l c) := by
  unfold snapFieldCells; infer_instance

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
instance snapFieldCells_timeless (l : Loc) (c : WalSnapC) :
    Timeless (snapFieldCells (GF := GF) l c) := by
  unfold snapFieldCells; infer_instance

open Iris.ProofMode in
/-- Two frozen views of a snapshot's visible fields agree. -/
theorem snapFieldCells_agree (l : Loc) (c1 c2 : WalSnapC) :
    snapFieldCells (GF := GF) l c1 ⊢ snapFieldCells l c2 -∗
      ⌜c1.index = c2.index ∧ c1.term = c2.term ∧ c1.confState = c2.confState⌝ := by
  unfold snapFieldCells
  iintro ⟨%pi, %pt, %pc, HI, HIc, HT, HTc, HC, HCc⟩ ⟨%pi', %pt', %pc', HI', HIc', HT', HTc', HC', HCc'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HI HI'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HT HT'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HC HC'
  subst h1 h2 h3
  ihave %e1 := recCell_agree _ _ _ $$ HIc HIc'
  ihave %e2 := recCell_agree _ _ _ $$ HTc HTc'
  ihave %e3 := walCsOptCells_agree _ _ _ $$ HCc HCc'
  ipureintro; exact ⟨e1, e2, e3⟩

open Iris.ProofMode in
/-- **The size cache's carrier at `walpb.Snapshot`** (since 2026-12-03; until then `pbLevelCellsFalse`):
its visible fields frozen, the conf state's among them (`snapFieldCells`), at a content of size `n` with
unknown fields `uf`. A cached `PbModelSize` that recomputes reads the conf state's cache, so it is
specified only for a caller holding the witness (`snapFresh`, `PbSnapshotEnc.lean`; `notes/decisions.md`,
"raft's `pbMsg` with a size-cache flag"). -/
instance pbLevelCells_walSnapshot : PbLevelCells GF walpb.Snapshot where
  cells l uf n := iprop(∃ c : WalSnapC, snapFieldCells l c ∗ ⌜c.uf = uf ∧ walSnapSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := snapFieldCells_agree l c1 c2 $$ H1 H2
    ipureintro
    obtain ⟨e1, e2, e3⟩ := Ha
    rw [← h1.2, ← h2.2]
    rcases c1 with ⟨_, _, _, _⟩
    rcases c2 with ⟨_, _, _, _⟩
    simp only at e1 e2 e3 h1 h2
    subst e1 e2 e3
    rw [h1.1, h2.1]

theorem pbCells_walSnapshot (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) walpb.Snapshot l uf n =
      iprop(∃ c : WalSnapC, snapFieldCells l c ∗ ⌜c.uf = uf ∧ walSnapSize c = n⌝) := rfl

theorem pbSchemaOf_walSnapshot : pbSchemaOf walpb.Snapshot.ty = walSnapSchema := by
  unfold pbSchemaOf raftpb.Entry.ty raftpb.Message.ty raftpb.Snapshot.ty raftpb.SnapshotMetadata.ty
    raftpb.ConfState.ty raftpb.HardState.ty raftpb.ConfChange.ty raftpb.ConfChangeSingle.ty
    raftpb.ConfChangeV2.ty walpb.Record.ty walpb.Snapshot.ty
  simp

/-- **The hidden fields of a `*walpb.Snapshot`**: raft's `pbMsg walpb.Snapshot` (`state` and `sizeCache`
in the protobuf invariant with the size cache's flag, whose carrier is `pbLevelCells_walSnapshot`; the unknown fields frozen
beside it, valid at `walSnapSchema`). Until 2026-12-03 an invariant of its own holding the unknown fields
too, which no method could read (`notes/decisions.md`, "walpb's `snapHidden` as raft's `pbMsg`"; the
no-writer check: `notes/axiom-review/walsnap-uf-frozen.md`). -/
def snapHidden (l : Loc) (uf : List w8) : IProp GF := pbMsg walpb.Snapshot l uf

/-- **The hidden fields of a `*raftpb.ConfState`**: raft's `pbMsg raftpb.ConfState` (since 2026-12-03, when
`pbMsg` gained the size cache's flag; until then its text word for word, at `csSchema`; see the file
header). -/
def walCsHidden (l : Loc) (uf : List w8) : IProp GF := pbMsg raftpb.ConfState l uf

instance snapHidden_persistent (l : Loc) (uf : List w8) :
    Persistent (snapHidden (GF := GF) l uf) := by unfold snapHidden; infer_instance

/-- A frozen snapshot's unknown fields are valid at `walSnapSchema`. -/
theorem snapHidden_uf (l : Loc) (uf : List w8) :
    snapHidden (GF := GF) l uf ⊢ ⌜ufWire walSnapSchema uf⌝ := by
  unfold snapHidden
  have h := pbMsg_ufWire (GF := GF) walpb.Snapshot l uf
  rwa [show PbGoType.goTy walpb.Snapshot = walpb.Snapshot.ty from rfl, pbSchemaOf_walSnapshot] at h

/-- **Freezing a snapshot's hidden fields** (once, after its last write): `state` and `sizeCache` into
the protobuf invariant, the unknown fields persisted. -/
theorem snapHidden_alloc (l : Loc) (st : google_golang_org.protobuf.internal.impl.MessageState)
    (sc : w32) (us : GoSlice) (uf : List w8) (E : CoPset) (huf : ufWire walSnapSchema uf) :
    ⊢ (l.[walpb.Snapshot, go!"state"] ↦ st : IProp GF) -∗ l.[walpb.Snapshot, go!"sizeCache"] ↦ sc -∗
      l.[walpb.Snapshot, go!"unknownFields"] ↦ us -∗ us ↦* uf ={E}=∗ snapHidden l uf := by
  iintro H1 H2 H3 H4
  unfold snapHidden
  iapply (pbMsg_alloc walpb.Snapshot l st sc us uf E
    (by rw [show PbGoType.goTy walpb.Snapshot = walpb.Snapshot.ty from rfl, pbSchemaOf_walSnapshot]
        exact huf))
  iframe
instance walCsHidden_persistent (l : Loc) (uf : List w8) :
    Persistent (walCsHidden (GF := GF) l uf) := by unfold walCsHidden; infer_instance

/-- A frozen conf state's unknown fields are valid at `csSchema`. -/
theorem walCsHidden_uf (l : Loc) (uf : List w8) :
    walCsHidden (GF := GF) l uf ⊢ ⌜ufWire csSchema uf⌝ := by
  unfold walCsHidden
  have h := pbMsg_ufWire (GF := GF) raftpb.ConfState l uf
  rwa [show PbGoType.goTy raftpb.ConfState = raftpb.ConfState.ty from rfl, pbSchemaOf_confState] at h

/-- **A frozen `*raftpb.ConfState` holding exactly `c`.** -/
def walCsRoC (p : Loc) (c : WalCsC) : IProp GF :=
  iprop(∃ (sv sl so sn : GoSlice) (pa : Loc),
    ⌜p ≠ null⌝ ∗
    p.[raftpb.ConfState, go!"Voters"] ↦□ sv ∗ sv ↦*□ c.voters ∗
    p.[raftpb.ConfState, go!"Learners"] ↦□ sl ∗ sl ↦*□ c.learners ∗
    p.[raftpb.ConfState, go!"VotersOutgoing"] ↦□ so ∗ so ↦*□ c.votersOutgoing ∗
    p.[raftpb.ConfState, go!"LearnersNext"] ↦□ sn ∗ sn ↦*□ c.learnersNext ∗
    p.[raftpb.ConfState, go!"AutoLeave"] ↦□ pa ∗ recCell pa c.autoLeave ∗
    walCsHidden p c.uf)

/-- A frozen conf state pointer: nil, or a frozen `*raftpb.ConfState`. -/
def walCsOptRoC (p : Loc) : Option WalCsC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some c => walCsRoC p c

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
instance walCsRoC_persistent (p : Loc) (c : WalCsC) : Persistent (walCsRoC (GF := GF) p c) := by
  unfold walCsRoC; infer_instance

instance walCsOptRoC_persistent (p : Loc) (o : Option WalCsC) :
    Persistent (walCsOptRoC (GF := GF) p o) := by
  cases o <;> unfold walCsOptRoC <;> infer_instance

/-- **A frozen `*walpb.Snapshot` at `l` holding exactly `c`.** -/
def walSnapRoC (l : Loc) (c : WalSnapC) : IProp GF :=
  iprop(∃ (pi pt pc : Loc),
    ⌜l ≠ null⌝ ∗
    l.[walpb.Snapshot, go!"Index"] ↦□ pi ∗ recCell pi c.index ∗
    l.[walpb.Snapshot, go!"Term"] ↦□ pt ∗ recCell pt c.term ∗
    l.[walpb.Snapshot, go!"ConfState"] ↦□ pc ∗ walCsOptRoC pc c.confState ∗
    snapHidden l c.uf)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
instance walSnapRoC_persistent (l : Loc) (c : WalSnapC) : Persistent (walSnapRoC (GF := GF) l c) := by
  unfold walSnapRoC; infer_instance

/-- A set cell's points-to. -/
theorem recCell_of_eq_some {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (p : Loc)
    {o : Option V} {v : V} (h : o = some v) : recCell (GF := GF) p o ⊢ p ↦□ v := by
  subst h; unfold recCell; exact .rfl

/-- A frozen conf state pointer is nil iff the content has none. -/
theorem walCsOptRoC_null (p : Loc) (o : Option WalCsC) :
    walCsOptRoC (GF := GF) p o ⊢ ⌜p = null ↔ o = none⌝ := by
  cases o with
  | none => unfold walCsOptRoC; iintro %H; ipureintro; simp [H]
  | some c =>
    unfold walCsOptRoC walCsRoC
    iintro ⟨%sv, %sl, %so, %sn, %pa, %Hn, -⟩
    ipureintro; simp [Hn]

/-- A frozen snapshot is not nil. -/
theorem snapRoC_ne (l : Loc) (c : WalSnapC) : walSnapRoC (GF := GF) l c ⊢ ⌜l ≠ null⌝ := by
  unfold walSnapRoC
  iintro ⟨%pi, %pt, %pc, %Hn, -⟩
  ipureintro; exact Hn

/-- A frozen snapshot's unknown fields are valid at both levels. -/
theorem snapRoC_uf (l : Loc) (c : WalSnapC) :
    walSnapRoC (GF := GF) l c ⊢ ⌜∀ p ∈ c.levels, ufWire p.1 p.2⌝ := by
  unfold walSnapRoC
  iintro ⟨%pi, %pt, %pc, -, -, -, -, -, -, Hc, Hh⟩
  ihave %Hu := snapHidden_uf _ _ $$ Hh
  rcases hc : c.confState with _ | cs
  · iclear Hc
    ipureintro
    intro p hp
    simp only [WalSnapC.levels, hc, List.mem_singleton] at hp
    subst hp; exact Hu
  · iunfold walCsOptRoC at Hc
    iunfold walCsRoC at Hc
    icases Hc with ⟨%sv, %sl, %so, %sn, %pa, -, -, -, -, -, -, -, -, -, -, -, Hh⟩
    ihave %Hcu := walCsHidden_uf _ _ $$ Hh
    ipureintro
    intro p hp
    simp only [WalSnapC.levels, hc, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl
    · exact Hu
    · exact Hcu

/-- A frozen conf state's fields are its carrier's (`csFieldCells`, the unknown fields from its
`pbMsg`). -/
theorem walCsRoC_cells (p : Loc) (c : WalCsC) :
    walCsRoC (GF := GF) p c ⊢ ⌜p ≠ null⌝ ∗ csFieldCells p c.toCSC := by
  unfold walCsRoC walCsHidden pbMsg
  iintro ⟨%sv, %sl, %so, %sn, %pa, %Hn, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #H9, #Ha, -,
    ⟨%us, #HU, #Hu⟩, -⟩
  isplitr
  · ipureintro; exact Hn
  unfold csFieldCells
  iexists sv, sl, so, sn, pa, us
  rcases c with ⟨v, l, vo, ln, al, uf⟩
  have hc : ∀ o : Option Bool, recCell (GF := GF) pa o = optCell pa o := by
    intro o; cases o <;> rfl
  rw [hc] at *
  simp only [WalCsC.toCSC]
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 Ha HU Hu

theorem walCsOptRoC_cells (p : Loc) (o : Option WalCsC) :
    walCsOptRoC (GF := GF) p o ⊢ walCsOptCells p o := by
  cases o with
  | none => unfold walCsOptRoC walCsOptCells; exact .rfl
  | some c => unfold walCsOptRoC walCsOptCells; exact walCsRoC_cells p c

/-- **A frozen snapshot's fields are a carrier at its size** (what its recomputing `PbModelSize` stores
under, `pbCacheSt_store_set`). -/
theorem snapRoC_cells (l : Loc) (c : WalSnapC) :
    walSnapRoC (GF := GF) l c ⊢ pbCells walpb.Snapshot l c.uf (walSnapSize c) := by
  rw [pbCells_walSnapshot]
  unfold walSnapRoC
  iintro ⟨%pi, %pt, %pc, -, #HI, #HIc, #HT, #HTc, #HC, #Hc, -⟩
  ihave #Hc' := walCsOptRoC_cells pc c.confState $$ Hc
  iexists c
  isplitl
  · unfold snapFieldCells
    iexists pi, pt, pc
    iframe HI HIc HT HTc HC Hc'
  · ipureintro; exact ⟨rfl, rfl⟩

/-- A frozen snapshot's hidden fields. -/
theorem snapRoC_hidden (l : Loc) (c : WalSnapC) :
    walSnapRoC (GF := GF) l c ⊢ snapHidden l c.uf := by
  unfold walSnapRoC
  iintro ⟨%pi, %pt, %pc, -, -, -, -, -, -, -, #Hh⟩
  iexact Hh

/-! ## The decoded object -/

/-- A decoded conf state pointer, owned: nil, or a `*raftpb.ConfState` holding exactly `c`. -/
def walCsOwnC (p : Loc) : Option WalCsC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some c => iprop(∃ v : raftpb.ConfState,
      p ↦ v ∗ v.Voters' ↦* c.voters ∗ v.Learners' ↦* c.learners ∗
      v.VotersOutgoing' ↦* c.votersOutgoing ∗ v.LearnersNext' ↦* c.learnersNext ∗
      recCell v.AutoLeave' c.autoLeave ∗ v.unknownFields' ↦* c.uf ∗ ⌜ufWire csSchema c.uf⌝)

/-- **A decoded `*walpb.Snapshot` at `l` holding exactly `c`, owned whole** (as `recOwnC`: the
decoded message is fresh, and protobuf-go keeps no reference to it after `Unmarshal` returns). -/
def snapOwnC (l : Loc) (c : WalSnapC) : IProp GF :=
  iprop(∃ v : walpb.Snapshot,
    l ↦ v ∗ recCell v.Index' c.index ∗ recCell v.Term' c.term ∗ walCsOwnC v.ConfState' c.confState ∗
    v.unknownFields' ↦* c.uf ∗ ⌜ufWire walSnapSchema c.uf⌝)

/-! ## The registered instance -/

/-- **The store of a conf state** (always allocated; its lists `nil` if empty, `AutoLeave` `nil`
if `false`), as rafthttp's `csTree`. -/
def walCsTree (c : ConfStateM) : VTree :=
  .ptr raftpb.ConfState.ty (.strct raftpb.ConfState.ty
    [(go!"Voters", go.GoType.SliceType go.uint64), (go!"Learners", go.GoType.SliceType go.uint64),
     (go!"VotersOutgoing", go.GoType.SliceType go.uint64),
     (go!"LearnersNext", go.GoType.SliceType go.uint64),
     (go!"AutoLeave", go.GoType.PointerType go.bool)]
    [bytesTree go.uint64 c.Voters', bytesTree go.uint64 c.Learners',
     bytesTree go.uint64 c.VotersOutgoing', bytesTree go.uint64 c.LearnersNext',
     cellTree go.bool c.AutoLeave'])

/-- **The store of a snapshot's metadata** (each scalar `nil` if zero, the conf state allocated). -/
def walSnapTree (m : SnapshotMetadataM) : VTree :=
  .strct walpb.Snapshot.ty
    [(go!"Index", go.GoType.PointerType go.uint64), (go!"Term", go.GoType.PointerType go.uint64),
     (go!"ConfState", go.GoType.PointerType raftpb.ConfState.ty)]
    [cellTree go.uint64 m.Index', cellTree go.uint64 m.Term', walCsTree m.ConfState']

/-- **`walpb.Snapshot` at its wire content: the data** (no axiom). -/
def pbSnapM : PbModelC GF where
  ty := walpb.Snapshot.ty
  M := SnapshotMetadataM
  ro l m := iprop(∃ c, walSnapRoC l c ∗ ⌜c.model = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := snapDecode bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val walpb.Snapshot))
  dec l m := iprop(∃ c, snapOwnC l c ∗ ⌜c.model = m⌝)
  C := WalSnapC
  roC := walSnapRoC
  roC_persistent _ _ := inferInstance
  modelOf := WalSnapC.model
  levels := WalSnapC.levels
  size := walSnapSize
  tree := walSnapTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := snapRoC_uf l c
  decC l c := snapOwnC l c
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`walpb.Snapshot` at its wire content** (the registered instance): the data and the encoder
`snapEnc`, whose `enc_ok` is `snapEncC_ok`. -/
def pbSnapC : PbTypeC GF where
  data := pbSnapM
  encd := { enc := snapEnc
            enc_ok := fun c _ hu hs => ⟨snapEncC_ok c hu hs, rfl⟩ }

@[simp] theorem pbEncC_pbSnapC (c : WalSnapC) : pbEncC (pbSnapC (GF := GF)) c = snapEnc c := rfl
@[simp] theorem pbSnapC_ty : (pbSnapC (GF := GF)).data.ty = walpb.Snapshot.ty := rfl
@[simp] theorem pbSnapC_roC : (pbSnapC (GF := GF)).data.roC = walSnapRoC := rfl
@[simp] theorem pbSnapC_C : (pbSnapC (GF := GF)).data.C = WalSnapC := rfl
@[simp] theorem pbSnapC_modelOf : (pbSnapC (GF := GF)).data.modelOf = WalSnapC.model := rfl
@[simp] theorem pbSnapC_size : (pbSnapC (GF := GF)).data.size = walSnapSize := rfl
@[simp] theorem pbSnapC_decC (l : Loc) (c : WalSnapC) :
    (pbSnapC (GF := GF)).data.decC l c = snapOwnC l c := rfl

/-! ## The WAL's snapshot predicates (see the file header) -/

/-- **`sp` points to a frozen `walpb.Snapshot` of metadata `md`, with `Index` and `Term` set, whose
conf state is non-nil iff `cs` and whose encoding is `Mr.encSnap md al`** (persistent; `al`: the history's
presence bit, `WalOpG.snap`). -/
def walSnapAt (Mr : WalMarshal) (sp : Loc) (md : SnapshotMetadataM) (al cs : Bool) : IProp GF :=
  iprop(∃ c : WalSnapC, walSnapRoC sp c ∗
    ⌜c.model = md ∧ c.index = some md.Index' ∧ c.term = some md.Term' ∧
      cs = c.confState.isSome ∧ snapEnc c = Mr.encSnap md al⌝)

/-- **`sp` points to a frozen `walpb.Snapshot` whose getters read index and term `s`**
(persistent). -/
def walSnapIdTerm (sp : Loc) (s : w64 × w64) : IProp GF :=
  iprop(∃ c : WalSnapC, walSnapRoC sp c ∗ ⌜(c.model.Index', c.model.Term') = s⌝)

/-- **The pointers `ps` point to `walpb.Snapshot`s of indexes and terms `snaps`**, in order
(persistent). -/
def walSnapsAt (ps : List Loc) (snaps : List (w64 × w64)) : IProp GF :=
  iprop([∗list] p; s ∈ ps; snaps, walSnapIdTerm p s)

instance walSnapAt_persistent (Mr : WalMarshal) (sp : Loc) (md : SnapshotMetadataM) (al cs : Bool) :
    Persistent (walSnapAt (GF := GF) Mr sp md al cs) := by unfold walSnapAt; infer_instance
instance walSnapIdTerm_persistent (sp : Loc) (s : w64 × w64) :
    Persistent (walSnapIdTerm (GF := GF) sp s) := by unfold walSnapIdTerm; infer_instance

/-- A snapshot of metadata `md` reads index and term `md`'s. -/
theorem walSnapAt_idTerm (Mr : WalMarshal) (sp : Loc) (md : SnapshotMetadataM) (al cs : Bool) :
    walSnapAt (GF := GF) Mr sp md al cs ⊢ walSnapIdTerm sp (md.Index', md.Term') := by
  unfold walSnapAt walSnapIdTerm
  iintro ⟨%c, #H, %Hm, -⟩
  iexists c
  iframe H
  ipureintro; rw [Hm]

end defs

/-! (#37 S5, 2026-12-03) Until then the registration axiom `pbSnapC_reg` (`pbModelOf GF walpb.Snapshot.ty = some pbSnapC`) stood
here; the generic `proto` specs now take `PbCodecOk pbSnapC`, proved from the type's methods (`PbSnapshotCodecOk.lean`, `pbSnapC_codecOk`). -/

/-! ## `Sat` (the model-param gate's rule 7) -/

section sat
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : go_etcd_io.raft.v3.raftpb.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

/-- **A conf state's store**: a fresh pointer to an owned conf state at a content of model `cs`. -/
theorem treeWp_walCs (cs : ConfStateM) (Φ : val → IProp GF) :
    (∀ p : Loc, ∀ c : WalCsC, walCsOwnC p (some c) -∗ ⌜c.model = cs⌝ -∗ Φ #p) ⊢
      treeWp (walCsTree cs) Φ := by
  iintro H
  unfold walCsTree
  iapply (treeWp_ptr_fupd (V := raftpb.ConfState))
  simp only [treeWp, treeWpL]
  iapply treeWp_bytes
  iintro %sv %Hsv Hsv -
  isplitr
  · ipureintro; exact isPanic_intoVal sv
  iapply treeWp_bytes
  iintro %sl %Hsl Hsl -
  isplitr
  · ipureintro; exact isPanic_intoVal sl
  iapply treeWp_bytes
  iintro %so %Hso Hso -
  isplitr
  · ipureintro; exact isPanic_intoVal so
  iapply treeWp_bytes
  iintro %sn %Hsn Hsn -
  isplitr
  · ipureintro; exact isPanic_intoVal sn
  iapply treeWp_cell
  iintro %pa Hpa
  isplitr
  · ipureintro; exact isPanic_intoVal pa
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  imod recCell_freeze pa cs.AutoLeave' $$ Hpa with ⟨%oa, #ca, %ha⟩
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  imodintro
  have hm : WalCsC.model ⟨cs.Voters', cs.Learners', cs.VotersOutgoing', cs.LearnersNext', oa, []⟩ =
      cs := by
    rcases cs with ⟨a, b, c, d, e⟩
    simp only [WalCsC.model] at ha ⊢
    rw [← ha]; rfl
  ihave Hc : walCsOwnC p
      (some ⟨cs.Voters', cs.Learners', cs.VotersOutgoing', cs.LearnersNext', oa, []⟩) $$
      [Hp Hsv Hsl Hso Hsn]
  · unfold walCsOwnC
    iexists _
    iframe Hp Hsv Hsl Hso Hsn ca
    isplitl
    · iexact Hnil
    · ipureintro; exact ufWire_nil _
  iapply H $$ %p %_ Hc %hm

/-- **`pbSnapM`'s decoded model is satisfiable** by the generic store. -/
theorem pbSnapM_sat : (pbSnapM (GF := GF)).Sat := by
  refine ⟨⟨walpb.Snapshot, inferInstance, inferInstance,
    (inferInstance : IntoValTyped walpb.Snapshot walpb.Snapshot.ty), fun l => .rfl⟩, ?_⟩
  intro m l
  simp only [pbSnapM]
  iintro Hl
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := walpb.Snapshot) (ty := walpb.Snapshot.ty) l
    (zero_val walpb.Snapshot))
  simp only [walSnapTree, treeWp, treeWpL]
  iapply treeWp_cell
  iintro %pi Hpi
  isplitr
  · ipureintro; exact isPanic_intoVal pi
  iapply treeWp_cell
  iintro %pt Hpt
  isplitr
  · ipureintro; exact isPanic_intoVal pt
  iapply treeWp_walCs
  iintro %pc %cc Hc %Hcc
  isplitr
  · ipureintro; exact isPanic_intoVal pc
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  imod recCell_freeze pi m.Index' $$ Hpi with ⟨%o1, #c1, %h1⟩
  imod recCell_freeze pt m.Term' $$ Hpt with ⟨%o2, #c2, %h2⟩
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  imodintro
  iexists ⟨o1, o2, some cc, []⟩
  unfold snapOwnC
  isplitl
  · iexists _
    iframe Hl c1 c2 Hc
    isplitl
    · iexact Hnil
    · ipureintro; exact ufWire_nil _
  · ipureintro
    rcases m with ⟨cs, i, t⟩
    simp only [WalSnapC.model] at h1 h2 ⊢
    rw [← h1, ← h2, Option.map_some, Option.getD_some, Hcc]; rfl

end sat

end EtcdGrove
end Perennial
