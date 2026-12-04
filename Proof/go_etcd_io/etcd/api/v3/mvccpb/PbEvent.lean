/-
**`mvccpb.Event` as a protobuf message type at its wire content** (#37 S4.3 batch G, 2026-12-04):
`PutResponse`'s objects (`etcdserverpb/PbPutResponse.lean`) with both sub-messages `KeyValue`s (`Kv`,
`PrevKv`, always frozen: `kvRoC` or nil) and the enum `Type` beside them (a value field: frozen `↦□`,
owned a value of the struct, as `RangeRequest`'s `SortOrder`).

- **The carrier**: the level's `Type` and two pointer fields frozen, and the sub-messages' frozen fields
  and unknown fields (`optKvFz`, `PbPutResponse.lean`).
- **The witness** `eventFresh l c`: the level's flag (`pbFresh`) and each present sub-message's
  (`eventSubFresh`); a cached size call is exact only under it (`Event.PbModelSize.spec` excludes
  `cached = true` without it, as `PutResponse`'s).
- **Owned** (`eventOwnP l c sc pk pp`): the struct at `1`, its sub-message pointers (frozen sub-messages),
  its unknown fields at some fraction.
- **Decoded** (`eventDecSt`): the struct and its sub-messages owned whole (`kvDecSt`); `eventDecSt_freeze`
  freezes the sub-messages (an update).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbEventWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType mvccpb.Event :=
  ⟨mvccpb.Event.ty⟩

theorem pbSchemaOf_event [GooseExts] [GoGlobalContext] :
    pbSchemaOf mvccpb.Event.ty = [] := by
  unfold pbSchemaOf mvccpb.Event.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The level's visible fields frozen, with its sub-messages' frozen fields** (the carrier). -/
def eventCells (l : Loc) (c : EventC) : IProp GF :=
  iprop(∃ pk pp : Loc, l.[mvccpb.Event, go!"Type"] ↦□ c.type ∗ l.[mvccpb.Event, go!"Kv"] ↦□ pk ∗
    l.[mvccpb.Event, go!"PrevKv"] ↦□ pp ∗ optKvFz pk c.kv ∗ optKvFz pp c.prevKv)

/-- **The level's visible fields frozen, with its frozen sub-messages.** -/
def eventSubs (l : Loc) (c : EventC) : IProp GF :=
  iprop(∃ pk pp : Loc, l.[mvccpb.Event, go!"Type"] ↦□ c.type ∗ l.[mvccpb.Event, go!"Kv"] ↦□ pk ∗
    l.[mvccpb.Event, go!"PrevKv"] ↦□ pp ∗ optKv pk c.kv ∗ optKv pp c.prevKv)

instance eventCells_persistent (l : Loc) (c : EventC) : Persistent (eventCells (GF := GF) l c) := by
  unfold eventCells; infer_instance

instance eventSubs_persistent (l : Loc) (c : EventC) : Persistent (eventSubs (GF := GF) l c) := by
  unfold eventSubs; infer_instance

instance eventCells_timeless (l : Loc) (c : EventC) : Timeless (eventCells (GF := GF) l c) := by
  unfold eventCells; infer_instance

open Iris.ProofMode in
theorem eventCells_agree (l : Loc) (c1 c2 : EventC) :
    eventCells (GF := GF) l c1 ⊢ eventCells l c2 -∗
      ⌜c1.type = c2.type ∧ c1.kv = c2.kv ∧ c1.prevKv = c2.prevKv⌝ := by
  unfold eventCells
  iintro ⟨%pk, %pp, H0, H1, H2, Hk, Hp⟩ ⟨%pk', %pp', H0', H1', H2', Hk', Hp'⟩
  ihave %e0 := typedPointsto_agree_wand _ _ _ _ _ $$ H0 H0'
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ H2 H2'
  subst e1 e2
  ihave %a1 := optKvFz_agree _ _ _ $$ Hk Hk'
  ihave %a2 := optKvFz_agree _ _ _ $$ Hp Hp'
  ipureintro; exact ⟨e0, a1, a2⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_event [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF mvccpb.Event where
  cells l uf n := iprop(∃ c : EventC, eventCells l c ∗ ⌜c.uf = uf ∧ eventSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := eventCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold eventSize
    rw [Ha.1, Ha.2.1, Ha.2.2, h1.1, h2.1]

theorem pbCells_event [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) mvccpb.Event l uf n =
      iprop(∃ c : EventC, eventCells l c ∗ ⌜c.uf = uf ∧ eventSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*Event` holding exactly `c`.** -/
def eventRoC (l : Loc) (c : EventC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ eventSubs l c ∗ pbMsg mvccpb.Event l c.uf ∗ ⌜ufWire eventSchema c.uf⌝)

instance eventRoC_persistent (l : Loc) (c : EventC) : Persistent (eventRoC (GF := GF) l c) := by
  unfold eventRoC; infer_instance

/-- The present sub-messages' size caches fresh, for good. -/
def eventSubFresh (pk pp : Loc) (c : EventC) : IProp GF :=
  iprop((match c.kv with | none => True | some k => kvFresh pk k) ∗
    (match c.prevKv with | none => True | some k => kvFresh pp k))

instance eventSubFresh_persistent (pk pp : Loc) (c : EventC) :
    Persistent (eventSubFresh (GF := GF) pk pp c) := by
  unfold eventSubFresh
  rcases c with ⟨_, _ | _, _ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbEventC`'s
`PbCodecOk` witness). -/
def eventFresh (l : Loc) (c : EventC) : IProp GF :=
  iprop(pbFresh mvccpb.Event l c.uf (eventSize c) ∗
    ∃ pk pp : Loc, l.[mvccpb.Event, go!"Kv"] ↦□ pk ∗
      l.[mvccpb.Event, go!"PrevKv"] ↦□ pp ∗ eventSubFresh pk pp c)

instance eventFresh_persistent (l : Loc) (c : EventC) : Persistent (eventFresh (GF := GF) l c) := by
  unfold eventFresh; infer_instance

open Iris.ProofMode in
theorem eventRoC_cells (l : Loc) (c : EventC) :
    eventRoC (GF := GF) l c ⊢ pbCells mvccpb.Event l c.uf (eventSize c) := by
  rw [pbCells_event]
  unfold eventRoC eventSubs
  iintro ⟨-, ⟨%pk, %pp, #H0, #H1, #H2, #Hk, #Hp⟩, -, -⟩
  iexists c
  isplitl
  · unfold eventCells
    iexists pk, pp
    iframe H0 H1 H2
    isplitl
    · iapply optKv_fz; iexact Hk
    · iapply optKv_fz; iexact Hp
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*Event` holding `c`**, its cache `sc`, its frozen sub-messages at `pk`, `pp`. -/
def eventOwnP (l : Loc) (c : EventC) (sc : w32) (pk pp : Loc) : IProp GF :=
  iprop(∃ v : mvccpb.Event, l ↦ v ∗
    ⌜v.Type' = c.type ∧ v.Kv' = pk ∧ v.PrevKv' = pp ∧ v.sizeCache' = sc ∧ ufWire eventSchema c.uf⌝ ∗
    optKv pk c.kv ∗ optKv pp c.prevKv ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*Event` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def eventOwnC (l : Loc) (c : EventC) : IProp GF :=
  iprop(∃ (sc : w32) (pk pp : Loc), eventOwnP l c sc pk pp)

/-- An owned `*Event` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def eventOwnFresh (l : Loc) (c : EventC) : IProp GF :=
  iprop(∃ pk pp : Loc, eventOwnP l c (cacheStore (eventSize c)) pk pp ∗ eventSubFresh pk pp c)

/-- Any owned `*Event`. -/
def eventAny (l : Loc) : IProp GF := iprop(∃ v : mvccpb.Event, l ↦ v)

/-- **A `*Event` at `l` holding `c` while it is decoded or merged into**, its sub-messages too. -/
def eventDecSt (l : Loc) (c : EventC) : IProp GF :=
  iprop(∃ v : mvccpb.Event,
    l ↦ v ∗ ⌜v.Type' = c.type⌝ ∗ optKvDec v.Kv' c.kv ∗ optKvDec v.PrevKv' c.prevKv ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem eventDecSt_freeze (l : Loc) (c : EventC) (hu : eventUfValid c) (E : CoPset) :
    eventDecSt (GF := GF) l c ⊢ |={E}=> eventOwnC l c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  unfold eventDecSt eventOwnC eventOwnP
  iintro ⟨%v, Hl, %Ht, Hk, Hp, HUs, -⟩
  ihave Hk' : |={E}=> optKv (GF := GF) v.Kv' c.kv $$ [Hk]
  · cases hk : c.kv with
    | none => simp only [optKvDec, optKv]; iintro; iexact Hk
    | some k =>
      simp only [optKvDec, optKv]
      iapply (kvDecSt_freeze _ k (hu1 k hk) E)
      iexact Hk
  ihave Hp' : |={E}=> optKv (GF := GF) v.PrevKv' c.prevKv $$ [Hp]
  · cases hk : c.prevKv with
    | none => simp only [optKvDec, optKv]; iintro; iexact Hp
    | some k =>
      simp only [optKvDec, optKv]
      iapply (kvDecSt_freeze _ k (hu2 k hk) E)
      iexact Hp
  imod Hk' with Hk
  imod Hp' with Hp
  imodintro
  iexists v.sizeCache', v.Kv', v.PrevKv', v
  iframe Hl Hk Hp
  isplitr
  · ipureintro; exact ⟨Ht, rfl, rfl, rfl, hu0⟩
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem eventDecSt_any (l : Loc) (c : EventC) : eventDecSt (GF := GF) l c ⊢ eventAny l := by
  unfold eventDecSt eventAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **The store of an `Event`**: its type, each present sub-message a pointer to its own store
(`kvTree`), an absent one nil. The unknown fields are not stored (a program's literal cannot set them). -/
def eventTree (m : EventC) : VTree :=
  .strct mvccpb.Event.ty
    [(go!"Type", mvccpb.Event_EventType.ty),
     (go!"Kv", go.GoType.PointerType mvccpb.KeyValue.ty),
     (go!"PrevKv", go.GoType.PointerType mvccpb.KeyValue.ty)]
    [.leaf #m.type, optKvTree m.kv, optKvTree m.prevKv]

/-- The levels of an `Event`: its own, and each present sub-message's. -/
def eventLevels (c : EventC) : List (FieldSchema × List w8) :=
  (eventSchema, c.uf) ::
    ((match c.kv with | none => [] | some k => [(kvSchema, k.uf)]) ++
      (match c.prevKv with | none => [] | some k => [(kvSchema, k.uf)]))

theorem eventLevels_valid (c : EventC) :
    (∀ p ∈ eventLevels c, ufWire p.1 p.2) ↔ eventUfValid c := by
  rcases c with ⟨_, _ | h, _ | k, u⟩ <;> simp [eventLevels, eventUfValid]

open Iris.ProofMode in
theorem eventRoC_valid (l : Loc) (c : EventC) : eventRoC (GF := GF) l c ⊢ ⌜eventUfValid c⌝ := by
  unfold eventRoC eventSubs
  iintro ⟨-, ⟨%pk, %pp, -, -, -, Hk, Hp⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ k, c.kv = some k → ufWire kvSchema k.uf⌝ $$ [Hk]
  · cases hk : c.kv with
    | none => ipureintro; intro k e; cases e
    | some k =>
      simp only [optKv]; unfold kvRoC
      icases Hk with ⟨-, -, -, %H⟩
      ipureintro; intro k' e; simp only [Option.some.injEq] at e; subst e; exact H
  ihave %H2 : ⌜∀ k, c.prevKv = some k → ufWire kvSchema k.uf⌝ $$ [Hp]
  · cases hk : c.prevKv with
    | none => ipureintro; intro k e; cases e
    | some k =>
      simp only [optKv]; unfold kvRoC
      icases Hp with ⟨-, -, -, %H⟩
      ipureintro; intro k' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hu, H1, H2⟩

open Iris.ProofMode in
/-- **`Event` at its wire content: the data** (no axiom). Its model is its content. -/
def pbEventM : PbModelC GF where
  ty := mvccpb.Event.ty
  M := EventC
  ro l m := iprop(∃ c, eventRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := eventDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val mvccpb.Event))
  dec l m := iprop(∃ c, eventOwnC l c ∗ ⌜id c = m⌝)
  C := EventC
  roC := eventRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := eventLevels
  size := eventSize
  tree := eventTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := eventRoC_valid l c $$ H
    ipureintro
    exact (eventLevels_valid c).2 Hu
  decC := eventOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`Event`'s encoder**: `eventEnc`, its `enc_ok` the round trip (a theorem: no axiom). -/
def pbEventC : PbTypeC GF where
  data := pbEventM
  encd := { enc := eventEnc
            enc_ok := fun c _ hu hs =>
              ⟨eventDecodeC_enc c ((eventLevels_valid c).1 hu) hs, eventEnc_length c⟩ }

/-- **`Event`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbEventO : PbOwned (pbEventC (GF := GF)) where
  ownC := eventOwnC
  ownCFresh := eventOwnFresh
  anyC := eventAny

@[simp] theorem pbEncC_pbEventC (c : EventC) : pbEncC (pbEventC (GF := GF)) c = eventEnc c := rfl
@[simp] theorem pbEventC_ty : (pbEventC (GF := GF)).data.ty = mvccpb.Event.ty := rfl
@[simp] theorem pbEventC_roC : (pbEventC (GF := GF)).data.roC = eventRoC := rfl
@[simp] theorem pbEventC_size : (pbEventC (GF := GF)).data.size = eventSize := rfl
@[simp] theorem pbEventC_decC (l : Loc) (c : EventC) :
    (pbEventC (GF := GF)).data.decC l c = eventOwnC l c := rfl
@[simp] theorem pbEventC_blank (l : Loc) :
    (pbEventC (GF := GF)).data.blank l = iprop(l ↦ (zero_val mvccpb.Event)) := rfl
theorem pbEventC_ufValid (c : EventC) :
    (pbEventC (GF := GF)).data.ufValid c ↔ eventUfValid c := eventLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with frozen sub-messages is an owned `Event`** (`ownC`'s intro law, as
`putRespOwnC_intro`): a server builds its events so, their `Kv` and `PrevKv` frozen first. -/
theorem eventOwnC_intro (l : Loc) (v : mvccpb.Event) (ok op : Option KvC)
    (du : DFrac) (uf : List w8) (hu : ufWire eventSchema uf) :
    l ↦ v ∗ optKv v.Kv' ok ∗ optKv v.PrevKv' op ∗ v.unknownFields' ↦*{du} uf ⊢
      eventOwnC (GF := GF) l ⟨v.Type', ok, op, uf⟩ := by
  iintro ⟨Hl, Hk, Hp, Hu⟩
  unfold eventOwnC eventOwnP
  iexists v.sizeCache', v.Kv', v.PrevKv', v
  iframe Hl Hk Hp
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
