/-
**`etcdserverpb.WatchResponse` as a protobuf message type at its wire content** (#37 S4.3 batch G, 2026-12-04;
by the S4.1 recipe: `PbRangeResponse.lean`'s objects with `mvccpb.Event` elements, nested themselves, in place of
`KeyValue`s, and `PbAuthenticateResponse.lean`'s string): its sub-messages `Header` (`ResponseHeader`) and the
elements of `Events` (`mvccpb.Event`, `PbEvent.lean`) are always **frozen** (`hdrRoC`, `eventRoC`), in the frozen
message and in the owned one alike; the decoder and `Clone` freeze the elements they build before handing the
message out. The string `CancelReason` is a plain value; a content **marshals** iff it is valid UTF-8.

- **The carrier**: the level's eight visible fields `↦□`, the slice's element pointers `↦*□`, the present
  `Header`'s frozen fields and each element's (`hdrFz`, `eventFz`: an `Event`'s carrier and unknown fields):
  timeless, and two carriers agree structurally (`eventsFz_agree`).
- **The witness** `watchRespFresh l c`: the level's flag and each sub-message's (`Header`'s if present, every
  element's `eventFresh`, itself its own flag and its sub-messages': `watchRespSubFresh`).
- **Owned** (`watchRespOwnP l c sc ph ss ps`): the struct at `1`, its `Header` pointer `ph`, its slice `ss`
  holding the element pointers `ps` at some fraction (frozen elements), its unknown fields at some fraction.
- **Decoding** (`watchRespDecSt`): the struct, the `Header` and every element owned whole (`hdrDecSt`,
  `eventDecSt`), the slice owned with its capacity (the decoder appends to it).
- **Decoded** (`watchRespDecC`, the `decC`; 2026-12-04): owned as `watchRespOwnP`, but the `Header` owned whole
  (`hdrDecSt`); `PbOwnedOk`'s first law freezes it, `watchRespDecC_split` gives the client the header owned
  (`watchRespHdrOwn`) and the rest frozen (`watchRespRest`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchResponseWire
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbEvent
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSizeGuard

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.WatchResponse :=
  ⟨etcdserverpb.WatchResponse.ty⟩

theorem pbSchemaOf_watchResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.WatchResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.WatchResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

namespace EtcdPb

open models_lab.pbcodec (utf8Valid)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ### Lists of `Event`s -/

/-- **An `Event`'s frozen fields, its sub-messages' frozen fields and its unknown fields** (its frozen object
without the hidden-field invariant: timeless, what the parent's carrier holds). -/
def eventFz (p : Loc) (e : EventC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ eventCells p e ∗
    ∃ us : GoSlice, p.[mvccpb.Event, go!"unknownFields"] ↦□ us ∗ us ↦*□ e.uf)

instance eventFz_persistent (p : Loc) (e : EventC) : Persistent (eventFz (GF := GF) p e) := by
  unfold eventFz; infer_instance

instance eventFz_timeless (p : Loc) (e : EventC) : Timeless (eventFz (GF := GF) p e) := by
  unfold eventFz; infer_instance

open Iris.ProofMode in
theorem eventRoC_fz (p : Loc) (e : EventC) : eventRoC (GF := GF) p e ⊢ eventFz p e := by
  unfold eventRoC eventFz pbMsg eventSubs eventCells
  iintro ⟨%Hp, ⟨%pk, %pp, #H0, #H1, #H2, #Hk, #Hq⟩, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩
  isplitr
  · ipureintro; exact Hp
  isplitr
  · iexists pk, pp
    iframe H0 H1 H2
    isplitl
    · iapply optKv_fz; iexact Hk
    · iapply optKv_fz; iexact Hq
  iexists us
  isplitr
  · iexact HU
  iexact HUs

open Iris.ProofMode in
theorem eventFz_agree (p : Loc) (e1 e2 : EventC) : eventFz (GF := GF) p e1 ⊢ eventFz p e2 -∗ ⌜e1 = e2⌝ := by
  unfold eventFz
  iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
  ihave %Ha := eventCells_agree _ e1 e2 $$ H1 H2
  ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
  subst hu
  ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
  ipureintro
  obtain ⟨a1, a2, a3⟩ := Ha
  rcases e1 with ⟨_, _, _, _⟩
  rcases e2 with ⟨_, _, _, _⟩
  simp_all

open Iris.ProofMode in
/-- Two frozen element lists at the same pointers agree. -/
theorem eventsFz_agree (ps : List Loc) : ∀ es1 es2 : List EventC,
    ([∗list] p;e ∈ ps;es1, eventFz (GF := GF) p e) ⊢ ([∗list] p;e ∈ ps;es2, eventFz p e) -∗ ⌜es1 = es2⌝ := by
  induction ps with
  | nil =>
    intro es1 es2
    iintro H1 H2
    ihave %h1 := BigSepL2.bigSepL2_nil_inv_left $$ H1
    ihave %h2 := BigSepL2.bigSepL2_nil_inv_left $$ H2
    ipureintro; rw [h1, h2]
  | cons p ps ih =>
    intro es1 es2
    iintro H1 H2
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H1 with ⟨%e1, %es1', %h1, H1, H1s⟩
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H2 with ⟨%e2, %es2', %h2, H2, H2s⟩
    ihave %a := eventFz_agree p e1 e2 $$ H1 H2
    ihave %b := ih es1' es2' $$ H1s H2s
    ipureintro; subst h1 h2 a b; rfl

open Iris.ProofMode in
/-- Frozen elements give their frozen fields. -/
theorem eventsRoC_fz (ps : List Loc) (es : List EventC) :
    ([∗list] p;e ∈ ps;es, eventRoC (GF := GF) p e) ⊢ [∗list] p;e ∈ ps;es, eventFz p e := by
  apply BigSepL2.bigSepL2_mono
  intro _ p e _ _
  exact eventRoC_fz p e

open Iris.ProofMode in
/-- Frozen elements' unknown fields, at every level, are valid. -/
theorem eventsRoC_valid (ps : List Loc) : ∀ es : List EventC,
    ([∗list] p;e ∈ ps;es, eventRoC (GF := GF) p e) ⊢ ⌜∀ e ∈ es, eventUfValid e⌝ := by
  induction ps with
  | nil =>
    intro es
    iintro H
    ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H
    ipureintro; subst h; intro e he; cases he
  | cons p ps ih =>
    intro es
    iintro H
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%e, %es', %h, H1, Hs⟩
    ihave %a := ih es' $$ Hs
    ihave %Hu := eventRoC_valid p e $$ H1
    ipureintro; subst h
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · exact Hu
    · exact a e' he'

open Iris.ProofMode in
/-- A decoded `KeyValue` (or nil), frozen (`PbTxnResponse.lean`'s `optKvDec_freeze`, not imported here). -/
theorem watchResp_optKvDec_freeze (p : Loc) (o : Option KvC) (hu : ∀ k, o = some k → ufWire kvSchema k.uf)
    (E : CoPset) : optKvDec (GF := GF) p o ⊢ |={E}=> optKv p o := by
  cases hk : o with
  | none => simp only [optKvDec, optKv]; iintro H; imodintro; iexact H
  | some k =>
    simp only [optKvDec, optKv]
    iapply (kvDecSt_freeze _ k (hu k hk) E)

open Iris.ProofMode in
/-- **A decoded `Event` frozen whole** (its sub-messages, then its own level: `pbMsg_alloc`), as
`PbTxnResponse.lean`'s `putRespDecSt_freezeRo`. -/
theorem eventDecSt_freezeRo (l : Loc) (c : EventC) (hu : eventUfValid c) (E : CoPset) :
    eventDecSt (GF := GF) l c ⊢ |={E}=> eventRoC l c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  unfold eventDecSt eventRoC eventSubs
  iintro ⟨%v, Hl, %Ht, Hk, Hp, HUs, -⟩
  imod (watchResp_optKvDec_freeze v.Kv' c.kv hu1 E) $$ Hk with #Hk
  imod (watchResp_optKvDec_freeze v.PrevKv' c.prevKv hu2 E) $$ Hp with #Hp
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ty, pk, pp, us, sc⟩
  simp only at Ht ⊢
  subst Ht
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Type' with #F0
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Kv with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ PrevKv with #F2
  imod pbMsg_alloc mvccpb.Event l st sc us c.uf E
    (by show ufWire (pbSchemaOf mvccpb.Event.ty) c.uf
        rw [pbSchemaOf_event]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists pk, pp
    iframe F0 F1 F2 Hk Hp
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **Decoded elements frozen** (an update, as `eventDecSt_freezeRo`). -/
theorem eventsDec_freeze (ps : List Loc) (E : CoPset) : ∀ es : List EventC, (∀ e ∈ es, eventUfValid e) →
    ([∗list] p;e ∈ ps;es, eventDecSt (GF := GF) p e) ⊢ |={E}=> [∗list] p;e ∈ ps;es, eventRoC p e := by
  induction ps with
  | nil =>
    intro es _
    iintro H
    ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H
    subst h
    imodintro
    iapply BigSepL2.bigSepL2_nil.2; itrivial
  | cons p ps ih =>
    intro es hu
    iintro H
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%e, %es', %h, H1, Hs⟩
    subst h
    imod (eventDecSt_freezeRo p e (hu e (List.mem_cons_self ..)) E) $$ H1 with H1
    imod (ih es' (fun e' he' => hu e' (List.mem_cons_of_mem _ he'))) $$ Hs with Hs
    imodintro
    iapply BigSepL2.bigSepL2_cons.2
    iframe

/-! ### The carrier -/

/-- **The level's visible fields frozen, with its sub-messages' frozen fields** (the carrier). -/
def watchRespCells (l : Loc) (c : WatchRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.WatchResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.WatchResponse, go!"WatchId"] ↦□ c.watchId ∗
    l.[etcdserverpb.WatchResponse, go!"Created"] ↦□ c.created ∗
    l.[etcdserverpb.WatchResponse, go!"Canceled"] ↦□ c.canceled ∗
    l.[etcdserverpb.WatchResponse, go!"CompactRevision"] ↦□ c.compactRevision ∗
    l.[etcdserverpb.WatchResponse, go!"CancelReason"] ↦□ c.cancelReason ∗
    l.[etcdserverpb.WatchResponse, go!"Fragment"] ↦□ c.fragment ∗
    l.[etcdserverpb.WatchResponse, go!"Events"] ↦□ ss ∗ ss ↦*□ ps ∗
    optHdrFz ph c.header ∗ [∗list] p;e ∈ ps;c.events, eventFz p e)

/-- **The level's visible fields frozen, with its frozen sub-messages.** -/
def watchRespSubs (l : Loc) (c : WatchRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.WatchResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.WatchResponse, go!"WatchId"] ↦□ c.watchId ∗
    l.[etcdserverpb.WatchResponse, go!"Created"] ↦□ c.created ∗
    l.[etcdserverpb.WatchResponse, go!"Canceled"] ↦□ c.canceled ∗
    l.[etcdserverpb.WatchResponse, go!"CompactRevision"] ↦□ c.compactRevision ∗
    l.[etcdserverpb.WatchResponse, go!"CancelReason"] ↦□ c.cancelReason ∗
    l.[etcdserverpb.WatchResponse, go!"Fragment"] ↦□ c.fragment ∗
    l.[etcdserverpb.WatchResponse, go!"Events"] ↦□ ss ∗ ss ↦*□ ps ∗
    optHdr ph c.header ∗ [∗list] p;e ∈ ps;c.events, eventRoC p e)

instance watchRespCells_persistent (l : Loc) (c : WatchRespC) :
    Persistent (watchRespCells (GF := GF) l c) := by
  unfold watchRespCells; infer_instance

instance watchRespSubs_persistent (l : Loc) (c : WatchRespC) :
    Persistent (watchRespSubs (GF := GF) l c) := by
  unfold watchRespSubs; infer_instance

instance watchRespCells_timeless (l : Loc) (c : WatchRespC) :
    Timeless (watchRespCells (GF := GF) l c) := by
  unfold watchRespCells; infer_instance

open Iris.ProofMode in
theorem watchRespCells_agree (l : Loc) (c1 c2 : WatchRespC) :
    watchRespCells (GF := GF) l c1 ⊢ watchRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.watchId = c2.watchId ∧ c1.created = c2.created ∧
        c1.canceled = c2.canceled ∧ c1.compactRevision = c2.compactRevision ∧
        c1.cancelReason = c2.cancelReason ∧ c1.fragment = c2.fragment ∧ c1.events = c2.events⌝ := by
  unfold watchRespCells
  iintro ⟨%ph, %ss, %ps, H1, H2, H3, H4, H5, H6, H7, H8, H9, Hh, Hk⟩
    ⟨%ph', %ss', %ps', H1', H2', H3', H4', H5', H6', H7', H8', H9', Hh', Hk'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ H2 H2'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  ihave %e4 := typedPointsto_agree_wand _ _ _ _ _ $$ H4 H4'
  ihave %e5 := typedPointsto_agree_wand _ _ _ _ _ $$ H5 H5'
  ihave %e6 := typedPointsto_agree_wand _ _ _ _ _ $$ H6 H6'
  ihave %e7 := typedPointsto_agree_wand _ _ _ _ _ $$ H7 H7'
  ihave %e8 := typedPointsto_agree_wand _ _ _ _ _ $$ H8 H8'
  subst e1 e8
  ihave %e9 := ownSlice_agree _ _ _ _ _ $$ H9 H9'
  subst e9
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ihave %a2 := eventsFz_agree _ _ _ $$ Hk Hk'
  ipureintro; exact ⟨a1, e2, e3, e4, e5, e6, e7, a2⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_watchResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.WatchResponse where
  cells l uf n := iprop(∃ c : WatchRespC, watchRespCells l c ∗ ⌜c.uf = uf ∧ watchRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := watchRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := Ha
    unfold watchRespSize
    rw [a1, a2, a3, a4, a5, a6, a7, a8, h1.1, h2.1]

theorem pbCells_watchResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.WatchResponse l uf n =
      iprop(∃ c : WatchRespC, watchRespCells l c ∗ ⌜c.uf = uf ∧ watchRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*WatchResponse` holding exactly `c`.** -/
def watchRespRoC (l : Loc) (c : WatchRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ watchRespSubs l c ∗ pbMsg etcdserverpb.WatchResponse l c.uf ∗
    ⌜ufWire watchRespSchema c.uf⌝)

instance watchRespRoC_persistent (l : Loc) (c : WatchRespC) :
    Persistent (watchRespRoC (GF := GF) l c) := by
  unfold watchRespRoC; infer_instance

/-- The sub-messages' size caches fresh, for good: `Header`'s if present, every element's, each guarded by its own size
(`guardF`). -/
def watchRespSubFresh (ph : Loc) (ps : List Loc) (c : WatchRespC) : IProp GF :=
  iprop((match c.header with | none => True | some h => guardF (hdrSize h) (hdrFresh ph h)) ∗
    [∗list] p;e ∈ ps;c.events, guardF (eventSize e) (eventFresh p e))

instance watchRespSubFresh_persistent (ph : Loc) (ps : List Loc) (c : WatchRespC) :
    Persistent (watchRespSubFresh (GF := GF) ph ps c) := by
  unfold watchRespSubFresh
  rcases c with ⟨_ | _, _, _, _, _, _, _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbWatchRespC`'s
`PbCodecOk` witness). -/
def watchRespFresh (l : Loc) (c : WatchRespC) : IProp GF :=
  iprop(guardF (watchRespSize c) (pbFresh etcdserverpb.WatchResponse l c.uf (watchRespSize c)) ∗
    ∃ (ph : Loc) (ss : GoSlice) (ps : List Loc), l.[etcdserverpb.WatchResponse, go!"Header"] ↦□ ph ∗
      l.[etcdserverpb.WatchResponse, go!"Events"] ↦□ ss ∗ ss ↦*□ ps ∗ watchRespSubFresh ph ps c)

instance watchRespFresh_persistent (l : Loc) (c : WatchRespC) :
    Persistent (watchRespFresh (GF := GF) l c) := by
  unfold watchRespFresh; infer_instance

open Iris.ProofMode in
theorem watchRespRoC_cells (l : Loc) (c : WatchRespC) :
    watchRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.WatchResponse l c.uf (watchRespSize c) := by
  rw [pbCells_watchResp]
  unfold watchRespRoC watchRespSubs
  iintro ⟨-, ⟨%ph, %ss, %ps, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #H9, #Hh, #Hk⟩, -, -⟩
  iexists c
  isplitl
  · unfold watchRespCells
    iexists ph, ss, ps
    iframe H1 H2 H3 H4 H5 H6 H7 H8 H9
    isplitl
    · iapply optHdr_fz; iexact Hh
    · iapply eventsRoC_fz; iexact Hk
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*WatchResponse` holding `c`**, its cache `sc`, its frozen `Header` at `ph`, its slice `ss` of
frozen elements `ps`. -/
def watchRespOwnP (l : Loc) (c : WatchRespC) (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc) :
    IProp GF :=
  iprop(∃ v : etcdserverpb.WatchResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.WatchId' = c.watchId ∧ v.Created' = c.created ∧ v.Canceled' = c.canceled ∧
      v.CompactRevision' = c.compactRevision ∧ v.CancelReason' = c.cancelReason ∧
      v.Fragment' = c.fragment ∧ v.Events' = ss ∧ v.sizeCache' = sc ∧ ufWire watchRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ ds, ss ↦*{ds} ps) ∗ ([∗list] p;e ∈ ps;c.events, eventRoC p e) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*WatchResponse` holding `c` (`PbOwned`'s `ownC`). -/
def watchRespOwnC (l : Loc) (c : WatchRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc), watchRespOwnP l c sc ph ss ps)

/-- An owned `*WatchResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def watchRespOwnFresh (l : Loc) (c : WatchRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
      watchRespOwnP l c (cacheStore (watchRespSize c)) ph ss ps ∗ watchRespSubFresh ph ps c)

/-- **The decoded `*WatchResponse` holding `c`** (`PbModelC`'s `decC`, 2026-12-04): as `watchRespOwnP`, but its
`Header` owned whole (`optHdrDec`: `ResponseHeader`'s owned predicate `hdrDecSt`, the receiver's own allocation) and
its header's unknown fields valid, its `Events` slice owned with its spare capacity (the decoder's own `append`s;
the client appends to it, `watchGRPCStream.run`). `PbOwnedOk`'s first law freezes the header (`watchRespDecC_own`); the client takes
it owned (`watchRespDecC_split`). -/
def watchRespDecC (l : Loc) (c : WatchRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc) (v : etcdserverpb.WatchResponse), l ↦ v ∗
    ⌜v.Header' = ph ∧ v.WatchId' = c.watchId ∧ v.Created' = c.created ∧ v.Canceled' = c.canceled ∧
      v.CompactRevision' = c.compactRevision ∧ v.CancelReason' = c.cancelReason ∧
      v.Fragment' = c.fragment ∧ v.Events' = ss ∧ ufWire watchRespSchema c.uf ∧
      (∀ h, c.header = some h → ufWire respHeaderSchema h.uf)⌝ ∗
    optHdrDec ph c.header ∗ (ss ↦* ps ∗ ownSliceCap Loc ss (DFrac.own 1)) ∗
    ([∗list] p;e ∈ ps;c.events, eventRoC p e) ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

open Iris.ProofMode in
/-- **The decoded object, its header frozen, is an owned one** (`PbOwnedOk`'s first law). -/
theorem watchRespDecC_own (l : Loc) (c : WatchRespC) (E : CoPset) :
    watchRespDecC (GF := GF) l c ⊢ |={E}=> watchRespOwnC l c := by
  unfold watchRespDecC watchRespOwnC watchRespOwnP
  iintro ⟨%ph, %ss, %ps, %v, Hl, %Hv, Hh, ⟨Hps, -⟩, Hes, Hu⟩
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, hu0, hu1⟩ := Hv
  ihave Hh' : |={E}=> optHdr (GF := GF) ph c.header $$ [Hh]
  · cases hh : c.header with
    | none => simp only [optHdrDec, optHdr]; iintro; iexact Hh
    | some h =>
      simp only [optHdrDec, optHdr]
      iapply (hdrDecSt_freeze _ h (hu1 h hh) E)
      iexact Hh
  imod Hh' with Hh
  imodintro
  iexists v.sizeCache', ph, ss, ps, v
  iframe Hl Hh Hes
  isplitr
  · ipureintro
    exact ⟨d0, d1, d2, d3, d4, d5, d6, d7, rfl, hu0⟩
  isplitl [Hps]
  · iexists (DFrac.own 1); iexact Hps
  iexact Hu

/-- Any owned `*WatchResponse`. -/
def watchRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.WatchResponse, l ↦ v)

/-- **A `*WatchResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages and its
slice owned. -/
def watchRespDecSt (l : Loc) (c : WatchRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.WatchResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    ⌜v.WatchId' = c.watchId ∧ v.Created' = c.created ∧ v.Canceled' = c.canceled ∧
      v.CompactRevision' = c.compactRevision ∧ v.CancelReason' = c.cancelReason ∧
      v.Fragment' = c.fragment⌝ ∗
    (∃ ps : List Loc, v.Events' ↦* ps ∗ ownSliceCap Loc v.Events' (DFrac.own 1) ∗
      [∗list] p;e ∈ ps;c.events, eventDecSt p e) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its events frozen**: the decoded object (its header still owned). -/
theorem watchRespDecSt_dec (l : Loc) (c : WatchRespC) (hu : watchRespUfValid c) (E : CoPset) :
    watchRespDecSt (GF := GF) l c ⊢ |={E}=> watchRespDecC l c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  unfold watchRespDecSt watchRespDecC
  iintro ⟨%v, Hl, Hh, %Hd, ⟨%ps, Hps, Hcap, Hes⟩, HUs, -⟩
  imod (eventsDec_freeze ps E c.events hu2) $$ Hes with Hes
  imodintro
  iexists v.Header', v.Events', ps, v
  iframe Hl Hh Hes
  isplitr
  · ipureintro
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := Hd
    exact ⟨rfl, d1, d2, d3, d4, d5, d6, rfl, hu0, hu1⟩
  isplitl [Hps Hcap]
  · iframe Hps Hcap
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem watchRespDecSt_freeze (l : Loc) (c : WatchRespC) (hu : watchRespUfValid c) (E : CoPset) :
    watchRespDecSt (GF := GF) l c ⊢ |={E}=> watchRespOwnC l c := by
  iintro H
  imod (watchRespDecSt_dec l c hu E) $$ H with H
  iapply (watchRespDecC_own l c E)
  iexact H

open Iris.ProofMode in
theorem watchRespDecSt_any (l : Loc) (c : WatchRespC) :
    watchRespDecSt (GF := GF) l c ⊢ watchRespAny l := by
  unfold watchRespDecSt watchRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **The store of a `WatchResponse`** (`Store.lean`): the present `Header` a pointer to its store, the scalars,
the string, each element a pointer to its store. The unknown fields are not stored. -/
def watchRespTree (m : WatchRespC) : VTree :=
  .strct etcdserverpb.WatchResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty), (go!"WatchId", go.int64),
     (go!"Created", go.bool), (go!"Canceled", go.bool), (go!"CompactRevision", go.int64),
     (go!"CancelReason", go.string), (go!"Fragment", go.bool),
     (go!"Events", go.GoType.SliceType (go.GoType.PointerType mvccpb.Event.ty))]
    [optHdrTree m.header, .leaf #m.watchId, .leaf #m.created, .leaf #m.canceled,
     .leaf #m.compactRevision, .leaf #m.cancelReason, .leaf #m.fragment,
     sliceTree (go.GoType.PointerType mvccpb.Event.ty) (m.events.map fun e => .ptr mvccpb.Event.ty (eventTree e))]

/-- The levels of a `WatchResponse`: its own, its `Header`'s if present, each element's (an `Event`'s own and its
sub-messages'). -/
def watchRespLevels (c : WatchRespC) : List (FieldSchema × List w8) :=
  (watchRespSchema, c.uf) ::
    ((match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)]) ++
      c.events.flatMap eventLevels)

theorem watchRespLevels_valid (c : WatchRespC) :
    (∀ p ∈ watchRespLevels c, ufWire p.1 p.2) ↔ watchRespUfValid c := by
  have he : (∀ p ∈ c.events.flatMap eventLevels, ufWire p.1 p.2) ↔ ∀ e ∈ c.events, eventUfValid e := by
    simp only [List.mem_flatMap]
    constructor
    · intro h e hm; exact (eventLevels_valid e).1 (fun p hp => h p ⟨e, hm, hp⟩)
    · rintro h p ⟨e, hm, hp⟩; exact (eventLevels_valid e).2 (h e hm) p hp
  unfold watchRespLevels watchRespUfValid
  rw [List.forall_mem_cons, List.forall_mem_append, he]
  cases c.header <;> simp

open Iris.ProofMode in
theorem watchRespRoC_valid (l : Loc) (c : WatchRespC) :
    watchRespRoC (GF := GF) l c ⊢ ⌜watchRespUfValid c⌝ := by
  unfold watchRespRoC watchRespSubs
  iintro ⟨-, ⟨%ph, %ss, %ps, -, -, -, -, -, -, -, -, -, Hh, Hk⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ihave %H2 := eventsRoC_valid ps c.events $$ Hk
  ipureintro; exact ⟨Hu, H1, H2⟩

open Iris.ProofMode in
/-- **`WatchResponse` at its wire content: the data** (no axiom). Its model is its content; it marshals iff
its string is valid UTF-8. -/
def pbWatchRespM : PbModelC GF where
  ty := etcdserverpb.WatchResponse.ty
  M := WatchRespC
  ro l m := iprop(∃ c, watchRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := utf8Valid m.cancelReason = true
  wire m bs := watchRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.WatchResponse))
  dec l m := iprop(∃ c, watchRespDecC l c ∗ ⌜id c = m⌝)
  C := WatchRespC
  roC := watchRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := watchRespLevels
  size := watchRespSize
  tree := watchRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := watchRespRoC_valid l c $$ H
    ipureintro
    exact (watchRespLevels_valid c).2 Hu
  decC := watchRespDecC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`WatchResponse`'s encoder**: `watchRespEnc`, its `enc_ok` the round trip (a theorem: no axiom), for a
content that marshals. -/
def pbWatchRespC : PbTypeC GF where
  data := pbWatchRespM
  encd := { enc := watchRespEnc
            enc_ok := fun c hm hu hs =>
              ⟨watchRespDecodeC_enc c ((watchRespLevels_valid c).1 hu) hm hs, watchRespEnc_length c⟩ }

/-- **`WatchResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbWatchRespO : PbOwned (pbWatchRespC (GF := GF)) where
  ownC := watchRespOwnC
  ownCFresh := watchRespOwnFresh
  anyC := watchRespAny

@[simp] theorem pbEncC_pbWatchRespC (c : WatchRespC) :
    pbEncC (pbWatchRespC (GF := GF)) c = watchRespEnc c := rfl
@[simp] theorem pbWatchRespC_ty :
    (pbWatchRespC (GF := GF)).data.ty = etcdserverpb.WatchResponse.ty := rfl
@[simp] theorem pbWatchRespC_roC : (pbWatchRespC (GF := GF)).data.roC = watchRespRoC := rfl
@[simp] theorem pbWatchRespC_size : (pbWatchRespC (GF := GF)).data.size = watchRespSize := rfl
@[simp] theorem pbWatchRespC_decC (l : Loc) (c : WatchRespC) :
    (pbWatchRespC (GF := GF)).data.decC l c = watchRespDecC l c := rfl
@[simp] theorem pbWatchRespC_blank (l : Loc) :
    (pbWatchRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.WatchResponse)) := rfl
theorem pbWatchRespC_ufValid (c : WatchRespC) :
    (pbWatchRespC (GF := GF)).data.ufValid c ↔ watchRespUfValid c := watchRespLevels_valid c
theorem pbWatchRespC_marshals (c : WatchRespC) :
    (pbWatchRespC (GF := GF)).data.marshals ((pbWatchRespC (GF := GF)).data.modelOf c) ↔
      utf8Valid c.cancelReason = true := .rfl

open Iris.ProofMode in
/-- **A struct literal with frozen sub-messages is an owned `WatchResponse`** (`ownC`'s intro law, as
`putRespOwnC_intro`): a server builds its responses so, its `Header` and its events frozen first. -/
theorem watchRespOwnC_intro (l : Loc) (v : etcdserverpb.WatchResponse) (oh : Option HdrC)
    (ps : List Loc) (es : List EventC) (ds du : DFrac) (uf : List w8) (hu : ufWire watchRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.Events' ↦*{ds} ps ∗ ([∗list] p;e ∈ ps;es, eventRoC p e) ∗
      v.unknownFields' ↦*{du} uf ⊢
      watchRespOwnC (GF := GF) l
        ⟨oh, v.WatchId', v.Created', v.Canceled', v.CompactRevision', v.CancelReason', v.Fragment', es, uf⟩ := by
  iintro ⟨Hl, Hh, Hps, Hes, Hu⟩
  unfold watchRespOwnC watchRespOwnP
  iexists v.sizeCache', v.Header', v.Events', ps, v
  iframe Hl Hh Hes
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hu⟩
  isplitl [Hps]
  · iexists ds; iexact Hps
  iexists du; iexact Hu

/-- **The decoded reply's header** (`watchRespDecC_split`): the field read-only, the header owned whole
(`ResponseHeader`'s owned predicate `hdrDecSt`, through `optHdrDec`), or nil. -/
def watchRespHdrOwn (l : Loc) (c : WatchRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.WatchResponse, go!"Header"] ↦□ ph ∗ optHdrDec ph c.header)

/-- **The rest of the decoded reply, frozen** (`watchRespDecC_split`): not `null`, its six scalar fields, its
`Events` slice and the frozen events (mvccpb's own `eventRoC`). -/
def watchRespRest (l : Loc) (c : WatchRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ l.[etcdserverpb.WatchResponse, go!"WatchId"] ↦□ c.watchId ∗
    l.[etcdserverpb.WatchResponse, go!"Created"] ↦□ c.created ∗
    l.[etcdserverpb.WatchResponse, go!"Canceled"] ↦□ c.canceled ∗
    l.[etcdserverpb.WatchResponse, go!"CompactRevision"] ↦□ c.compactRevision ∗
    l.[etcdserverpb.WatchResponse, go!"CancelReason"] ↦□ c.cancelReason ∗
    l.[etcdserverpb.WatchResponse, go!"Fragment"] ↦□ c.fragment ∗
    ∃ (ss : GoSlice) (ps : List Loc), l.[etcdserverpb.WatchResponse, go!"Events"] ↦□ ss ∗ ss ↦*□ ps ∗
      [∗list] p;e ∈ ps;c.events, eventRoC p e)

instance watchRespRest_persistent (l : Loc) (c : WatchRespC) :
    Persistent (watchRespRest (GF := GF) l c) := by
  unfold watchRespRest; infer_instance

open Iris.ProofMode in
/-- **The decoded reply splits into its frozen rest and its owned header** (#81's ask: the client's `Recv()` takes
the header owned). The struct's visible fields are persisted; its unknown fields and size cache are dropped (the
client calls no protobuf method on it). -/
theorem watchRespDecC_split (l : Loc) (c : WatchRespC) (E : CoPset) :
    (pbWatchRespC (GF := GF)).data.decC l c ⊢ |={E}=> watchRespRest l c ∗ watchRespHdrOwn l c := by
  rw [pbWatchRespC_decC]
  unfold watchRespDecC watchRespRest watchRespHdrOwn
  iintro ⟨%ph, %ss, %ps, %v, Hl, %Hv, Hh, ⟨Hps, -⟩, #Hes, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph', wi, cr, ca, cv, cn, fr, ss', us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -⟩ := Hv
  subst h1 h2 h3 h4 h5 h6 h7 h8
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ WatchId with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Created with #F3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Canceled with #F4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ CompactRevision with #F5
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ CancelReason with #F6
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Fragment with #F7
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Events with #F8
  imod ownSlice_persist _ _ _ $$ Hps with #Hps
  imodintro
  isplitr
  · isplitr
    · ipureintro; exact Hl0
    iframe F2 F3 F4 F5 F6 F7
    iexists _, ps
    iframe F8 Hps Hes
  · iexists _
    iframe F1 Hh

end defs2

end EtcdPb
end EtcdGrove
end Perennial
