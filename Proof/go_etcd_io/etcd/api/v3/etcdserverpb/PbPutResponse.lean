/-
**`etcdserverpb.PutResponse` as a protobuf message type at its wire content** (#37 S4.1, 2026-12-03): the
first nested instance (`PutRequest`'s is flat, `PbPutRequest.lean`). Its sub-messages `Header`
(`ResponseHeader`, `PbRespHeader.lean`) and `PrevKv` (`mvccpb.KeyValue`, `mvccpb/PbKeyValue.lean`) are
always **frozen** (`hdrRoC`, `kvRoC`, or nil), in the frozen message and in the owned one alike (s4-design
amendment 1: an owned `PutResponse` owns its own level at `1` and holds frozen sub-levels); the decoder
and `Clone` freeze the sub-messages they build before handing the message out.

- **The carrier** (`PbLevelCells`, `notes/decisions.md`, "raft's `pbMsg` with a size-cache flag"; the
  sketch of `pb37-h-hscar`'s notes): the level's two pointer fields frozen, and the sub-messages' frozen
  objects themselves (`hdrRoC`/`kvRoC`: their visible fields, unknown fields and hidden-field invariants),
  not their freshness witnesses: two carriers agree structurally (`hdrRoC_agree`), so the size a store
  records is the size of the one frozen tree.
- **The witness** `putRespFresh l c`: the level's flag (`pbFresh`) and each present sub-message's
  (`putRespSubFresh`). A cached size call recomputes from the sub-messages' cached sizes, so it is exact
  only under the witness: `PutResponse.PbModelSize.spec` excludes `cached = true` without it (the hscar
  sketch's restriction; a cached call without the witness could store a stale-derived size).
- **Owned** (`putRespOwnP l c sc ph pk`): the struct at `1`, its sub-message pointers `ph`, `pk` (frozen
  sub-messages), its unknown fields at some fraction; `ownC` any cache, `ownCFresh` the cache `cacheStore`
  of the size and the sub-messages' witnesses.
- **Decoded** (`putRespDecSt`): the struct and its sub-messages owned whole (`hdrDecSt`, `kvDecSt`);
  `putRespDecSt_freeze` freezes the sub-messages (an update). The decoded object `decC` (`putRespDecC`) is it.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbKeyValue

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.PutResponse :=
  ⟨etcdserverpb.PutResponse.ty⟩

theorem pbSchemaOf_putResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.PutResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.PutResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-- A frozen `ResponseHeader` at `p`, or nil. -/
def optHdr (p : Loc) : Option HdrC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some h => hdrRoC p h

/-- A frozen `KeyValue` at `p`, or nil. -/
def optKv (p : Loc) : Option KvC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some k => kvRoC p k

instance optHdr_persistent (p : Loc) (o : Option HdrC) : Persistent (optHdr (GF := GF) p o) := by
  cases o <;> unfold optHdr <;> infer_instance

instance optKv_persistent (p : Loc) (o : Option KvC) : Persistent (optKv (GF := GF) p o) := by
  cases o <;> unfold optKv <;> infer_instance

/-- **A `ResponseHeader`'s frozen fields and unknown fields** (its frozen object without the hidden-field
invariant: timeless, what the parent's carrier holds). -/
def hdrFz (p : Loc) (h : HdrC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ hdrCells p h ∗
    ∃ us : GoSlice, p.[etcdserverpb.ResponseHeader, go!"unknownFields"] ↦□ us ∗ us ↦*□ h.uf)

/-- **A `KeyValue`'s frozen fields and unknown fields.** -/
def kvFz (p : Loc) (k : KvC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ kvCells p k ∗
    ∃ us : GoSlice, p.[mvccpb.KeyValue, go!"unknownFields"] ↦□ us ∗ us ↦*□ k.uf)

def optHdrFz (p : Loc) : Option HdrC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some h => hdrFz p h

def optKvFz (p : Loc) : Option KvC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some k => kvFz p k

instance optHdrFz_persistent (p : Loc) (o : Option HdrC) : Persistent (optHdrFz (GF := GF) p o) := by
  cases o <;> unfold optHdrFz <;> try unfold hdrFz
  all_goals infer_instance

instance optKvFz_persistent (p : Loc) (o : Option KvC) : Persistent (optKvFz (GF := GF) p o) := by
  cases o <;> unfold optKvFz <;> try unfold kvFz
  all_goals infer_instance

instance optHdrFz_timeless (p : Loc) (o : Option HdrC) : Timeless (optHdrFz (GF := GF) p o) := by
  cases o <;> unfold optHdrFz <;> try unfold hdrFz hdrCells hdrFields
  all_goals infer_instance

instance optKvFz_timeless (p : Loc) (o : Option KvC) : Timeless (optKvFz (GF := GF) p o) := by
  cases o <;> unfold optKvFz <;> try unfold kvFz kvCells kvFields
  all_goals infer_instance

open Iris.ProofMode in
theorem optHdr_fz (p : Loc) (o : Option HdrC) : optHdr (GF := GF) p o ⊢ optHdrFz p o := by
  cases o <;> simp only [optHdr, optHdrFz]
  · iintro H; iexact H
  · unfold hdrRoC hdrFz pbMsg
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
theorem optKv_fz (p : Loc) (o : Option KvC) : optKv (GF := GF) p o ⊢ optKvFz p o := by
  cases o <;> simp only [optKv, optKvFz]
  · iintro H; iexact H
  · unfold kvRoC kvFz pbMsg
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
theorem optHdrFz_agree (p : Loc) (o1 o2 : Option HdrC) :
    optHdrFz (GF := GF) p o1 ⊢ optHdrFz p o2 -∗ ⌜o1 = o2⌝ := by
  cases o1 <;> cases o2 <;> unfold optHdrFz
  · iintro _ _; ipureintro; rfl
  · unfold hdrFz; iintro %h ⟨%h', -⟩; exact absurd h h'
  · unfold hdrFz; iintro ⟨%h', -⟩ %h; exact absurd h h'
  · rename_i c1 c2
    unfold hdrFz
    iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
    ihave %Ha := hdrCells_agree _ c1 c2 $$ H1 H2
    ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
    subst hu
    ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
    ipureintro
    obtain ⟨a1, a2, a3, a4, a5⟩ := Ha
    rcases c1 with ⟨_, _, _, _, _, _⟩
    rcases c2 with ⟨_, _, _, _, _, _⟩
    simp_all

open Iris.ProofMode in
theorem optKvFz_agree (p : Loc) (o1 o2 : Option KvC) :
    optKvFz (GF := GF) p o1 ⊢ optKvFz p o2 -∗ ⌜o1 = o2⌝ := by
  cases o1 <;> cases o2 <;> unfold optKvFz
  · iintro _ _; ipureintro; rfl
  · unfold kvFz; iintro %h ⟨%h', -⟩; exact absurd h h'
  · unfold kvFz; iintro ⟨%h', -⟩ %h; exact absurd h h'
  · rename_i c1 c2
    unfold kvFz
    iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
    ihave %Ha := kvCells_agree _ c1 c2 $$ H1 H2
    ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
    subst hu
    ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
    ipureintro
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := Ha
    rcases c1 with ⟨_, _, _, _, _, _, _⟩
    rcases c2 with ⟨_, _, _, _, _, _, _⟩
    simp_all

/-- **The level's visible fields frozen, with its sub-messages' frozen fields** (the carrier). -/
def putRespCells (l : Loc) (c : PutRespC) : IProp GF :=
  iprop(∃ ph pk : Loc, l.[etcdserverpb.PutResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.PutResponse, go!"PrevKv"] ↦□ pk ∗ optHdrFz ph c.header ∗ optKvFz pk c.prevKv)

/-- **The level's pointer fields frozen, with its frozen sub-messages.** -/
def putRespSubs (l : Loc) (c : PutRespC) : IProp GF :=
  iprop(∃ ph pk : Loc, l.[etcdserverpb.PutResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.PutResponse, go!"PrevKv"] ↦□ pk ∗ optHdr ph c.header ∗ optKv pk c.prevKv)

instance putRespCells_persistent (l : Loc) (c : PutRespC) : Persistent (putRespCells (GF := GF) l c) := by
  unfold putRespCells; infer_instance

instance putRespSubs_persistent (l : Loc) (c : PutRespC) : Persistent (putRespSubs (GF := GF) l c) := by
  unfold putRespSubs; infer_instance

instance putRespCells_timeless (l : Loc) (c : PutRespC) : Timeless (putRespCells (GF := GF) l c) := by
  unfold putRespCells; infer_instance

open Iris.ProofMode in
theorem putRespCells_agree (l : Loc) (c1 c2 : PutRespC) :
    putRespCells (GF := GF) l c1 ⊢ putRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.prevKv = c2.prevKv⌝ := by
  unfold putRespCells
  iintro ⟨%ph, %pk, H1, H2, Hh, Hk⟩ ⟨%ph', %pk', H1', H2', Hh', Hk'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ H2 H2'
  subst e1 e2
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ihave %a2 := optKvFz_agree _ _ _ $$ Hk Hk'
  ipureintro; exact ⟨a1, a2⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_putResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.PutResponse where
  cells l uf n := iprop(∃ c : PutRespC, putRespCells l c ∗ ⌜c.uf = uf ∧ putRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := putRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold putRespSize
    rw [Ha.1, Ha.2, h1.1, h2.1]

theorem pbCells_putResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.PutResponse l uf n =
      iprop(∃ c : PutRespC, putRespCells l c ∗ ⌜c.uf = uf ∧ putRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*PutResponse` holding exactly `c`.** -/
def putRespRoC (l : Loc) (c : PutRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ putRespSubs l c ∗ pbMsg etcdserverpb.PutResponse l c.uf ∗
    ⌜ufWire putRespSchema c.uf⌝)

instance putRespRoC_persistent (l : Loc) (c : PutRespC) : Persistent (putRespRoC (GF := GF) l c) := by
  unfold putRespRoC; infer_instance

/-- The present sub-messages' size caches fresh, for good. -/
def putRespSubFresh (ph pk : Loc) (c : PutRespC) : IProp GF :=
  iprop((match c.header with | none => True | some h => hdrFresh ph h) ∗
    (match c.prevKv with | none => True | some k => kvFresh pk k))

instance putRespSubFresh_persistent (ph pk : Loc) (c : PutRespC) :
    Persistent (putRespSubFresh (GF := GF) ph pk c) := by
  unfold putRespSubFresh
  rcases c with ⟨_ | _, _ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbPutRespC`'s
`PbCodecOk` witness). -/
def putRespFresh (l : Loc) (c : PutRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.PutResponse l c.uf (putRespSize c) ∗
    ∃ ph pk : Loc, l.[etcdserverpb.PutResponse, go!"Header"] ↦□ ph ∗
      l.[etcdserverpb.PutResponse, go!"PrevKv"] ↦□ pk ∗ putRespSubFresh ph pk c)

instance putRespFresh_persistent (l : Loc) (c : PutRespC) : Persistent (putRespFresh (GF := GF) l c) := by
  unfold putRespFresh; infer_instance

open Iris.ProofMode in
theorem putRespRoC_cells (l : Loc) (c : PutRespC) :
    putRespRoC (GF := GF) l c ⊢ pbCells etcdserverpb.PutResponse l c.uf (putRespSize c) := by
  rw [pbCells_putResp]
  unfold putRespRoC putRespSubs
  iintro ⟨-, ⟨%ph, %pk, #H1, #H2, #Hh, #Hk⟩, -, -⟩
  iexists c
  isplitl
  · unfold putRespCells
    iexists ph, pk
    iframe H1 H2
    isplitl
    · iapply optHdr_fz; iexact Hh
    · iapply optKv_fz; iexact Hk
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*PutResponse` holding `c`**, its cache `sc`, its frozen sub-messages at `ph`, `pk`. -/
def putRespOwnP (l : Loc) (c : PutRespC) (sc : w32) (ph pk : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.PutResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.PrevKv' = pk ∧ v.sizeCache' = sc ∧ ufWire putRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ optKv pk c.prevKv ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*PutResponse` holding `c` (`PbOwned`'s `ownC`). -/
def putRespOwnC (l : Loc) (c : PutRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph pk : Loc), putRespOwnP l c sc ph pk)

/-- An owned `*PutResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def putRespOwnFresh (l : Loc) (c : PutRespC) : IProp GF :=
  iprop(∃ ph pk : Loc, putRespOwnP l c (cacheStore (putRespSize c)) ph pk ∗ putRespSubFresh ph pk c)

/-- Any owned `*PutResponse`. -/
def putRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.PutResponse, l ↦ v)

/-- A `ResponseHeader` being decoded at `p`, or nil. -/
def optHdrDec (p : Loc) : Option HdrC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some h => hdrDecSt p h

/-- A `KeyValue` being decoded at `p`, or nil. -/
def optKvDec (p : Loc) : Option KvC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some k => kvDecSt p k

/-- **A `*PutResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages too. -/
def putRespDecSt (l : Loc) (c : PutRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.PutResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗ optKvDec v.PrevKv' c.prevKv ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem putRespDecSt_freeze (l : Loc) (c : PutRespC) (hu : putRespUfValid c) (E : CoPset) :
    putRespDecSt (GF := GF) l c ⊢ |={E}=> putRespOwnC l c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  unfold putRespDecSt putRespOwnC putRespOwnP
  iintro ⟨%v, Hl, Hh, Hk, HUs, -⟩
  ihave Hh' : |={E}=> optHdr (GF := GF) v.Header' c.header $$ [Hh]
  · cases hh : c.header with
    | none => simp only [optHdrDec, optHdr]; iintro; iexact Hh
    | some h =>
      simp only [optHdrDec, optHdr]
      iapply (hdrDecSt_freeze _ h (hu1 h hh) E)
      iexact Hh
  ihave Hk' : |={E}=> optKv (GF := GF) v.PrevKv' c.prevKv $$ [Hk]
  · cases hk : c.prevKv with
    | none => simp only [optKvDec, optKv]; iintro; iexact Hk
    | some k =>
      simp only [optKvDec, optKv]
      iapply (kvDecSt_freeze _ k (hu2 k hk) E)
      iexact Hk
  imod Hh' with Hh
  imod Hk' with Hk
  imodintro
  iexists v.sizeCache', v.Header', v.PrevKv', v
  iframe Hl Hh Hk
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, hu0⟩
  iexists (DFrac.own 1); iexact HUs

/-- **The decoded `*PutResponse` holding `c`** (`PbModelC`'s `decC`): the struct and its sub-messages owned
whole (`putRespDecSt`: the decoder's and `Clone`'s own allocations), every level's unknown fields valid. An
owned message (`putRespOwnC`) holds its sub-messages frozen; the receiver of a decoded one may keep its
`PrevKv`'s cells (grpc's reply model gives the caller its `Key`, `client.putRespMsgK`). -/
def putRespDecC (l : Loc) (c : PutRespC) : IProp GF :=
  iprop(putRespDecSt l c ∗ ⌜putRespUfValid c⌝)

open Iris.ProofMode in
/-- **The decoded object, its sub-messages frozen, is an owned one** (`PbOwnedOk`'s first law). -/
theorem putRespDecC_own (l : Loc) (c : PutRespC) (E : CoPset) :
    putRespDecC (GF := GF) l c ⊢ |={E}=> putRespOwnC l c := by
  unfold putRespDecC
  iintro ⟨H, %Hu⟩
  iapply (putRespDecSt_freeze l c Hu E)
  iexact H

open Iris.ProofMode in
theorem putRespDecSt_any (l : Loc) (c : PutRespC) : putRespDecSt (GF := GF) l c ⊢ putRespAny l := by
  unfold putRespDecSt putRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a present sub-message of `src` merged into `c`'s
(allocated empty if nil), `src`'s unknown fields appended. -/
def putRespMergeC (c src : PutRespC) : PutRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   match src.prevKv with
    | none => c.prevKv | some sk => some (kvMergeC (c.prevKv.getD kvEmpty) sk),
   c.uf ++ src.uf⟩

theorem putRespMergeC_empty (src : PutRespC) : putRespMergeC putRespEmpty src = src := by
  rcases src with ⟨_ | h, _ | k, u⟩ <;>
    simp [putRespMergeC, putRespEmpty, hdrMergeC_empty, kvMergeC_empty]

/-- **The store of a `PutResponse`** (`Store.lean`): each present sub-message a pointer to its own
store (`hdrTree`, `kvTree`), an absent one nil. The unknown fields are not stored (a program's literal
cannot set them). -/
def putRespTree (m : PutRespC) : VTree :=
  .strct etcdserverpb.PutResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty),
     (go!"PrevKv", go.GoType.PointerType mvccpb.KeyValue.ty)]
    [optHdrTree m.header, optKvTree m.prevKv]

/-- The levels of a `PutResponse`: its own, and each present sub-message's. -/
def putRespLevels (c : PutRespC) : List (FieldSchema × List w8) :=
  (putRespSchema, c.uf) ::
    ((match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)]) ++
      (match c.prevKv with | none => [] | some k => [(kvSchema, k.uf)]))

theorem putRespLevels_valid (c : PutRespC) :
    (∀ p ∈ putRespLevels c, ufWire p.1 p.2) ↔ putRespUfValid c := by
  rcases c with ⟨_ | h, _ | k, u⟩ <;> simp [putRespLevels, putRespUfValid]

open Iris.ProofMode in
theorem putRespRoC_valid (l : Loc) (c : PutRespC) : putRespRoC (GF := GF) l c ⊢ ⌜putRespUfValid c⌝ := by
  unfold putRespRoC putRespSubs
  iintro ⟨-, ⟨%ph, %pk, -, -, Hh, Hk⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ihave %H2 : ⌜∀ k, c.prevKv = some k → ufWire kvSchema k.uf⌝ $$ [Hk]
  · cases hk : c.prevKv with
    | none => ipureintro; intro k e; cases e
    | some k =>
      simp only [optKv]; unfold kvRoC
      icases Hk with ⟨-, -, -, %H⟩
      ipureintro; intro k' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hu, H1, H2⟩

open Iris.ProofMode in
/-- **`PutResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbPutRespM : PbModelC GF where
  ty := etcdserverpb.PutResponse.ty
  M := PutRespC
  ro l m := iprop(∃ c, putRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := putRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.PutResponse))
  dec l m := iprop(∃ c, putRespDecC l c ∗ ⌜id c = m⌝)
  C := PutRespC
  roC := putRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := putRespLevels
  size := putRespSize
  tree := putRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := putRespRoC_valid l c $$ H
    ipureintro
    exact (putRespLevels_valid c).2 Hu
  decC := putRespDecC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`PutResponse`'s encoder**: `putRespEnc`, its `enc_ok` the round trip (a theorem: no axiom). -/
def pbPutRespC : PbTypeC GF where
  data := pbPutRespM
  encd := { enc := putRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨putRespDecodeC_enc c ((putRespLevels_valid c).1 hu) hs, putRespEnc_length c⟩ }

/-- **`PutResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbPutRespO : PbOwned (pbPutRespC (GF := GF)) where
  ownC := putRespOwnC
  ownCFresh := putRespOwnFresh
  anyC := putRespAny

@[simp] theorem pbEncC_pbPutRespC (c : PutRespC) : pbEncC (pbPutRespC (GF := GF)) c = putRespEnc c := rfl
@[simp] theorem pbPutRespC_ty : (pbPutRespC (GF := GF)).data.ty = etcdserverpb.PutResponse.ty := rfl
@[simp] theorem pbPutRespC_roC : (pbPutRespC (GF := GF)).data.roC = putRespRoC := rfl
@[simp] theorem pbPutRespC_size : (pbPutRespC (GF := GF)).data.size = putRespSize := rfl
@[simp] theorem pbPutRespC_decC (l : Loc) (c : PutRespC) :
    (pbPutRespC (GF := GF)).data.decC l c = putRespDecC l c := rfl
@[simp] theorem pbPutRespC_blank (l : Loc) :
    (pbPutRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.PutResponse)) := rfl
theorem pbPutRespC_ufValid (c : PutRespC) :
    (pbPutRespC (GF := GF)).data.ufValid c ↔ putRespUfValid c := putRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with frozen sub-messages is an owned `PutResponse`** (`ownC`'s intro law, as
`putReqOwnC_intro`): a server builds its reply so, its `Header` and `PrevKv` frozen first. -/
theorem putRespOwnC_intro (l : Loc) (v : etcdserverpb.PutResponse) (oh : Option HdrC) (ok : Option KvC)
    (du : DFrac) (uf : List w8) (hu : ufWire putRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ optKv v.PrevKv' ok ∗ v.unknownFields' ↦*{du} uf ⊢
      putRespOwnC (GF := GF) l ⟨oh, ok, uf⟩ := by
  iintro ⟨Hl, Hh, Hk, Hu⟩
  unfold putRespOwnC putRespOwnP
  iexists v.sizeCache', v.Header', v.PrevKv', v
  iframe Hl Hh Hk
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
