/-
**`leasepb.LeaseInternalResponse` as a protobuf message type at its wire content** (#37 S4.3 batch F, 2026-12-04;
by the S4.1 recipe, from `PbPutResponse.lean` with its `PrevKv` removed): a nested instance with one
sub-message, `LeaseTimeToLiveResponse` (`etcdserverpb.LeaseTimeToLiveResponse`, `PbLeaseTimeToLiveResponse.lean`), always **frozen** (`leaseTTLRespRoC`, or nil), in
the frozen message and in the owned one alike; the decoder and `Clone` freeze it before handing the
message out. The carrier, witness, owned and decoded objects are `PutResponse`'s with one sub-message;
`optTtlResp`, `ttlRespFz`, `optTtlRespFz`, `optTtlRespDec`, `ttlRespDecSt_freeze` (as `PbPutResponse.lean`'s and
`PbRespHeader.lean`'s for `ResponseHeader`) are written below for `LeaseTimeToLiveResponse`.
The sub-message is itself nested (its `Header`, its frozen keys): its frozen fields in the carrier are its own
carrier `leaseTTLRespCells` (`ttlRespFz`), its witness `leaseTTLRespFresh` carries its `Header`'s, its unknown
fields are valid at every level (`leaseTTLRespUfValid`, the levels `leaseTTLRespLevels`), and freezing it
(`ttlRespDecSt_freeze`) freezes its `Header` and persists its fields and its slice of keys.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponse
public import GeneratedProof.go_etcd_io.etcd.server.v3.lease.leasepb

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.lease

instance [GooseExts] [GoGlobalContext] : PbGoType leasepb.LeaseInternalResponse :=
  ⟨leasepb.LeaseInternalResponse.ty⟩

theorem pbSchemaOf_leaseIntResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf leasepb.LeaseInternalResponse.ty = [] := by
  unfold pbSchemaOf leasepb.LeaseInternalResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

theorem pbSchemaOf_leaseTTLResp' [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.LeaseTimeToLiveResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.LeaseTimeToLiveResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-! ### `LeaseTimeToLiveResponse` as a sub-message (as `ResponseHeader`'s `optHdr*`) -/

/-- A frozen `LeaseTimeToLiveResponse` at `p`, or nil. -/
def optTtlResp (p : Loc) : Option LeaseTTLRespC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some o => leaseTTLRespRoC p o

instance optTtlResp_persistent (p : Loc) (o : Option LeaseTTLRespC) : Persistent (optTtlResp (GF := GF) p o) := by
  cases o <;> unfold optTtlResp <;> infer_instance

/-- **Its frozen fields and unknown fields** (its frozen object without the hidden-field invariant: its
carrier, `leaseTTLRespCells`, timeless: what the parent's carrier holds). -/
def ttlRespFz (p : Loc) (o : LeaseTTLRespC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ leaseTTLRespCells p o ∗
    ∃ us : GoSlice, p.[etcdserverpb.LeaseTimeToLiveResponse, go!"unknownFields"] ↦□ us ∗ us ↦*□ o.uf)

def optTtlRespFz (p : Loc) : Option LeaseTTLRespC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some o => ttlRespFz p o

instance optTtlRespFz_persistent (p : Loc) (o : Option LeaseTTLRespC) : Persistent (optTtlRespFz (GF := GF) p o) := by
  cases o <;> unfold optTtlRespFz <;> try unfold ttlRespFz
  all_goals infer_instance

instance optTtlRespFz_timeless (p : Loc) (o : Option LeaseTTLRespC) : Timeless (optTtlRespFz (GF := GF) p o) := by
  cases o <;> unfold optTtlRespFz <;> try unfold ttlRespFz
  all_goals infer_instance

open Iris.ProofMode in
theorem optTtlResp_fz (p : Loc) (o : Option LeaseTTLRespC) : optTtlResp (GF := GF) p o ⊢ optTtlRespFz p o := by
  cases o <;> simp only [optTtlResp, optTtlRespFz]
  · iintro H; iexact H
  · unfold leaseTTLRespRoC ttlRespFz pbMsg leaseTTLRespSubs
    iintro ⟨%Hp, ⟨%ph, %ks, %ss, #H1, #H2, #H3, #H4, #H5, #H6, #Hk, #Hh⟩, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩
    isplitr
    · ipureintro; exact Hp
    isplitr
    · unfold leaseTTLRespCells
      iexists ph, ks, ss
      iframe H1 H2 H3 H4 H5 H6 Hk
      iapply optHdr_fz; iexact Hh
    iexists us
    isplitr
    · iexact HU
    iexact HUs

open Iris.ProofMode in
theorem optTtlRespFz_agree (p : Loc) (o1 o2 : Option LeaseTTLRespC) :
    optTtlRespFz (GF := GF) p o1 ⊢ optTtlRespFz p o2 -∗ ⌜o1 = o2⌝ := by
  cases o1 <;> cases o2 <;> unfold optTtlRespFz
  · iintro _ _; ipureintro; rfl
  · unfold ttlRespFz; iintro %h ⟨%h', -⟩; exact absurd h h'
  · unfold ttlRespFz; iintro ⟨%h', -⟩ %h; exact absurd h h'
  · rename_i c1 c2
    unfold ttlRespFz
    iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
    ihave %Ha := leaseTTLRespCells_agree _ c1 c2 $$ H1 H2
    ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
    subst hu
    ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
    ipureintro
    rcases c1 with ⟨_, _, _, _, _, _⟩
    rcases c2 with ⟨_, _, _, _, _, _⟩
    simp_all

/-- A `LeaseTimeToLiveResponse` being decoded at `p`, or nil. -/
def optTtlRespDec (p : Loc) : Option LeaseTTLRespC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some o => leaseTTLRespDecSt p o

open Iris.ProofMode in
/-- **A decoded `LeaseTimeToLiveResponse`, frozen** (its unknown fields valid at every level): its `Header`
frozen (`hdrDecSt_freeze`), its fields and its slice of keys persisted (the keys are frozen already), its
hidden fields' invariant allocated. -/
theorem ttlRespDecSt_freeze (l : Loc) (c : LeaseTTLRespC) (hu : leaseTTLRespUfValid c) (E : CoPset) :
    leaseTTLRespDecSt (GF := GF) l c ⊢ |={E}=> leaseTTLRespRoC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold leaseTTLRespDecSt leaseTTLRespRoC leaseTTLRespSubs
  iintro ⟨%v, Hl, Hh, %Hd, ⟨%ss, Hss, -, #Hks⟩, HUs, -⟩
  ihave Hh' : |={E}=> optHdr (GF := GF) v.Header' c.header $$ [Hh]
  · cases hh : c.header with
    | none => simp only [optHdrDec, optHdr]; iintro; iexact Hh
    | some h =>
      simp only [optHdrDec, optHdr]
      iapply (hdrDecSt_freeze _ h (hu1 h hh) E)
      iexact Hh
  imod Hh' with #Hh
  imod ownSlice_persist $$ Hss with #Hss
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, a1, a2, a3, a4, a5, us, sc⟩
  obtain ⟨h2, h3, h4⟩ := Hd
  simp only at h2 h3 h4 ⊢
  subst h2 h3 h4
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ID with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ TTL with #H3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ GrantedTTL with #H4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Keys with #H5
  imod pbMsg_alloc etcdserverpb.LeaseTimeToLiveResponse l st sc us c.uf E
    (by show ufWire (pbSchemaOf etcdserverpb.LeaseTimeToLiveResponse.ty) c.uf
        rw [pbSchemaOf_leaseTTLResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists a1, a5, ss
    iframe H1 H2 H3 H4 H5 Hss Hks Hh
  isplitr
  · iexact Hpb
  ipureintro; exact hu0

/-- An optional `LeaseTimeToLiveResponse` field's store: a pointer to the sub-message's store, or nil. -/
def optTtlRespTree : Option LeaseTTLRespC → VTree
  | none => .leaf #(null : Loc)
  | some o => .ptr etcdserverpb.LeaseTimeToLiveResponse.ty (leaseTTLRespTreeC o)

/-- **The level's visible fields frozen, with its sub-messages' frozen fields** (the carrier). -/
def leaseIntRespCells (l : Loc) (c : LeaseIntRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[leasepb.LeaseInternalResponse, go!"LeaseTimeToLiveResponse"] ↦□ ph ∗ optTtlRespFz ph c.ttlResp)

/-- **The level's pointer fields frozen, with its frozen sub-messages.** -/
def leaseIntRespSubs (l : Loc) (c : LeaseIntRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[leasepb.LeaseInternalResponse, go!"LeaseTimeToLiveResponse"] ↦□ ph ∗ optTtlResp ph c.ttlResp)

instance leaseIntRespCells_persistent (l : Loc) (c : LeaseIntRespC) : Persistent (leaseIntRespCells (GF := GF) l c) := by
  unfold leaseIntRespCells; infer_instance

instance leaseIntRespSubs_persistent (l : Loc) (c : LeaseIntRespC) : Persistent (leaseIntRespSubs (GF := GF) l c) := by
  unfold leaseIntRespSubs; infer_instance

instance leaseIntRespCells_timeless (l : Loc) (c : LeaseIntRespC) : Timeless (leaseIntRespCells (GF := GF) l c) := by
  unfold leaseIntRespCells; infer_instance

open Iris.ProofMode in
theorem leaseIntRespCells_agree (l : Loc) (c1 c2 : LeaseIntRespC) :
    leaseIntRespCells (GF := GF) l c1 ⊢ leaseIntRespCells l c2 -∗
      ⌜c1.ttlResp = c2.ttlResp⌝ := by
  unfold leaseIntRespCells
  iintro ⟨%ph, H1, Hh⟩ ⟨%ph', H1', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  subst e1
  ihave %a1 := optTtlRespFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact a1

end defs

open Iris.ProofMode in
instance pbLevelCells_leaseIntResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF leasepb.LeaseInternalResponse where
  cells l uf n := iprop(∃ c : LeaseIntRespC, leaseIntRespCells l c ∗ ⌜c.uf = uf ∧ leaseIntRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := leaseIntRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold leaseIntRespSize
    rw [Ha, h1.1, h2.1]

theorem pbCells_leaseIntResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) leasepb.LeaseInternalResponse l uf n =
      iprop(∃ c : LeaseIntRespC, leaseIntRespCells l c ∗ ⌜c.uf = uf ∧ leaseIntRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*LeaseInternalResponse` holding exactly `c`.** -/
def leaseIntRespRoC (l : Loc) (c : LeaseIntRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ leaseIntRespSubs l c ∗ pbMsg leasepb.LeaseInternalResponse l c.uf ∗
    ⌜ufWire leaseInternalRespSchema c.uf⌝)

instance leaseIntRespRoC_persistent (l : Loc) (c : LeaseIntRespC) : Persistent (leaseIntRespRoC (GF := GF) l c) := by
  unfold leaseIntRespRoC; infer_instance

/-- The present sub-messages' size caches fresh, for good. -/
def leaseIntRespSubFresh (ph : Loc) (c : LeaseIntRespC) : IProp GF :=
  match c.ttlResp with | none => iprop(True) | some h => leaseTTLRespFresh ph h

instance leaseIntRespSubFresh_persistent (ph : Loc) (c : LeaseIntRespC) :
    Persistent (leaseIntRespSubFresh (GF := GF) ph c) := by
  unfold leaseIntRespSubFresh
  rcases c with ⟨_ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbLeaseIntRespC`'s
`PbCodecOk` witness). -/
def leaseIntRespFresh (l : Loc) (c : LeaseIntRespC) : IProp GF :=
  iprop(pbFresh leasepb.LeaseInternalResponse l c.uf (leaseIntRespSize c) ∗
    ∃ ph : Loc, l.[leasepb.LeaseInternalResponse, go!"LeaseTimeToLiveResponse"] ↦□ ph ∗ leaseIntRespSubFresh ph c)

instance leaseIntRespFresh_persistent (l : Loc) (c : LeaseIntRespC) : Persistent (leaseIntRespFresh (GF := GF) l c) := by
  unfold leaseIntRespFresh; infer_instance

open Iris.ProofMode in
theorem leaseIntRespRoC_cells (l : Loc) (c : LeaseIntRespC) :
    leaseIntRespRoC (GF := GF) l c ⊢ pbCells leasepb.LeaseInternalResponse l c.uf (leaseIntRespSize c) := by
  rw [pbCells_leaseIntResp]
  unfold leaseIntRespRoC leaseIntRespSubs
  iintro ⟨-, ⟨%ph, #H1, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold leaseIntRespCells
    iexists ph
    iframe H1
    iapply optTtlResp_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*LeaseInternalResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def leaseIntRespOwnP (l : Loc) (c : LeaseIntRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : leasepb.LeaseInternalResponse, l ↦ v ∗
    ⌜v.LeaseTimeToLiveResponse' = ph ∧ v.sizeCache' = sc ∧ ufWire leaseInternalRespSchema c.uf⌝ ∗
    optTtlResp ph c.ttlResp ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*LeaseInternalResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def leaseIntRespOwnC (l : Loc) (c : LeaseIntRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), leaseIntRespOwnP l c sc ph)

/-- An owned `*LeaseInternalResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def leaseIntRespOwnFresh (l : Loc) (c : LeaseIntRespC) : IProp GF :=
  iprop(∃ ph : Loc, leaseIntRespOwnP l c (cacheStore (leaseIntRespSize c)) ph ∗ leaseIntRespSubFresh ph c)

/-- Any owned `*LeaseInternalResponse`. -/
def leaseIntRespAny (l : Loc) : IProp GF := iprop(∃ v : leasepb.LeaseInternalResponse, l ↦ v)

/-- **A `*LeaseInternalResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages too. -/
def leaseIntRespDecSt (l : Loc) (c : LeaseIntRespC) : IProp GF :=
  iprop(∃ v : leasepb.LeaseInternalResponse,
    l ↦ v ∗ optTtlRespDec v.LeaseTimeToLiveResponse' c.ttlResp ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem leaseIntRespDecSt_freeze (l : Loc) (c : LeaseIntRespC) (hu : leaseIntRespUfValid c) (E : CoPset) :
    leaseIntRespDecSt (GF := GF) l c ⊢ |={E}=> leaseIntRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold leaseIntRespDecSt leaseIntRespOwnC leaseIntRespOwnP
  iintro ⟨%v, Hl, Hh, HUs, -⟩
  ihave Hh' : |={E}=> optTtlResp (GF := GF) v.LeaseTimeToLiveResponse' c.ttlResp $$ [Hh]
  · cases hh : c.ttlResp with
    | none => simp only [optTtlRespDec, optTtlResp]; iintro; iexact Hh
    | some h =>
      simp only [optTtlRespDec, optTtlResp]
      iapply (ttlRespDecSt_freeze _ h (hu1 h hh) E)
      iexact Hh
  imod Hh' with Hh
  imodintro
  iexists v.sizeCache', v.LeaseTimeToLiveResponse', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu0⟩
  iexists (DFrac.own 1); iexact HUs

/-- **A decoded `*LeaseInternalResponse`** (`decC`; 2026-12-28): the decoder's state, its sub-messages still owned
(`EtcdServer.leaseTimeToLive` hands the decoded `LeaseTimeToLiveResponse` on, whose header the gRPC handler fills),
with its unknown fields valid at every level (what freezing it needs, `leaseIntRespDecC_own`). -/
def leaseIntRespDecC (l : Loc) (c : LeaseIntRespC) : IProp GF :=
  iprop(⌜leaseIntRespUfValid c⌝ ∗ leaseIntRespDecSt l c)

open Iris.ProofMode in
/-- **The decoded message, frozen into the owned object** (`PbOwnedOk`'s first law). -/
theorem leaseIntRespDecC_own (l : Loc) (c : LeaseIntRespC) (E : CoPset) :
    leaseIntRespDecC (GF := GF) l c ⊢ |={E}=> leaseIntRespOwnC l c := by
  unfold leaseIntRespDecC
  iintro ⟨%hu, H⟩
  iapply (leaseIntRespDecSt_freeze l c hu E)
  iexact H

open Iris.ProofMode in
theorem leaseIntRespDecSt_any (l : Loc) (c : LeaseIntRespC) : leaseIntRespDecSt (GF := GF) l c ⊢ leaseIntRespAny l := by
  unfold leaseIntRespDecSt leaseIntRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a present sub-message of `src` merged into `c`'s
(allocated empty if nil), `src`'s unknown fields appended. -/
def leaseIntRespMergeC (c src : LeaseIntRespC) : LeaseIntRespC :=
  ⟨match src.ttlResp with
    | none => c.ttlResp | some sh => some (leaseTTLRespMergeC (c.ttlResp.getD leaseTTLRespEmpty) sh),
   c.uf ++ src.uf⟩

theorem leaseIntRespMergeC_empty (src : LeaseIntRespC) : leaseIntRespMergeC leaseIntRespEmpty src = src := by
  rcases src with ⟨_ | h, u⟩ <;>
    simp [leaseIntRespMergeC, leaseIntRespEmpty, leaseTTLRespMergeC_empty]

/-- **The store of a `LeaseInternalResponse`** (`Store.lean`): each present sub-message a pointer to its own
store (`leaseTTLRespTree`), an absent one nil. The unknown fields are not stored (a program's literal
cannot set them). -/
def leaseIntRespTree (m : LeaseIntRespC) : VTree :=
  .strct leasepb.LeaseInternalResponse.ty
    [(go!"LeaseTimeToLiveResponse", go.GoType.PointerType etcdserverpb.LeaseTimeToLiveResponse.ty)]
    [optTtlRespTree m.ttlResp]

/-- The levels of a `LeaseInternalResponse`: its own, and each present sub-message's. -/
def leaseIntRespLevels (c : LeaseIntRespC) : List (FieldSchema × List w8) :=
  (leaseInternalRespSchema, c.uf) ::
    (match c.ttlResp with | none => [] | some h => leaseTTLRespLevels h)

theorem leaseIntRespLevels_valid (c : LeaseIntRespC) :
    (∀ p ∈ leaseIntRespLevels c, ufWire p.1 p.2) ↔ leaseIntRespUfValid c := by
  rcases c with ⟨_ | h, u⟩
  · simp [leaseIntRespLevels, leaseIntRespUfValid]
  · have := leaseTTLRespLevels_valid h
    simp only [leaseIntRespLevels, leaseIntRespUfValid, List.forall_mem_cons, Option.some.injEq,
      forall_eq'] at this ⊢
    rw [this]

open Iris.ProofMode in
theorem leaseIntRespRoC_valid (l : Loc) (c : LeaseIntRespC) : leaseIntRespRoC (GF := GF) l c ⊢ ⌜leaseIntRespUfValid c⌝ := by
  unfold leaseIntRespRoC leaseIntRespSubs
  iintro ⟨-, ⟨%ph, -, Hh⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ h, c.ttlResp = some h → leaseTTLRespUfValid h⌝ $$ [Hh]
  · cases hh : c.ttlResp with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optTtlResp]
      ihave %H := leaseTTLRespRoC_valid _ _ $$ Hh
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hu, H1⟩

open Iris.ProofMode in
/-- **`LeaseInternalResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbLeaseIntRespM : PbModelC GF where
  ty := leasepb.LeaseInternalResponse.ty
  M := LeaseIntRespC
  ro l m := iprop(∃ c, leaseIntRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := leaseIntRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val leasepb.LeaseInternalResponse))
  dec l m := iprop(∃ c, leaseIntRespDecC l c ∗ ⌜id c = m⌝)
  C := LeaseIntRespC
  roC := leaseIntRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := leaseIntRespLevels
  size := leaseIntRespSize
  tree := leaseIntRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := leaseIntRespRoC_valid l c $$ H
    ipureintro
    exact (leaseIntRespLevels_valid c).2 Hu
  decC := leaseIntRespDecC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`LeaseInternalResponse`'s encoder**: `leaseIntRespEnc`, its `enc_ok` the round trip (a theorem: no axiom). -/
def pbLeaseIntRespC : PbTypeC GF where
  data := pbLeaseIntRespM
  encd := { enc := leaseIntRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨leaseIntRespDecodeC_enc c ((leaseIntRespLevels_valid c).1 hu) hs, leaseIntRespEnc_length c⟩ }

/-- **`LeaseInternalResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbLeaseIntRespO : PbOwned (pbLeaseIntRespC (GF := GF)) where
  ownC := leaseIntRespOwnC
  ownCFresh := leaseIntRespOwnFresh
  anyC := leaseIntRespAny

@[simp] theorem pbEncC_pbLeaseIntRespC (c : LeaseIntRespC) : pbEncC (pbLeaseIntRespC (GF := GF)) c = leaseIntRespEnc c := rfl
@[simp] theorem pbLeaseIntRespC_ty : (pbLeaseIntRespC (GF := GF)).data.ty = leasepb.LeaseInternalResponse.ty := rfl
@[simp] theorem pbLeaseIntRespC_roC : (pbLeaseIntRespC (GF := GF)).data.roC = leaseIntRespRoC := rfl
@[simp] theorem pbLeaseIntRespC_size : (pbLeaseIntRespC (GF := GF)).data.size = leaseIntRespSize := rfl
@[simp] theorem pbLeaseIntRespC_decC (l : Loc) (c : LeaseIntRespC) :
    (pbLeaseIntRespC (GF := GF)).data.decC l c = leaseIntRespDecC l c := rfl
@[simp] theorem pbLeaseIntRespC_blank (l : Loc) :
    (pbLeaseIntRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val leasepb.LeaseInternalResponse)) := rfl
theorem pbLeaseIntRespC_ufValid (c : LeaseIntRespC) :
    (pbLeaseIntRespC (GF := GF)).data.ufValid c ↔ leaseIntRespUfValid c := leaseIntRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `LeaseInternalResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `LeaseTimeToLiveResponse` frozen first. -/
theorem leaseIntRespOwnC_intro (l : Loc) (v : leasepb.LeaseInternalResponse) (oh : Option LeaseTTLRespC)
    (du : DFrac) (uf : List w8) (hu : ufWire leaseInternalRespSchema uf) :
    l ↦ v ∗ optTtlResp v.LeaseTimeToLiveResponse' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      leaseIntRespOwnC (GF := GF) l ⟨oh, uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold leaseIntRespOwnC leaseIntRespOwnP
  iexists v.sizeCache', v.LeaseTimeToLiveResponse', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
