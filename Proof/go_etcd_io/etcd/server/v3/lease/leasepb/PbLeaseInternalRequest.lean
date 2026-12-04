/-
**`leasepb.LeaseInternalRequest` as a protobuf message type at its wire content** (#37 S4.3 batch F, 2026-12-04;
by the S4.1 recipe, from `PbPutResponse.lean` with its `PrevKv` removed): a nested instance with one
sub-message, `LeaseTimeToLiveRequest` (`etcdserverpb.LeaseTimeToLiveRequest`, `PbLeaseTimeToLiveRequest.lean`), always **frozen** (`leaseTTLReqRoC`, or nil), in
the frozen message and in the owned one alike; the decoder and `Clone` freeze it before handing the
message out. The carrier, witness, owned and decoded objects are `PutResponse`'s with one sub-message;
`optTtlReq`, `ttlReqFz`, `optTtlReqFz`, `optTtlReqDec`, `ttlReqDecSt_freeze` (as `PbPutResponse.lean`'s and
`PbRespHeader.lean`'s for `ResponseHeader`) are written below for `LeaseTimeToLiveRequest`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveRequest
public import GeneratedProof.go_etcd_io.etcd.server.v3.lease.leasepb

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.lease

instance [GooseExts] [GoGlobalContext] : PbGoType leasepb.LeaseInternalRequest :=
  ⟨leasepb.LeaseInternalRequest.ty⟩

theorem pbSchemaOf_leaseIntReq [GooseExts] [GoGlobalContext] :
    pbSchemaOf leasepb.LeaseInternalRequest.ty = [] := by
  unfold pbSchemaOf leasepb.LeaseInternalRequest.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

theorem pbSchemaOf_leaseTTLReq' [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.LeaseTimeToLiveRequest.ty = [] := by
  unfold pbSchemaOf etcdserverpb.LeaseTimeToLiveRequest.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-! ### `LeaseTimeToLiveRequest` as a sub-message (as `ResponseHeader`'s `optHdr*`) -/

/-- A frozen `LeaseTimeToLiveRequest` at `p`, or nil. -/
def optTtlReq (p : Loc) : Option LeaseTTLReqC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some o => leaseTTLReqRoC p o

instance optTtlReq_persistent (p : Loc) (o : Option LeaseTTLReqC) : Persistent (optTtlReq (GF := GF) p o) := by
  cases o <;> unfold optTtlReq <;> infer_instance

/-- **Its frozen fields and unknown fields** (its frozen object without the hidden-field invariant: timeless,
what the parent's carrier holds). -/
def ttlReqFz (p : Loc) (o : LeaseTTLReqC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ leaseTTLReqCells p o ∗
    ∃ us : GoSlice, p.[etcdserverpb.LeaseTimeToLiveRequest, go!"unknownFields"] ↦□ us ∗ us ↦*□ o.uf)

def optTtlReqFz (p : Loc) : Option LeaseTTLReqC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some o => ttlReqFz p o

instance optTtlReqFz_persistent (p : Loc) (o : Option LeaseTTLReqC) : Persistent (optTtlReqFz (GF := GF) p o) := by
  cases o <;> unfold optTtlReqFz <;> try unfold ttlReqFz
  all_goals infer_instance

instance optTtlReqFz_timeless (p : Loc) (o : Option LeaseTTLReqC) : Timeless (optTtlReqFz (GF := GF) p o) := by
  cases o <;> unfold optTtlReqFz <;> try unfold ttlReqFz leaseTTLReqCells leaseTTLReqFields
  all_goals infer_instance

open Iris.ProofMode in
theorem optTtlReq_fz (p : Loc) (o : Option LeaseTTLReqC) : optTtlReq (GF := GF) p o ⊢ optTtlReqFz p o := by
  cases o <;> simp only [optTtlReq, optTtlReqFz]
  · iintro H; iexact H
  · unfold leaseTTLReqRoC ttlReqFz pbMsg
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
theorem optTtlReqFz_agree (p : Loc) (o1 o2 : Option LeaseTTLReqC) :
    optTtlReqFz (GF := GF) p o1 ⊢ optTtlReqFz p o2 -∗ ⌜o1 = o2⌝ := by
  cases o1 <;> cases o2 <;> unfold optTtlReqFz
  · iintro _ _; ipureintro; rfl
  · unfold ttlReqFz; iintro %h ⟨%h', -⟩; exact absurd h h'
  · unfold ttlReqFz; iintro ⟨%h', -⟩ %h; exact absurd h h'
  · rename_i c1 c2
    unfold ttlReqFz
    iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
    ihave %Ha := leaseTTLReqCells_agree _ c1 c2 $$ H1 H2
    ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
    subst hu
    ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
    ipureintro
    rcases c1 with ⟨_, _, _⟩
    rcases c2 with ⟨_, _, _⟩
    simp_all

/-- A `LeaseTimeToLiveRequest` being decoded at `p`, or nil. -/
def optTtlReqDec (p : Loc) : Option LeaseTTLReqC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some o => leaseTTLReqDecSt p o

open Iris.ProofMode in
/-- **A decoded `LeaseTimeToLiveRequest`, frozen** (its unknown fields valid). -/
theorem ttlReqDecSt_freeze (l : Loc) (c : LeaseTTLReqC) (hu : ufWire leaseTTLReqSchema c.uf) (E : CoPset) :
    leaseTTLReqDecSt (GF := GF) l c ⊢ |={E}=> leaseTTLReqRoC l c := by
  unfold leaseTTLReqDecSt leaseTTLReqRoC leaseTTLReqCells leaseTTLReqFields
  iintro ⟨%v, Hl, %Hv, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, a1, a2, us, sc⟩
  obtain ⟨h1, h2⟩ := Hv
  simp only at h1 h2 ⊢
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ID with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Keys with #H2
  imod pbMsg_alloc etcdserverpb.LeaseTimeToLiveRequest l st sc us c.uf E
    (by show ufWire (pbSchemaOf etcdserverpb.LeaseTimeToLiveRequest.ty) c.uf
        rw [pbSchemaOf_leaseTTLReq']; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · isplitr; · iexact H1
    iexact H2
  isplitr
  · iexact Hpb
  ipureintro; exact hu

/-- An optional `LeaseTimeToLiveRequest` field's store: a pointer to the sub-message's store, or nil. -/
def optTtlReqTree : Option LeaseTTLReqC → VTree
  | none => .leaf #(null : Loc)
  | some o => .ptr etcdserverpb.LeaseTimeToLiveRequest.ty (leaseTTLReqTree o)

/-- **The level's visible fields frozen, with its sub-messages' frozen fields** (the carrier). -/
def leaseIntReqCells (l : Loc) (c : LeaseIntReqC) : IProp GF :=
  iprop(∃ ph : Loc, l.[leasepb.LeaseInternalRequest, go!"LeaseTimeToLiveRequest"] ↦□ ph ∗ optTtlReqFz ph c.ttlReq)

/-- **The level's pointer fields frozen, with its frozen sub-messages.** -/
def leaseIntReqSubs (l : Loc) (c : LeaseIntReqC) : IProp GF :=
  iprop(∃ ph : Loc, l.[leasepb.LeaseInternalRequest, go!"LeaseTimeToLiveRequest"] ↦□ ph ∗ optTtlReq ph c.ttlReq)

instance leaseIntReqCells_persistent (l : Loc) (c : LeaseIntReqC) : Persistent (leaseIntReqCells (GF := GF) l c) := by
  unfold leaseIntReqCells; infer_instance

instance leaseIntReqSubs_persistent (l : Loc) (c : LeaseIntReqC) : Persistent (leaseIntReqSubs (GF := GF) l c) := by
  unfold leaseIntReqSubs; infer_instance

instance leaseIntReqCells_timeless (l : Loc) (c : LeaseIntReqC) : Timeless (leaseIntReqCells (GF := GF) l c) := by
  unfold leaseIntReqCells; infer_instance

open Iris.ProofMode in
theorem leaseIntReqCells_agree (l : Loc) (c1 c2 : LeaseIntReqC) :
    leaseIntReqCells (GF := GF) l c1 ⊢ leaseIntReqCells l c2 -∗
      ⌜c1.ttlReq = c2.ttlReq⌝ := by
  unfold leaseIntReqCells
  iintro ⟨%ph, H1, Hh⟩ ⟨%ph', H1', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  subst e1
  ihave %a1 := optTtlReqFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact a1

end defs

open Iris.ProofMode in
instance pbLevelCells_leaseIntReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF leasepb.LeaseInternalRequest where
  cells l uf n := iprop(∃ c : LeaseIntReqC, leaseIntReqCells l c ∗ ⌜c.uf = uf ∧ leaseIntReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := leaseIntReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold leaseIntReqSize
    rw [Ha, h1.1, h2.1]

theorem pbCells_leaseIntReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) leasepb.LeaseInternalRequest l uf n =
      iprop(∃ c : LeaseIntReqC, leaseIntReqCells l c ∗ ⌜c.uf = uf ∧ leaseIntReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*LeaseInternalRequest` holding exactly `c`.** -/
def leaseIntReqRoC (l : Loc) (c : LeaseIntReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ leaseIntReqSubs l c ∗ pbMsg leasepb.LeaseInternalRequest l c.uf ∗
    ⌜ufWire leaseInternalReqSchema c.uf⌝)

instance leaseIntReqRoC_persistent (l : Loc) (c : LeaseIntReqC) : Persistent (leaseIntReqRoC (GF := GF) l c) := by
  unfold leaseIntReqRoC; infer_instance

/-- The present sub-messages' size caches fresh, for good. -/
def leaseIntReqSubFresh (ph : Loc) (c : LeaseIntReqC) : IProp GF :=
  match c.ttlReq with | none => iprop(True) | some h => leaseTTLReqFresh ph h

instance leaseIntReqSubFresh_persistent (ph : Loc) (c : LeaseIntReqC) :
    Persistent (leaseIntReqSubFresh (GF := GF) ph c) := by
  unfold leaseIntReqSubFresh
  rcases c with ⟨_ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbLeaseIntReqC`'s
`PbCodecOk` witness). -/
def leaseIntReqFresh (l : Loc) (c : LeaseIntReqC) : IProp GF :=
  iprop(pbFresh leasepb.LeaseInternalRequest l c.uf (leaseIntReqSize c) ∗
    ∃ ph : Loc, l.[leasepb.LeaseInternalRequest, go!"LeaseTimeToLiveRequest"] ↦□ ph ∗ leaseIntReqSubFresh ph c)

instance leaseIntReqFresh_persistent (l : Loc) (c : LeaseIntReqC) : Persistent (leaseIntReqFresh (GF := GF) l c) := by
  unfold leaseIntReqFresh; infer_instance

open Iris.ProofMode in
theorem leaseIntReqRoC_cells (l : Loc) (c : LeaseIntReqC) :
    leaseIntReqRoC (GF := GF) l c ⊢ pbCells leasepb.LeaseInternalRequest l c.uf (leaseIntReqSize c) := by
  rw [pbCells_leaseIntReq]
  unfold leaseIntReqRoC leaseIntReqSubs
  iintro ⟨-, ⟨%ph, #H1, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold leaseIntReqCells
    iexists ph
    iframe H1
    iapply optTtlReq_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*LeaseInternalRequest` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def leaseIntReqOwnP (l : Loc) (c : LeaseIntReqC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : leasepb.LeaseInternalRequest, l ↦ v ∗
    ⌜v.LeaseTimeToLiveRequest' = ph ∧ v.sizeCache' = sc ∧ ufWire leaseInternalReqSchema c.uf⌝ ∗
    optTtlReq ph c.ttlReq ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*LeaseInternalRequest` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def leaseIntReqOwnC (l : Loc) (c : LeaseIntReqC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), leaseIntReqOwnP l c sc ph)

/-- An owned `*LeaseInternalRequest` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def leaseIntReqOwnFresh (l : Loc) (c : LeaseIntReqC) : IProp GF :=
  iprop(∃ ph : Loc, leaseIntReqOwnP l c (cacheStore (leaseIntReqSize c)) ph ∗ leaseIntReqSubFresh ph c)

/-- Any owned `*LeaseInternalRequest`. -/
def leaseIntReqAny (l : Loc) : IProp GF := iprop(∃ v : leasepb.LeaseInternalRequest, l ↦ v)

/-- **A `*LeaseInternalRequest` at `l` holding `c` while it is decoded or merged into**, its sub-messages too. -/
def leaseIntReqDecSt (l : Loc) (c : LeaseIntReqC) : IProp GF :=
  iprop(∃ v : leasepb.LeaseInternalRequest,
    l ↦ v ∗ optTtlReqDec v.LeaseTimeToLiveRequest' c.ttlReq ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem leaseIntReqDecSt_freeze (l : Loc) (c : LeaseIntReqC) (hu : leaseIntReqUfValid c) (E : CoPset) :
    leaseIntReqDecSt (GF := GF) l c ⊢ |={E}=> leaseIntReqOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold leaseIntReqDecSt leaseIntReqOwnC leaseIntReqOwnP
  iintro ⟨%v, Hl, Hh, HUs, -⟩
  ihave Hh' : |={E}=> optTtlReq (GF := GF) v.LeaseTimeToLiveRequest' c.ttlReq $$ [Hh]
  · cases hh : c.ttlReq with
    | none => simp only [optTtlReqDec, optTtlReq]; iintro; iexact Hh
    | some h =>
      simp only [optTtlReqDec, optTtlReq]
      iapply (ttlReqDecSt_freeze _ h (hu1 h hh) E)
      iexact Hh
  imod Hh' with Hh
  imodintro
  iexists v.sizeCache', v.LeaseTimeToLiveRequest', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu0⟩
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem leaseIntReqDecSt_any (l : Loc) (c : LeaseIntReqC) : leaseIntReqDecSt (GF := GF) l c ⊢ leaseIntReqAny l := by
  unfold leaseIntReqDecSt leaseIntReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a present sub-message of `src` merged into `c`'s
(allocated empty if nil), `src`'s unknown fields appended. -/
def leaseIntReqMergeC (c src : LeaseIntReqC) : LeaseIntReqC :=
  ⟨match src.ttlReq with
    | none => c.ttlReq | some sh => some (leaseTTLReqMergeC (c.ttlReq.getD leaseTTLReqEmpty) sh),
   c.uf ++ src.uf⟩

theorem leaseIntReqMergeC_empty (src : LeaseIntReqC) : leaseIntReqMergeC leaseIntReqEmpty src = src := by
  rcases src with ⟨_ | h, u⟩ <;>
    simp [leaseIntReqMergeC, leaseIntReqEmpty, leaseTTLReqMergeC_empty]

/-- **The store of a `LeaseInternalRequest`** (`Store.lean`): each present sub-message a pointer to its own
store (`leaseTTLReqTree`), an absent one nil. The unknown fields are not stored (a program's literal
cannot set them). -/
def leaseIntReqTree (m : LeaseIntReqC) : VTree :=
  .strct leasepb.LeaseInternalRequest.ty
    [(go!"LeaseTimeToLiveRequest", go.GoType.PointerType etcdserverpb.LeaseTimeToLiveRequest.ty)]
    [optTtlReqTree m.ttlReq]

/-- The levels of a `LeaseInternalRequest`: its own, and each present sub-message's. -/
def leaseIntReqLevels (c : LeaseIntReqC) : List (FieldSchema × List w8) :=
  (leaseInternalReqSchema, c.uf) ::
    (match c.ttlReq with | none => [] | some h => [(leaseTTLReqSchema, h.uf)])

theorem leaseIntReqLevels_valid (c : LeaseIntReqC) :
    (∀ p ∈ leaseIntReqLevels c, ufWire p.1 p.2) ↔ leaseIntReqUfValid c := by
  rcases c with ⟨_ | h, u⟩ <;> simp [leaseIntReqLevels, leaseIntReqUfValid]

open Iris.ProofMode in
theorem leaseIntReqRoC_valid (l : Loc) (c : LeaseIntReqC) : leaseIntReqRoC (GF := GF) l c ⊢ ⌜leaseIntReqUfValid c⌝ := by
  unfold leaseIntReqRoC leaseIntReqSubs
  iintro ⟨-, ⟨%ph, -, Hh⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ h, c.ttlReq = some h → ufWire leaseTTLReqSchema h.uf⌝ $$ [Hh]
  · cases hh : c.ttlReq with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optTtlReq]; unfold leaseTTLReqRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hu, H1⟩

open Iris.ProofMode in
/-- **`LeaseInternalRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbLeaseIntReqM : PbModelC GF where
  ty := leasepb.LeaseInternalRequest.ty
  M := LeaseIntReqC
  ro l m := iprop(∃ c, leaseIntReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := leaseIntReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val leasepb.LeaseInternalRequest))
  dec l m := iprop(∃ c, leaseIntReqOwnC l c ∗ ⌜id c = m⌝)
  C := LeaseIntReqC
  roC := leaseIntReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := leaseIntReqLevels
  size := leaseIntReqSize
  tree := leaseIntReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := leaseIntReqRoC_valid l c $$ H
    ipureintro
    exact (leaseIntReqLevels_valid c).2 Hu
  decC := leaseIntReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`LeaseInternalRequest`'s encoder**: `leaseIntReqEnc`, its `enc_ok` the round trip (a theorem: no axiom). -/
def pbLeaseIntReqC : PbTypeC GF where
  data := pbLeaseIntReqM
  encd := { enc := leaseIntReqEnc
            enc_ok := fun c _ hu hs =>
              ⟨leaseIntReqDecodeC_enc c ((leaseIntReqLevels_valid c).1 hu) hs, leaseIntReqEnc_length c⟩ }

/-- **`LeaseInternalRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbLeaseIntReqO : PbOwned (pbLeaseIntReqC (GF := GF)) where
  ownC := leaseIntReqOwnC
  ownCFresh := leaseIntReqOwnFresh
  anyC := leaseIntReqAny

@[simp] theorem pbEncC_pbLeaseIntReqC (c : LeaseIntReqC) : pbEncC (pbLeaseIntReqC (GF := GF)) c = leaseIntReqEnc c := rfl
@[simp] theorem pbLeaseIntReqC_ty : (pbLeaseIntReqC (GF := GF)).data.ty = leasepb.LeaseInternalRequest.ty := rfl
@[simp] theorem pbLeaseIntReqC_roC : (pbLeaseIntReqC (GF := GF)).data.roC = leaseIntReqRoC := rfl
@[simp] theorem pbLeaseIntReqC_size : (pbLeaseIntReqC (GF := GF)).data.size = leaseIntReqSize := rfl
@[simp] theorem pbLeaseIntReqC_decC (l : Loc) (c : LeaseIntReqC) :
    (pbLeaseIntReqC (GF := GF)).data.decC l c = leaseIntReqOwnC l c := rfl
@[simp] theorem pbLeaseIntReqC_blank (l : Loc) :
    (pbLeaseIntReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val leasepb.LeaseInternalRequest)) := rfl
theorem pbLeaseIntReqC_ufValid (c : LeaseIntReqC) :
    (pbLeaseIntReqC (GF := GF)).data.ufValid c ↔ leaseIntReqUfValid c := leaseIntReqLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `LeaseInternalRequest`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `LeaseTimeToLiveRequest` frozen first. -/
theorem leaseIntReqOwnC_intro (l : Loc) (v : leasepb.LeaseInternalRequest) (oh : Option LeaseTTLReqC)
    (du : DFrac) (uf : List w8) (hu : ufWire leaseInternalReqSchema uf) :
    l ↦ v ∗ optTtlReq v.LeaseTimeToLiveRequest' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      leaseIntReqOwnC (GF := GF) l ⟨oh, uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold leaseIntReqOwnC leaseIntReqOwnP
  iexists v.sizeCache', v.LeaseTimeToLiveRequest', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
