/-
**`raxos.replica.src.RecorderResponse` as a protobuf message type at its wire content** (#37 S4 QuePaxa, 2026-12-04,
pb37-h-qpx3; `mvccpb.Event`'s objects, `PbEvent.lean`, with both sub-messages `RecorderResponse.Proposal`s (`F`,
`M`, always frozen: `qpRrPropRoC` or nil) and the scalars `S` and `ClientBatchesNotFound` beside them (value fields:
frozen `↦□`, owned values of the struct, as `Event`'s `Type`)). A content **marshals** iff every present
`Proposal`'s elements are UTF-8 (`qpRrMarshals`).

- **The carrier**: the level's scalars and two pointer fields frozen, and the `Proposal`s' frozen fields and
  unknown fields (`optQpRrPropFz`).
- **The witness** `qpRrFresh l c`: the level's flag (`pbFresh`) and each present `Proposal`'s (`qpRrSubFresh`); a
  cached size call is exact only under it (`QpxRecorderResponse.PbModelSize.spec` excludes `cached = true` without
  it, as `Event`'s).
- **Owned** (`qpRrOwnP l c sc pf pm`): the struct at `1`, its `Proposal` pointers (frozen `Proposal`s), its
  unknown fields at some fraction.
- **Decoded** (`qpRrDecSt`): the struct and its `Proposal`s owned whole (`qpRrPropDecSt`); `qpRrDecSt_freeze`
  freezes the `Proposal`s (`qpRrPropDecSt_freezeRo`, an update).
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbRecorderResponseWire
public import QuePaxa.Proof.raxos.replica.src.PbRecorderResponse_Proposal

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

instance [GooseExts] [GoGlobalContext] : PbGoType raxos.replica.src.RecorderResponse :=
  ⟨raxos.replica.src.RecorderResponse.ty⟩

theorem pbSchemaOf_qpRrProp [GooseExts] [GoGlobalContext] :
    pbSchemaOf raxos.replica.src.RecorderResponse_Proposal.ty = [] := by
  unfold pbSchemaOf raxos.replica.src.RecorderResponse_Proposal.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-! ### A `RecorderResponse.Proposal` sub-message (as `Event`'s `KeyValue`s) -/

/-- A frozen `Proposal` at `p`, or nil. -/
def optQpRrProp (p : Loc) : Option QpRrPropC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some k => qpRrPropRoC p k

instance optQpRrProp_persistent (p : Loc) (o : Option QpRrPropC) : Persistent (optQpRrProp (GF := GF) p o) := by
  cases o <;> unfold optQpRrProp <;> infer_instance

/-- **A `Proposal`'s frozen fields and unknown fields** (its frozen object without the hidden-field invariant:
timeless, what the parent's carrier holds). -/
def qpRrPropFz (p : Loc) (k : QpRrPropC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ qpRrPropCells p k ∗
    ∃ us : GoSlice, p.[raxos.replica.src.RecorderResponse_Proposal, go!"unknownFields"] ↦□ us ∗ us ↦*□ k.uf)

def optQpRrPropFz (p : Loc) : Option QpRrPropC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some k => qpRrPropFz p k

instance optQpRrPropFz_persistent (p : Loc) (o : Option QpRrPropC) :
    Persistent (optQpRrPropFz (GF := GF) p o) := by
  cases o <;> unfold optQpRrPropFz <;> try unfold qpRrPropFz
  all_goals infer_instance

instance optQpRrPropFz_timeless (p : Loc) (o : Option QpRrPropC) : Timeless (optQpRrPropFz (GF := GF) p o) := by
  cases o <;> unfold optQpRrPropFz <;> try unfold qpRrPropFz qpRrPropCells qpRrPropFields
  all_goals infer_instance

open Iris.ProofMode in
theorem optQpRrProp_fz (p : Loc) (o : Option QpRrPropC) : optQpRrProp (GF := GF) p o ⊢ optQpRrPropFz p o := by
  cases o <;> simp only [optQpRrProp, optQpRrPropFz]
  · iintro H; iexact H
  · unfold qpRrPropRoC qpRrPropFz pbMsg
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
theorem optQpRrPropFz_agree (p : Loc) (o1 o2 : Option QpRrPropC) :
    optQpRrPropFz (GF := GF) p o1 ⊢ optQpRrPropFz p o2 -∗ ⌜o1 = o2⌝ := by
  cases o1 <;> cases o2 <;> unfold optQpRrPropFz
  · iintro _ _; ipureintro; rfl
  · unfold qpRrPropFz; iintro %h ⟨%h', -⟩; exact absurd h h'
  · unfold qpRrPropFz; iintro ⟨%h', -⟩ %h; exact absurd h h'
  · rename_i c1 c2
    unfold qpRrPropFz
    iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
    ihave %Ha := qpRrPropCells_agree _ c1 c2 $$ H1 H2
    ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
    subst hu
    ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
    ipureintro
    obtain ⟨a1, a2, a3, a4⟩ := Ha
    rcases c1 with ⟨_, _, _, _, _⟩
    rcases c2 with ⟨_, _, _, _, _⟩
    simp_all

/-- A `Proposal` being decoded at `p`, or nil. -/
def optQpRrPropDec (p : Loc) : Option QpRrPropC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some k => qpRrPropDecSt p k

open Iris.ProofMode in
/-- **A decoded `Proposal`, frozen** (its unknown fields valid): its fields persisted, its invariant allocated. -/
theorem qpRrPropDecSt_freezeRo (l : Loc) (c : QpRrPropC) (hu : ufWire qpRrPropSchema c.uf) (E : CoPset) :
    qpRrPropDecSt (GF := GF) l c ⊢ |={E}=> qpRrPropRoC l c := by
  unfold qpRrPropDecSt qpRrPropRoC qpRrPropCells qpRrPropFields
  iintro ⟨%v, Hl, %Hv, Hids, -, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, sc, us, a1, a2, a3, ids⟩
  simp only at Hv ⊢
  obtain ⟨h1, h2, h3⟩ := Hv
  subst h1 h2 h3
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Priority with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ProposerId with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ThreadId with #H3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Ids with #H4
  imod ownSlice_persist _ _ _ $$ Hids with #Hids
  imod pbMsg_alloc raxos.replica.src.RecorderResponse_Proposal l st sc us c.uf E
    (by show ufWire (pbSchemaOf raxos.replica.src.RecorderResponse_Proposal.ty) c.uf
        rw [pbSchemaOf_qpRrProp]; exact qpUfWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists ids
    iframe H1 H2 H3 H4 Hids
  isplitr
  · iexact Hpb
  ipureintro; exact hu

/-- An optional `Proposal` field's store: a pointer to the sub-message's store, or nil. -/
def optQpRrPropTree : Option QpRrPropC → VTree
  | none => .leaf #(null : Loc)
  | some k => .ptr raxos.replica.src.RecorderResponse_Proposal.ty (qpRrPropTree k)

/-! ### The level -/

/-- **The level's visible fields frozen, with its `Proposal`s' frozen fields** (the carrier). -/
def qpRrCells (l : Loc) (c : QpRrC) : IProp GF :=
  iprop(∃ pf pm : Loc, l.[raxos.replica.src.RecorderResponse, go!"S"] ↦□ c.s ∗
    l.[raxos.replica.src.RecorderResponse, go!"F"] ↦□ pf ∗
    l.[raxos.replica.src.RecorderResponse, go!"M"] ↦□ pm ∗
    l.[raxos.replica.src.RecorderResponse, go!"ClientBatchesNotFound"] ↦□ c.nf ∗
    optQpRrPropFz pf c.f ∗ optQpRrPropFz pm c.m)

/-- **The level's visible fields frozen, with its frozen `Proposal`s.** -/
def qpRrSubs (l : Loc) (c : QpRrC) : IProp GF :=
  iprop(∃ pf pm : Loc, l.[raxos.replica.src.RecorderResponse, go!"S"] ↦□ c.s ∗
    l.[raxos.replica.src.RecorderResponse, go!"F"] ↦□ pf ∗
    l.[raxos.replica.src.RecorderResponse, go!"M"] ↦□ pm ∗
    l.[raxos.replica.src.RecorderResponse, go!"ClientBatchesNotFound"] ↦□ c.nf ∗
    optQpRrProp pf c.f ∗ optQpRrProp pm c.m)

instance qpRrCells_persistent (l : Loc) (c : QpRrC) : Persistent (qpRrCells (GF := GF) l c) := by
  unfold qpRrCells; infer_instance

instance qpRrSubs_persistent (l : Loc) (c : QpRrC) : Persistent (qpRrSubs (GF := GF) l c) := by
  unfold qpRrSubs; infer_instance

instance qpRrCells_timeless (l : Loc) (c : QpRrC) : Timeless (qpRrCells (GF := GF) l c) := by
  unfold qpRrCells; infer_instance

open Iris.ProofMode in
theorem qpRrCells_agree (l : Loc) (c1 c2 : QpRrC) :
    qpRrCells (GF := GF) l c1 ⊢ qpRrCells l c2 -∗
      ⌜c1.s = c2.s ∧ c1.f = c2.f ∧ c1.m = c2.m ∧ c1.nf = c2.nf⌝ := by
  unfold qpRrCells
  iintro ⟨%pf, %pm, H0, H1, H2, H3, Hk, Hp⟩ ⟨%pf', %pm', H0', H1', H2', H3', Hk', Hp'⟩
  ihave %e0 := typedPointsto_agree_wand _ _ _ _ _ $$ H0 H0'
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ H2 H2'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  subst e1 e2
  ihave %a1 := optQpRrPropFz_agree _ _ _ $$ Hk Hk'
  ihave %a2 := optQpRrPropFz_agree _ _ _ $$ Hp Hp'
  ipureintro; exact ⟨e0, a1, a2, e3⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_qpRr [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF raxos.replica.src.RecorderResponse where
  cells l uf n := iprop(∃ c : QpRrC, qpRrCells l c ∗ ⌜c.uf = uf ∧ qpRrSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := qpRrCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold qpRrSize
    rw [Ha.1, Ha.2.1, Ha.2.2.1, Ha.2.2.2, h1.1, h2.1]

theorem pbCells_qpRr [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raxos.replica.src.RecorderResponse l uf n =
      iprop(∃ c : QpRrC, qpRrCells l c ∗ ⌜c.uf = uf ∧ qpRrSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*RecorderResponse` holding exactly `c`.** -/
def qpRrRoC (l : Loc) (c : QpRrC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ qpRrSubs l c ∗ pbMsg raxos.replica.src.RecorderResponse l c.uf ∗
    ⌜ufWire qpRrSchema c.uf⌝)

instance qpRrRoC_persistent (l : Loc) (c : QpRrC) : Persistent (qpRrRoC (GF := GF) l c) := by
  unfold qpRrRoC; infer_instance

/-- The present `Proposal`s' size caches fresh, for good. -/
def qpRrSubFresh (pf pm : Loc) (c : QpRrC) : IProp GF :=
  iprop((match c.f with | none => True | some k => qpRrPropFresh pf k) ∗
    (match c.m with | none => True | some k => qpRrPropFresh pm k))

instance qpRrSubFresh_persistent (pf pm : Loc) (c : QpRrC) :
    Persistent (qpRrSubFresh (GF := GF) pf pm c) := by
  unfold qpRrSubFresh
  rcases c with ⟨_, _ | _, _ | _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its `Proposal`s fresh, for good** (`pbQpRrC`'s `PbCodecOk`
witness). -/
def qpRrFresh (l : Loc) (c : QpRrC) : IProp GF :=
  iprop(pbFresh raxos.replica.src.RecorderResponse l c.uf (qpRrSize c) ∗
    ∃ pf pm : Loc, l.[raxos.replica.src.RecorderResponse, go!"F"] ↦□ pf ∗
      l.[raxos.replica.src.RecorderResponse, go!"M"] ↦□ pm ∗ qpRrSubFresh pf pm c)

instance qpRrFresh_persistent (l : Loc) (c : QpRrC) : Persistent (qpRrFresh (GF := GF) l c) := by
  unfold qpRrFresh; infer_instance

open Iris.ProofMode in
theorem qpRrRoC_cells (l : Loc) (c : QpRrC) :
    qpRrRoC (GF := GF) l c ⊢ pbCells raxos.replica.src.RecorderResponse l c.uf (qpRrSize c) := by
  rw [pbCells_qpRr]
  unfold qpRrRoC qpRrSubs
  iintro ⟨-, ⟨%pf, %pm, #H0, #H1, #H2, #H3, #Hk, #Hp⟩, -, -⟩
  iexists c
  isplitl
  · unfold qpRrCells
    iexists pf, pm
    iframe H0 H1 H2 H3
    isplitl
    · iapply optQpRrProp_fz; iexact Hk
    · iapply optQpRrProp_fz; iexact Hp
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*RecorderResponse` holding `c`**, its cache `sc`, its frozen `Proposal`s at `pf`, `pm`. -/
def qpRrOwnP (l : Loc) (c : QpRrC) (sc : w32) (pf pm : Loc) : IProp GF :=
  iprop(∃ v : raxos.replica.src.RecorderResponse, l ↦ v ∗
    ⌜v.S' = c.s ∧ v.F' = pf ∧ v.M' = pm ∧ v.ClientBatchesNotFound' = c.nf ∧ v.sizeCache' = sc ∧
      ufWire qpRrSchema c.uf⌝ ∗
    optQpRrProp pf c.f ∗ optQpRrProp pm c.m ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*RecorderResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def qpRrOwnC (l : Loc) (c : QpRrC) : IProp GF :=
  iprop(∃ (sc : w32) (pf pm : Loc), qpRrOwnP l c sc pf pm)

/-- An owned `*RecorderResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def qpRrOwnFresh (l : Loc) (c : QpRrC) : IProp GF :=
  iprop(∃ pf pm : Loc, qpRrOwnP l c (cacheStore (qpRrSize c)) pf pm ∗ qpRrSubFresh pf pm c)

/-- Any owned `*RecorderResponse`. -/
def qpRrAny (l : Loc) : IProp GF := iprop(∃ v : raxos.replica.src.RecorderResponse, l ↦ v)

/-- **A `*RecorderResponse` at `l` holding `c` while it is decoded or merged into**, its `Proposal`s too. -/
def qpRrDecSt (l : Loc) (c : QpRrC) : IProp GF :=
  iprop(∃ v : raxos.replica.src.RecorderResponse,
    l ↦ v ∗ ⌜v.S' = c.s ∧ v.ClientBatchesNotFound' = c.nf⌝ ∗ optQpRrPropDec v.F' c.f ∗
    optQpRrPropDec v.M' c.m ∗ v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its `Proposal`s frozen**: the owned object. -/
theorem qpRrDecSt_freeze (l : Loc) (c : QpRrC) (hu : qpRrUfValid c) (E : CoPset) :
    qpRrDecSt (GF := GF) l c ⊢ |={E}=> qpRrOwnC l c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  unfold qpRrDecSt qpRrOwnC qpRrOwnP
  iintro ⟨%v, Hl, %Ht, Hk, Hp, HUs, -⟩
  ihave Hk' : |={E}=> optQpRrProp (GF := GF) v.F' c.f $$ [Hk]
  · cases hk : c.f with
    | none => simp only [optQpRrPropDec, optQpRrProp]; iintro; iexact Hk
    | some k =>
      simp only [optQpRrPropDec, optQpRrProp]
      iapply (qpRrPropDecSt_freezeRo _ k (hu1 k hk) E)
      iexact Hk
  ihave Hp' : |={E}=> optQpRrProp (GF := GF) v.M' c.m $$ [Hp]
  · cases hk : c.m with
    | none => simp only [optQpRrPropDec, optQpRrProp]; iintro; iexact Hp
    | some k =>
      simp only [optQpRrPropDec, optQpRrProp]
      iapply (qpRrPropDecSt_freezeRo _ k (hu2 k hk) E)
      iexact Hp
  imod Hk' with Hk
  imod Hp' with Hp
  imodintro
  iexists v.sizeCache', v.F', v.M', v
  iframe Hl Hk Hp
  isplitr
  · ipureintro; exact ⟨Ht.1, rfl, rfl, Ht.2, rfl, hu0⟩
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem qpRrDecSt_any (l : Loc) (c : QpRrC) : qpRrDecSt (GF := GF) l c ⊢ qpRrAny l := by
  unfold qpRrDecSt qpRrAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **The store of a `RecorderResponse`**: `S`, each present `Proposal` a pointer to its own store
(`qpRrPropTree`), an absent one nil, the flag. The unknown fields are not stored (a program's literal cannot set
them). -/
def qpRrTree (c : QpRrC) : VTree :=
  .strct raxos.replica.src.RecorderResponse.ty
    [(go!"S", go.int64),
     (go!"F", go.GoType.PointerType raxos.replica.src.RecorderResponse_Proposal.ty),
     (go!"M", go.GoType.PointerType raxos.replica.src.RecorderResponse_Proposal.ty),
     (go!"ClientBatchesNotFound", go.bool)]
    [.leaf #c.s, optQpRrPropTree c.f, optQpRrPropTree c.m, .leaf #c.nf]

/-- The levels of a `RecorderResponse`: its own, and each present `Proposal`'s. -/
def qpRrLevels (c : QpRrC) : List (FieldSchema × List w8) :=
  (qpRrSchema, c.uf) ::
    ((match c.f with | none => [] | some k => [(qpRrPropSchema, k.uf)]) ++
      (match c.m with | none => [] | some k => [(qpRrPropSchema, k.uf)]))

theorem qpRrLevels_valid (c : QpRrC) :
    (∀ p ∈ qpRrLevels c, ufWire p.1 p.2) ↔ qpRrUfValid c := by
  rcases c with ⟨_, _ | h, _ | k, _, u⟩ <;> simp [qpRrLevels, qpRrUfValid]

open Iris.ProofMode in
theorem qpRrRoC_valid (l : Loc) (c : QpRrC) : qpRrRoC (GF := GF) l c ⊢ ⌜qpRrUfValid c⌝ := by
  unfold qpRrRoC qpRrSubs
  iintro ⟨-, ⟨%pf, %pm, -, -, -, -, Hk, Hp⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ k, c.f = some k → ufWire qpRrPropSchema k.uf⌝ $$ [Hk]
  · cases hk : c.f with
    | none => ipureintro; intro k e; cases e
    | some k =>
      simp only [optQpRrProp]; unfold qpRrPropRoC
      icases Hk with ⟨-, -, -, %H⟩
      ipureintro; intro k' e; simp only [Option.some.injEq] at e; subst e; exact H
  ihave %H2 : ⌜∀ k, c.m = some k → ufWire qpRrPropSchema k.uf⌝ $$ [Hp]
  · cases hk : c.m with
    | none => ipureintro; intro k e; cases e
    | some k =>
      simp only [optQpRrProp]; unfold qpRrPropRoC
      icases Hp with ⟨-, -, -, %H⟩
      ipureintro; intro k' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hu, H1, H2⟩

open Iris.ProofMode in
/-- **`RecorderResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbQpRrM : PbModelC GF where
  ty := raxos.replica.src.RecorderResponse.ty
  M := QpRrC
  ro l m := iprop(∃ c, qpRrRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := qpRrMarshals m
  wire m bs := qpRrDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val raxos.replica.src.RecorderResponse))
  dec l m := iprop(∃ c, qpRrOwnC l c ∗ ⌜id c = m⌝)
  C := QpRrC
  roC := qpRrRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := qpRrLevels
  size := qpRrSize
  tree := qpRrTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := qpRrRoC_valid l c $$ H
    ipureintro
    exact (qpRrLevels_valid c).2 Hu
  decC := qpRrOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`RecorderResponse`'s encoder**: `qpRrEnc`, its `enc_ok` the round trip (a theorem: no axiom). -/
def pbQpRrC : PbTypeC GF where
  data := pbQpRrM
  encd := { enc := qpRrEnc
            enc_ok := fun c hm hu hs =>
              ⟨qpRrDecodeC_enc c ((qpRrLevels_valid c).1 hu) hm hs, qpRrEnc_length c⟩ }

/-- **`RecorderResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbQpRrO : PbOwned (pbQpRrC (GF := GF)) where
  ownC := qpRrOwnC
  ownCFresh := qpRrOwnFresh
  anyC := qpRrAny

@[simp] theorem pbEncC_pbQpRrC (c : QpRrC) : pbEncC (pbQpRrC (GF := GF)) c = qpRrEnc c := rfl
@[simp] theorem pbQpRrC_ty : (pbQpRrC (GF := GF)).data.ty = raxos.replica.src.RecorderResponse.ty := rfl
@[simp] theorem pbQpRrC_roC : (pbQpRrC (GF := GF)).data.roC = qpRrRoC := rfl
@[simp] theorem pbQpRrC_size : (pbQpRrC (GF := GF)).data.size = qpRrSize := rfl
@[simp] theorem pbQpRrC_decC (l : Loc) (c : QpRrC) :
    (pbQpRrC (GF := GF)).data.decC l c = qpRrOwnC l c := rfl
@[simp] theorem pbQpRrC_blank (l : Loc) :
    (pbQpRrC (GF := GF)).data.blank l = iprop(l ↦ (zero_val raxos.replica.src.RecorderResponse)) := rfl
theorem pbQpRrC_marshals (c : QpRrC) :
    (pbQpRrC (GF := GF)).data.marshals ((pbQpRrC (GF := GF)).data.modelOf c) ↔ qpRrMarshals c := .rfl
theorem pbQpRrC_ufValid (c : QpRrC) :
    (pbQpRrC (GF := GF)).data.ufValid c ↔ qpRrUfValid c := qpRrLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with frozen `Proposal`s is an owned `RecorderResponse`** (`ownC`'s intro law, as
`mvccpb`'s `eventOwnC_intro`): a sender builds its responses so, their `F` and `M` frozen first. -/
theorem qpRrOwnC_intro (l : Loc) (v : raxos.replica.src.RecorderResponse) (ok op : Option QpRrPropC)
    (du : DFrac) (uf : List w8) (hu : ufWire qpRrSchema uf) :
    l ↦ v ∗ optQpRrProp v.F' ok ∗ optQpRrProp v.M' op ∗ v.unknownFields' ↦*{du} uf ⊢
      qpRrOwnC (GF := GF) l ⟨v.S', ok, op, v.ClientBatchesNotFound', uf⟩ := by
  iintro ⟨Hl, Hk, Hp, Hu⟩
  unfold qpRrOwnC qpRrOwnP
  iexists v.sizeCache', v.F', v.M', v
  iframe Hl Hk Hp
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end QpxPb
end EtcdGrove
end Perennial
