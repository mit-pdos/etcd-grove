/-
**`etcdserverpb.LeaseRevokeResponse` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03;
by the S4.1 recipe, from `PbPutResponse.lean` with its `PrevKv` removed): a nested instance with one
sub-message, `Header` (`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), in
the frozen message and in the owned one alike; the decoder and `Clone` freeze it before handing the
message out. The carrier, witness, owned and decoded objects are `PutResponse`'s with one sub-message
(`PbPutResponse.lean`'s header); `optHdr`, `hdrFz`, `optHdrFz`, `optHdrDec` are that file's.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseRevokeResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.LeaseRevokeResponse :=
  ⟨etcdserverpb.LeaseRevokeResponse.ty⟩

theorem pbSchemaOf_leaseRevokeResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.LeaseRevokeResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.LeaseRevokeResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def leaseRevokeRespCells (l : Loc) (c : LeaseRevokeRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.LeaseRevokeResponse, go!"Header"] ↦□ ph ∗ optHdrFz ph c.header)

/-- **The level's pointer fields frozen, with its frozen sub-messages.** -/
def leaseRevokeRespSubs (l : Loc) (c : LeaseRevokeRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.LeaseRevokeResponse, go!"Header"] ↦□ ph ∗ optHdr ph c.header)

instance leaseRevokeRespCells_persistent (l : Loc) (c : LeaseRevokeRespC) : Persistent (leaseRevokeRespCells (GF := GF) l c) := by
  unfold leaseRevokeRespCells; infer_instance

instance leaseRevokeRespSubs_persistent (l : Loc) (c : LeaseRevokeRespC) : Persistent (leaseRevokeRespSubs (GF := GF) l c) := by
  unfold leaseRevokeRespSubs; infer_instance

instance leaseRevokeRespCells_timeless (l : Loc) (c : LeaseRevokeRespC) : Timeless (leaseRevokeRespCells (GF := GF) l c) := by
  unfold leaseRevokeRespCells; infer_instance

open Iris.ProofMode in
theorem leaseRevokeRespCells_agree (l : Loc) (c1 c2 : LeaseRevokeRespC) :
    leaseRevokeRespCells (GF := GF) l c1 ⊢ leaseRevokeRespCells l c2 -∗
      ⌜c1.header = c2.header⌝ := by
  unfold leaseRevokeRespCells
  iintro ⟨%ph, H1, Hh⟩ ⟨%ph', H1', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact a1

end defs

open Iris.ProofMode in
instance pbLevelCells_leaseRevokeResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.LeaseRevokeResponse where
  cells l uf n := iprop(∃ c : LeaseRevokeRespC, leaseRevokeRespCells l c ∗ ⌜c.uf = uf ∧ leaseRevokeRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := leaseRevokeRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold leaseRevokeRespSize
    rw [Ha, h1.1, h2.1]

theorem pbCells_leaseRevokeResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.LeaseRevokeResponse l uf n =
      iprop(∃ c : LeaseRevokeRespC, leaseRevokeRespCells l c ∗ ⌜c.uf = uf ∧ leaseRevokeRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*LeaseRevokeResponse` holding exactly `c`.** -/
def leaseRevokeRespRoC (l : Loc) (c : LeaseRevokeRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ leaseRevokeRespSubs l c ∗ pbMsg etcdserverpb.LeaseRevokeResponse l c.uf ∗
    ⌜ufWire leaseRevokeRespSchema c.uf⌝)

instance leaseRevokeRespRoC_persistent (l : Loc) (c : LeaseRevokeRespC) : Persistent (leaseRevokeRespRoC (GF := GF) l c) := by
  unfold leaseRevokeRespRoC; infer_instance

/-- The present sub-messages' size caches fresh, for good. -/
def leaseRevokeRespSubFresh (ph : Loc) (c : LeaseRevokeRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance leaseRevokeRespSubFresh_persistent (ph : Loc) (c : LeaseRevokeRespC) :
    Persistent (leaseRevokeRespSubFresh (GF := GF) ph c) := by
  unfold leaseRevokeRespSubFresh
  rcases c with ⟨_ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbLeaseRevokeRespC`'s
`PbCodecOk` witness). It carries `sync/atomic`'s initialization (persistent, true once the program
runs): the nested `PbModelAppend(b, true)` sizes its sub-messages (`LoadInt32`), and `PbFreshOk`'s append
contract has no `isPkgInit` of its own. -/
def leaseRevokeRespFresh (l : Loc) (c : LeaseRevokeRespC) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
    pbFresh etcdserverpb.LeaseRevokeResponse l c.uf (leaseRevokeRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.LeaseRevokeResponse, go!"Header"] ↦□ ph ∗ leaseRevokeRespSubFresh ph c)

instance leaseRevokeRespFresh_persistent (l : Loc) (c : LeaseRevokeRespC) : Persistent (leaseRevokeRespFresh (GF := GF) l c) := by
  unfold leaseRevokeRespFresh; infer_instance

open Iris.ProofMode in
theorem leaseRevokeRespRoC_cells (l : Loc) (c : LeaseRevokeRespC) :
    leaseRevokeRespRoC (GF := GF) l c ⊢ pbCells etcdserverpb.LeaseRevokeResponse l c.uf (leaseRevokeRespSize c) := by
  rw [pbCells_leaseRevokeResp]
  unfold leaseRevokeRespRoC leaseRevokeRespSubs
  iintro ⟨-, ⟨%ph, #H1, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold leaseRevokeRespCells
    iexists ph
    iframe H1
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*LeaseRevokeResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def leaseRevokeRespOwnP (l : Loc) (c : LeaseRevokeRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseRevokeResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.sizeCache' = sc ∧ ufWire leaseRevokeRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*LeaseRevokeResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def leaseRevokeRespOwnC (l : Loc) (c : LeaseRevokeRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), leaseRevokeRespOwnP l c sc ph)

/-- An owned `*LeaseRevokeResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`; with `sync/atomic`'s
initialization, as `leaseRevokeRespFresh`). -/
def leaseRevokeRespOwnFresh (l : Loc) (c : LeaseRevokeRespC) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
    ∃ ph : Loc, leaseRevokeRespOwnP l c (cacheStore (leaseRevokeRespSize c)) ph ∗ leaseRevokeRespSubFresh ph c)

/-- Any owned `*LeaseRevokeResponse`. -/
def leaseRevokeRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.LeaseRevokeResponse, l ↦ v)

/-- **A `*LeaseRevokeResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages too. -/
def leaseRevokeRespDecSt (l : Loc) (c : LeaseRevokeRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseRevokeResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem leaseRevokeRespDecSt_freeze (l : Loc) (c : LeaseRevokeRespC) (hu : leaseRevokeRespUfValid c) (E : CoPset) :
    leaseRevokeRespDecSt (GF := GF) l c ⊢ |={E}=> leaseRevokeRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold leaseRevokeRespDecSt leaseRevokeRespOwnC leaseRevokeRespOwnP
  iintro ⟨%v, Hl, Hh, HUs, -⟩
  ihave Hh' : |={E}=> optHdr (GF := GF) v.Header' c.header $$ [Hh]
  · cases hh : c.header with
    | none => simp only [optHdrDec, optHdr]; iintro; iexact Hh
    | some h =>
      simp only [optHdrDec, optHdr]
      iapply (hdrDecSt_freeze _ h (hu1 h hh) E)
      iexact Hh
  imod Hh' with Hh
  imodintro
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu0⟩
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem leaseRevokeRespDecSt_any (l : Loc) (c : LeaseRevokeRespC) : leaseRevokeRespDecSt (GF := GF) l c ⊢ leaseRevokeRespAny l := by
  unfold leaseRevokeRespDecSt leaseRevokeRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a present sub-message of `src` merged into `c`'s
(allocated empty if nil), `src`'s unknown fields appended. -/
def leaseRevokeRespMergeC (c src : LeaseRevokeRespC) : LeaseRevokeRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.uf ++ src.uf⟩

theorem leaseRevokeRespMergeC_empty (src : LeaseRevokeRespC) : leaseRevokeRespMergeC leaseRevokeRespEmpty src = src := by
  rcases src with ⟨_ | h, u⟩ <;>
    simp [leaseRevokeRespMergeC, leaseRevokeRespEmpty, hdrMergeC_empty]

/-- **The store of a `LeaseRevokeResponse`** (`Store.lean`): each present sub-message a pointer to its own
store (`hdrTree`), an absent one nil. The unknown fields are not stored (a program's literal
cannot set them). -/
def leaseRevokeRespTree (m : LeaseRevokeRespC) : VTree :=
  .strct etcdserverpb.LeaseRevokeResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty)]
    [optHdrTree m.header]

/-- The levels of a `LeaseRevokeResponse`: its own, and each present sub-message's. -/
def leaseRevokeRespLevels (c : LeaseRevokeRespC) : List (FieldSchema × List w8) :=
  (leaseRevokeRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem leaseRevokeRespLevels_valid (c : LeaseRevokeRespC) :
    (∀ p ∈ leaseRevokeRespLevels c, ufWire p.1 p.2) ↔ leaseRevokeRespUfValid c := by
  rcases c with ⟨_ | h, u⟩ <;> simp [leaseRevokeRespLevels, leaseRevokeRespUfValid]

open Iris.ProofMode in
theorem leaseRevokeRespRoC_valid (l : Loc) (c : LeaseRevokeRespC) : leaseRevokeRespRoC (GF := GF) l c ⊢ ⌜leaseRevokeRespUfValid c⌝ := by
  unfold leaseRevokeRespRoC leaseRevokeRespSubs
  iintro ⟨-, ⟨%ph, -, Hh⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hu, H1⟩

open Iris.ProofMode in
/-- **`LeaseRevokeResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbLeaseRevokeRespM : PbModelC GF where
  ty := etcdserverpb.LeaseRevokeResponse.ty
  M := LeaseRevokeRespC
  ro l m := iprop(∃ c, leaseRevokeRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := leaseRevokeRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseRevokeResponse))
  dec l m := iprop(∃ c, leaseRevokeRespOwnC l c ∗ ⌜id c = m⌝)
  C := LeaseRevokeRespC
  roC := leaseRevokeRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := leaseRevokeRespLevels
  size := leaseRevokeRespSize
  tree := leaseRevokeRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := leaseRevokeRespRoC_valid l c $$ H
    ipureintro
    exact (leaseRevokeRespLevels_valid c).2 Hu
  decC := leaseRevokeRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`LeaseRevokeResponse`'s encoder**: `leaseRevokeRespEnc`, its `enc_ok` the round trip (a theorem: no axiom). -/
def pbLeaseRevokeRespC : PbTypeC GF where
  data := pbLeaseRevokeRespM
  encd := { enc := leaseRevokeRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨leaseRevokeRespDecodeC_enc c ((leaseRevokeRespLevels_valid c).1 hu) hs, leaseRevokeRespEnc_length c⟩ }

/-- **`LeaseRevokeResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbLeaseRevokeRespO : PbOwned (pbLeaseRevokeRespC (GF := GF)) where
  ownC := leaseRevokeRespOwnC
  ownCFresh := leaseRevokeRespOwnFresh
  anyC := leaseRevokeRespAny

@[simp] theorem pbEncC_pbLeaseRevokeRespC (c : LeaseRevokeRespC) : pbEncC (pbLeaseRevokeRespC (GF := GF)) c = leaseRevokeRespEnc c := rfl
@[simp] theorem pbLeaseRevokeRespC_ty : (pbLeaseRevokeRespC (GF := GF)).data.ty = etcdserverpb.LeaseRevokeResponse.ty := rfl
@[simp] theorem pbLeaseRevokeRespC_roC : (pbLeaseRevokeRespC (GF := GF)).data.roC = leaseRevokeRespRoC := rfl
@[simp] theorem pbLeaseRevokeRespC_size : (pbLeaseRevokeRespC (GF := GF)).data.size = leaseRevokeRespSize := rfl
@[simp] theorem pbLeaseRevokeRespC_decC (l : Loc) (c : LeaseRevokeRespC) :
    (pbLeaseRevokeRespC (GF := GF)).data.decC l c = leaseRevokeRespOwnC l c := rfl
@[simp] theorem pbLeaseRevokeRespC_blank (l : Loc) :
    (pbLeaseRevokeRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.LeaseRevokeResponse)) := rfl
theorem pbLeaseRevokeRespC_ufValid (c : LeaseRevokeRespC) :
    (pbLeaseRevokeRespC (GF := GF)).data.ufValid c ↔ leaseRevokeRespUfValid c := leaseRevokeRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `LeaseRevokeResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem leaseRevokeRespOwnC_intro (l : Loc) (v : etcdserverpb.LeaseRevokeResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire leaseRevokeRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      leaseRevokeRespOwnC (GF := GF) l ⟨oh, uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold leaseRevokeRespOwnC leaseRevokeRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
