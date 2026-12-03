/-
**`etcdserverpb.LeaseCheckpointResponse` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03;
by the S4.1 recipe, from `PbPutResponse.lean` with its `PrevKv` removed): a nested instance with one
sub-message, `Header` (`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), in
the frozen message and in the owned one alike; the decoder and `Clone` freeze it before handing the
message out. The carrier, witness, owned and decoded objects are `PutResponse`'s with one sub-message
(`PbPutResponse.lean`'s header); `optHdr`, `hdrFz`, `optHdrFz`, `optHdrDec` are that file's.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseCheckpointResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.LeaseCheckpointResponse :=
  ⟨etcdserverpb.LeaseCheckpointResponse.ty⟩

theorem pbSchemaOf_leaseCheckpointResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.LeaseCheckpointResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.LeaseCheckpointResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def leaseCheckpointRespCells (l : Loc) (c : LeaseCheckpointRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.LeaseCheckpointResponse, go!"Header"] ↦□ ph ∗ optHdrFz ph c.header)

/-- **The level's pointer fields frozen, with its frozen sub-messages.** -/
def leaseCheckpointRespSubs (l : Loc) (c : LeaseCheckpointRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.LeaseCheckpointResponse, go!"Header"] ↦□ ph ∗ optHdr ph c.header)

instance leaseCheckpointRespCells_persistent (l : Loc) (c : LeaseCheckpointRespC) : Persistent (leaseCheckpointRespCells (GF := GF) l c) := by
  unfold leaseCheckpointRespCells; infer_instance

instance leaseCheckpointRespSubs_persistent (l : Loc) (c : LeaseCheckpointRespC) : Persistent (leaseCheckpointRespSubs (GF := GF) l c) := by
  unfold leaseCheckpointRespSubs; infer_instance

instance leaseCheckpointRespCells_timeless (l : Loc) (c : LeaseCheckpointRespC) : Timeless (leaseCheckpointRespCells (GF := GF) l c) := by
  unfold leaseCheckpointRespCells; infer_instance

open Iris.ProofMode in
theorem leaseCheckpointRespCells_agree (l : Loc) (c1 c2 : LeaseCheckpointRespC) :
    leaseCheckpointRespCells (GF := GF) l c1 ⊢ leaseCheckpointRespCells l c2 -∗
      ⌜c1.header = c2.header⌝ := by
  unfold leaseCheckpointRespCells
  iintro ⟨%ph, H1, Hh⟩ ⟨%ph', H1', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact a1

end defs

open Iris.ProofMode in
instance pbLevelCells_leaseCheckpointResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.LeaseCheckpointResponse where
  cells l uf n := iprop(∃ c : LeaseCheckpointRespC, leaseCheckpointRespCells l c ∗ ⌜c.uf = uf ∧ leaseCheckpointRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := leaseCheckpointRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold leaseCheckpointRespSize
    rw [Ha, h1.1, h2.1]

theorem pbCells_leaseCheckpointResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.LeaseCheckpointResponse l uf n =
      iprop(∃ c : LeaseCheckpointRespC, leaseCheckpointRespCells l c ∗ ⌜c.uf = uf ∧ leaseCheckpointRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*LeaseCheckpointResponse` holding exactly `c`.** -/
def leaseCheckpointRespRoC (l : Loc) (c : LeaseCheckpointRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ leaseCheckpointRespSubs l c ∗ pbMsg etcdserverpb.LeaseCheckpointResponse l c.uf ∗
    ⌜ufWire leaseCheckpointRespSchema c.uf⌝)

instance leaseCheckpointRespRoC_persistent (l : Loc) (c : LeaseCheckpointRespC) : Persistent (leaseCheckpointRespRoC (GF := GF) l c) := by
  unfold leaseCheckpointRespRoC; infer_instance

/-- The present sub-messages' size caches fresh, for good. -/
def leaseCheckpointRespSubFresh (ph : Loc) (c : LeaseCheckpointRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance leaseCheckpointRespSubFresh_persistent (ph : Loc) (c : LeaseCheckpointRespC) :
    Persistent (leaseCheckpointRespSubFresh (GF := GF) ph c) := by
  unfold leaseCheckpointRespSubFresh
  rcases c with ⟨_ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbLeaseCheckpointRespC`'s
`PbCodecOk` witness). -/
def leaseCheckpointRespFresh (l : Loc) (c : LeaseCheckpointRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.LeaseCheckpointResponse l c.uf (leaseCheckpointRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.LeaseCheckpointResponse, go!"Header"] ↦□ ph ∗ leaseCheckpointRespSubFresh ph c)

instance leaseCheckpointRespFresh_persistent (l : Loc) (c : LeaseCheckpointRespC) : Persistent (leaseCheckpointRespFresh (GF := GF) l c) := by
  unfold leaseCheckpointRespFresh; infer_instance

open Iris.ProofMode in
theorem leaseCheckpointRespRoC_cells (l : Loc) (c : LeaseCheckpointRespC) :
    leaseCheckpointRespRoC (GF := GF) l c ⊢ pbCells etcdserverpb.LeaseCheckpointResponse l c.uf (leaseCheckpointRespSize c) := by
  rw [pbCells_leaseCheckpointResp]
  unfold leaseCheckpointRespRoC leaseCheckpointRespSubs
  iintro ⟨-, ⟨%ph, #H1, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold leaseCheckpointRespCells
    iexists ph
    iframe H1
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*LeaseCheckpointResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def leaseCheckpointRespOwnP (l : Loc) (c : LeaseCheckpointRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseCheckpointResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.sizeCache' = sc ∧ ufWire leaseCheckpointRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*LeaseCheckpointResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def leaseCheckpointRespOwnC (l : Loc) (c : LeaseCheckpointRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), leaseCheckpointRespOwnP l c sc ph)

/-- An owned `*LeaseCheckpointResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def leaseCheckpointRespOwnFresh (l : Loc) (c : LeaseCheckpointRespC) : IProp GF :=
  iprop(∃ ph : Loc, leaseCheckpointRespOwnP l c (cacheStore (leaseCheckpointRespSize c)) ph ∗ leaseCheckpointRespSubFresh ph c)

/-- Any owned `*LeaseCheckpointResponse`. -/
def leaseCheckpointRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.LeaseCheckpointResponse, l ↦ v)

/-- **A `*LeaseCheckpointResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages too. -/
def leaseCheckpointRespDecSt (l : Loc) (c : LeaseCheckpointRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseCheckpointResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem leaseCheckpointRespDecSt_freeze (l : Loc) (c : LeaseCheckpointRespC) (hu : leaseCheckpointRespUfValid c) (E : CoPset) :
    leaseCheckpointRespDecSt (GF := GF) l c ⊢ |={E}=> leaseCheckpointRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold leaseCheckpointRespDecSt leaseCheckpointRespOwnC leaseCheckpointRespOwnP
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
theorem leaseCheckpointRespDecSt_any (l : Loc) (c : LeaseCheckpointRespC) : leaseCheckpointRespDecSt (GF := GF) l c ⊢ leaseCheckpointRespAny l := by
  unfold leaseCheckpointRespDecSt leaseCheckpointRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a present sub-message of `src` merged into `c`'s
(allocated empty if nil), `src`'s unknown fields appended. -/
def leaseCheckpointRespMergeC (c src : LeaseCheckpointRespC) : LeaseCheckpointRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.uf ++ src.uf⟩

theorem leaseCheckpointRespMergeC_empty (src : LeaseCheckpointRespC) : leaseCheckpointRespMergeC leaseCheckpointRespEmpty src = src := by
  rcases src with ⟨_ | h, u⟩ <;>
    simp [leaseCheckpointRespMergeC, leaseCheckpointRespEmpty, hdrMergeC_empty]

/-- **The store of a `LeaseCheckpointResponse`** (`Store.lean`): each present sub-message a pointer to its own
store (`hdrTree`), an absent one nil. The unknown fields are not stored (a program's literal
cannot set them). -/
def leaseCheckpointRespTree (m : LeaseCheckpointRespC) : VTree :=
  .strct etcdserverpb.LeaseCheckpointResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty)]
    [optHdrTree m.header]

/-- The levels of a `LeaseCheckpointResponse`: its own, and each present sub-message's. -/
def leaseCheckpointRespLevels (c : LeaseCheckpointRespC) : List (FieldSchema × List w8) :=
  (leaseCheckpointRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem leaseCheckpointRespLevels_valid (c : LeaseCheckpointRespC) :
    (∀ p ∈ leaseCheckpointRespLevels c, ufWire p.1 p.2) ↔ leaseCheckpointRespUfValid c := by
  rcases c with ⟨_ | h, u⟩ <;> simp [leaseCheckpointRespLevels, leaseCheckpointRespUfValid]

open Iris.ProofMode in
theorem leaseCheckpointRespRoC_valid (l : Loc) (c : LeaseCheckpointRespC) : leaseCheckpointRespRoC (GF := GF) l c ⊢ ⌜leaseCheckpointRespUfValid c⌝ := by
  unfold leaseCheckpointRespRoC leaseCheckpointRespSubs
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
/-- **`LeaseCheckpointResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbLeaseCheckpointRespM : PbModelC GF where
  ty := etcdserverpb.LeaseCheckpointResponse.ty
  M := LeaseCheckpointRespC
  ro l m := iprop(∃ c, leaseCheckpointRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := leaseCheckpointRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseCheckpointResponse))
  dec l m := iprop(∃ c, leaseCheckpointRespOwnC l c ∗ ⌜id c = m⌝)
  C := LeaseCheckpointRespC
  roC := leaseCheckpointRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := leaseCheckpointRespLevels
  size := leaseCheckpointRespSize
  tree := leaseCheckpointRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := leaseCheckpointRespRoC_valid l c $$ H
    ipureintro
    exact (leaseCheckpointRespLevels_valid c).2 Hu
  decC := leaseCheckpointRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`LeaseCheckpointResponse`'s encoder**: `leaseCheckpointRespEnc`, its `enc_ok` the round trip (a theorem: no axiom). -/
def pbLeaseCheckpointRespC : PbTypeC GF where
  data := pbLeaseCheckpointRespM
  encd := { enc := leaseCheckpointRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨leaseCheckpointRespDecodeC_enc c ((leaseCheckpointRespLevels_valid c).1 hu) hs, leaseCheckpointRespEnc_length c⟩ }

/-- **`LeaseCheckpointResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbLeaseCheckpointRespO : PbOwned (pbLeaseCheckpointRespC (GF := GF)) where
  ownC := leaseCheckpointRespOwnC
  ownCFresh := leaseCheckpointRespOwnFresh
  anyC := leaseCheckpointRespAny

@[simp] theorem pbEncC_pbLeaseCheckpointRespC (c : LeaseCheckpointRespC) : pbEncC (pbLeaseCheckpointRespC (GF := GF)) c = leaseCheckpointRespEnc c := rfl
@[simp] theorem pbLeaseCheckpointRespC_ty : (pbLeaseCheckpointRespC (GF := GF)).data.ty = etcdserverpb.LeaseCheckpointResponse.ty := rfl
@[simp] theorem pbLeaseCheckpointRespC_roC : (pbLeaseCheckpointRespC (GF := GF)).data.roC = leaseCheckpointRespRoC := rfl
@[simp] theorem pbLeaseCheckpointRespC_size : (pbLeaseCheckpointRespC (GF := GF)).data.size = leaseCheckpointRespSize := rfl
@[simp] theorem pbLeaseCheckpointRespC_decC (l : Loc) (c : LeaseCheckpointRespC) :
    (pbLeaseCheckpointRespC (GF := GF)).data.decC l c = leaseCheckpointRespOwnC l c := rfl
@[simp] theorem pbLeaseCheckpointRespC_blank (l : Loc) :
    (pbLeaseCheckpointRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.LeaseCheckpointResponse)) := rfl
theorem pbLeaseCheckpointRespC_ufValid (c : LeaseCheckpointRespC) :
    (pbLeaseCheckpointRespC (GF := GF)).data.ufValid c ↔ leaseCheckpointRespUfValid c := leaseCheckpointRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `LeaseCheckpointResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem leaseCheckpointRespOwnC_intro (l : Loc) (v : etcdserverpb.LeaseCheckpointResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire leaseCheckpointRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      leaseCheckpointRespOwnC (GF := GF) l ⟨oh, uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold leaseCheckpointRespOwnC leaseCheckpointRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
