/-
**`etcdserverpb.HashKVResponse` as a protobuf message type at its wire content** (#37 S4.3 batch I,
2026-12-04; `PbLeaseKeepAliveResponse.lean` with `HashResponse`'s `uint32` before its two `int64`s): a nested instance with one
sub-message, `Header` (`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), and the
scalars `Hash` (`uint32`, as `HashResponse`'s), `CompactRevision`, `HashRevision`, plain values.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashKVResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.HashKVResponse :=
  ⟨etcdserverpb.HashKVResponse.ty⟩

theorem pbSchemaOf_hashKVResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.HashKVResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.HashKVResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-- **The level's visible fields frozen, with its sub-message's frozen fields** (the carrier). -/
def hashKVRespCells (l : Loc) (c : HashKVRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.HashKVResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.HashKVResponse, go!"Hash"] ↦□ c.hash ∗
    l.[etcdserverpb.HashKVResponse, go!"CompactRevision"] ↦□ c.compactRevision ∗
    l.[etcdserverpb.HashKVResponse, go!"HashRevision"] ↦□ c.hashRevision ∗ optHdrFz ph c.header)

/-- **The level's visible fields frozen, with its frozen sub-message.** -/
def hashKVRespSubs (l : Loc) (c : HashKVRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.HashKVResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.HashKVResponse, go!"Hash"] ↦□ c.hash ∗
    l.[etcdserverpb.HashKVResponse, go!"CompactRevision"] ↦□ c.compactRevision ∗
    l.[etcdserverpb.HashKVResponse, go!"HashRevision"] ↦□ c.hashRevision ∗ optHdr ph c.header)

instance hashKVRespCells_persistent (l : Loc) (c : HashKVRespC) :
    Persistent (hashKVRespCells (GF := GF) l c) := by
  unfold hashKVRespCells; infer_instance

instance hashKVRespSubs_persistent (l : Loc) (c : HashKVRespC) :
    Persistent (hashKVRespSubs (GF := GF) l c) := by
  unfold hashKVRespSubs; infer_instance

instance hashKVRespCells_timeless (l : Loc) (c : HashKVRespC) :
    Timeless (hashKVRespCells (GF := GF) l c) := by
  unfold hashKVRespCells; infer_instance

open Iris.ProofMode in
theorem hashKVRespCells_agree (l : Loc) (c1 c2 : HashKVRespC) :
    hashKVRespCells (GF := GF) l c1 ⊢ hashKVRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.hash = c2.hash ∧ c1.compactRevision = c2.compactRevision ∧
        c1.hashRevision = c2.hashRevision⌝ := by
  unfold hashKVRespCells
  iintro ⟨%ph, H1, H4, H2, H3, Hh⟩ ⟨%ph', H1', H4', H2', H3', Hh'⟩
  ihave %e4 := typedPointsto_agree_wand _ _ _ _ _ $$ H4 H4'
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ H2 H2'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact ⟨a1, e4, e2, e3⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_hashKVResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.HashKVResponse where
  cells l uf n := iprop(∃ c : HashKVRespC, hashKVRespCells l c ∗ ⌜c.uf = uf ∧ hashKVRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := hashKVRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold hashKVRespSize
    rw [Ha.1, Ha.2.1, Ha.2.2.1, Ha.2.2.2, h1.1, h2.1]

theorem pbCells_hashKVResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.HashKVResponse l uf n =
      iprop(∃ c : HashKVRespC, hashKVRespCells l c ∗ ⌜c.uf = uf ∧ hashKVRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*HashKVResponse` holding exactly `c`.** -/
def hashKVRespRoC (l : Loc) (c : HashKVRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ hashKVRespSubs l c ∗ pbMsg etcdserverpb.HashKVResponse l c.uf ∗
    ⌜ufWire hashKVRespSchema c.uf⌝)

instance hashKVRespRoC_persistent (l : Loc) (c : HashKVRespC) :
    Persistent (hashKVRespRoC (GF := GF) l c) := by
  unfold hashKVRespRoC; infer_instance

/-- The present sub-message's size cache fresh, for good. -/
def hashKVRespSubFresh (ph : Loc) (c : HashKVRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance hashKVRespSubFresh_persistent (ph : Loc) (c : HashKVRespC) :
    Persistent (hashKVRespSubFresh (GF := GF) ph c) := by
  unfold hashKVRespSubFresh
  rcases c with ⟨_ | _, _, _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-message fresh, for good** (`pbHashKVRespC`'s
`PbCodecOk` witness). -/
def hashKVRespFresh (l : Loc) (c : HashKVRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.HashKVResponse l c.uf (hashKVRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.HashKVResponse, go!"Header"] ↦□ ph ∗ hashKVRespSubFresh ph c)

instance hashKVRespFresh_persistent (l : Loc) (c : HashKVRespC) :
    Persistent (hashKVRespFresh (GF := GF) l c) := by
  unfold hashKVRespFresh; infer_instance

open Iris.ProofMode in
theorem hashKVRespRoC_cells (l : Loc) (c : HashKVRespC) :
    hashKVRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.HashKVResponse l c.uf (hashKVRespSize c) := by
  rw [pbCells_hashKVResp]
  unfold hashKVRespRoC hashKVRespSubs
  iintro ⟨-, ⟨%ph, #H1, #H4, #H2, #H3, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold hashKVRespCells
    iexists ph
    iframe H1 H4 H2 H3
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*HashKVResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def hashKVRespOwnP (l : Loc) (c : HashKVRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.HashKVResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.Hash' = c.hash ∧ v.CompactRevision' = c.compactRevision ∧ v.HashRevision' = c.hashRevision ∧
      v.sizeCache' = sc ∧
      ufWire hashKVRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*HashKVResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def hashKVRespOwnC (l : Loc) (c : HashKVRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), hashKVRespOwnP l c sc ph)

/-- An owned `*HashKVResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def hashKVRespOwnFresh (l : Loc) (c : HashKVRespC) : IProp GF :=
  iprop(∃ ph : Loc, hashKVRespOwnP l c (cacheStore (hashKVRespSize c)) ph ∗ hashKVRespSubFresh ph c)

/-- Any owned `*HashKVResponse`. -/
def hashKVRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.HashKVResponse, l ↦ v)

/-- **A `*HashKVResponse` at `l` holding `c` while it is decoded or merged into**, its sub-message too. -/
def hashKVRespDecSt (l : Loc) (c : HashKVRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.HashKVResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗ ⌜v.Hash' = c.hash ∧ v.CompactRevision' = c.compactRevision ∧
      v.HashRevision' = c.hashRevision⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-message frozen**: the owned object. -/
theorem hashKVRespDecSt_freeze (l : Loc) (c : HashKVRespC) (hu : hashKVRespUfValid c) (E : CoPset) :
    hashKVRespDecSt (GF := GF) l c ⊢ |={E}=> hashKVRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold hashKVRespDecSt hashKVRespOwnC hashKVRespOwnP
  iintro ⟨%v, Hl, Hh, %Hd, HUs, -⟩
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
  · ipureintro; exact ⟨rfl, Hd.1, Hd.2.1, Hd.2.2, rfl, hu0⟩
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem hashKVRespDecSt_any (l : Loc) (c : HashKVRespC) :
    hashKVRespDecSt (GF := GF) l c ⊢ hashKVRespAny l := by
  unfold hashKVRespDecSt hashKVRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if
nil), a non-zero scalar overwrites, `src`'s unknown fields appended. -/
def hashKVRespMergeC (c src : HashKVRespC) : HashKVRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   if src.hash = 0 then c.hash else src.hash,
   if src.compactRevision = 0 then c.compactRevision else src.compactRevision,
   if src.hashRevision = 0 then c.hashRevision else src.hashRevision,
   c.uf ++ src.uf⟩

theorem hashKVRespMergeC_empty (src : HashKVRespC) :
    hashKVRespMergeC hashKVRespEmpty src = src := by
  rcases src with ⟨_ | h, z, x, y, u⟩ <;>
    by_cases hz : z = 0 <;> by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp only [hashKVRespMergeC, hashKVRespEmpty, hdrMergeC_empty, hz, hx, hy, ite_true, ite_false,
      List.nil_append, Option.getD_none] <;>
    (try subst hz) <;> (try subst hx) <;> (try subst hy) <;> rfl

/-- **The store of a `HashKVResponse`** (`Store.lean`): the present `Header` a pointer to its store,
`Hash`, `CompactRevision`, `HashRevision`. The unknown fields are not stored. -/
def hashKVRespTree (m : HashKVRespC) : VTree :=
  .strct etcdserverpb.HashKVResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty), (go!"Hash", go.uint32),
     (go!"CompactRevision", go.int64),
     (go!"HashRevision", go.int64)]
    [optHdrTree m.header, .leaf #m.hash, .leaf #m.compactRevision, .leaf #m.hashRevision]

/-- The levels of a `HashKVResponse`: its own, and its `Header`'s if present. -/
def hashKVRespLevels (c : HashKVRespC) : List (FieldSchema × List w8) :=
  (hashKVRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem hashKVRespLevels_valid (c : HashKVRespC) :
    (∀ p ∈ hashKVRespLevels c, ufWire p.1 p.2) ↔ hashKVRespUfValid c := by
  rcases c with ⟨_ | h, z, x, y, u⟩ <;> simp [hashKVRespLevels, hashKVRespUfValid]

open Iris.ProofMode in
theorem hashKVRespRoC_valid (l : Loc) (c : HashKVRespC) :
    hashKVRespRoC (GF := GF) l c ⊢ ⌜hashKVRespUfValid c⌝ := by
  unfold hashKVRespRoC hashKVRespSubs
  iintro ⟨-, ⟨%ph, -, -, -, -, Hh⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hu, H1⟩

open Iris.ProofMode in
/-- **`HashKVResponse` at its wire content: the data** (no axiom). Its model is its content; it
every content marshals. -/
def pbHashKVRespM : PbModelC GF where
  ty := etcdserverpb.HashKVResponse.ty
  M := HashKVRespC
  ro l m := iprop(∃ c, hashKVRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := hashKVRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.HashKVResponse))
  dec l m := iprop(∃ c, hashKVRespOwnC l c ∗ ⌜id c = m⌝)
  C := HashKVRespC
  roC := hashKVRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := hashKVRespLevels
  size := hashKVRespSize
  tree := hashKVRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := hashKVRespRoC_valid l c $$ H
    ipureintro
    exact (hashKVRespLevels_valid c).2 Hu
  decC := hashKVRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`HashKVResponse`'s encoder**: `hashKVRespEnc`, its `enc_ok` the round trip (a theorem: no
axiom). -/
def pbHashKVRespC : PbTypeC GF where
  data := pbHashKVRespM
  encd := { enc := hashKVRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨hashKVRespDecodeC_enc c ((hashKVRespLevels_valid c).1 hu) hs,
                hashKVRespEnc_length c⟩ }

/-- **`HashKVResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbHashKVRespO : PbOwned (pbHashKVRespC (GF := GF)) where
  ownC := hashKVRespOwnC
  ownCFresh := hashKVRespOwnFresh
  anyC := hashKVRespAny

@[simp] theorem pbEncC_pbHashKVRespC (c : HashKVRespC) :
    pbEncC (pbHashKVRespC (GF := GF)) c = hashKVRespEnc c := rfl
@[simp] theorem pbHashKVRespC_ty :
    (pbHashKVRespC (GF := GF)).data.ty = etcdserverpb.HashKVResponse.ty := rfl
@[simp] theorem pbHashKVRespC_roC : (pbHashKVRespC (GF := GF)).data.roC = hashKVRespRoC := rfl
@[simp] theorem pbHashKVRespC_size : (pbHashKVRespC (GF := GF)).data.size = hashKVRespSize := rfl
@[simp] theorem pbHashKVRespC_decC (l : Loc) (c : HashKVRespC) :
    (pbHashKVRespC (GF := GF)).data.decC l c = hashKVRespOwnC l c := rfl
@[simp] theorem pbHashKVRespC_blank (l : Loc) :
    (pbHashKVRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.HashKVResponse)) := rfl
theorem pbHashKVRespC_ufValid (c : HashKVRespC) :
    (pbHashKVRespC (GF := GF)).data.ufValid c ↔ hashKVRespUfValid c := hashKVRespLevels_valid c
open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `HashKVResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem hashKVRespOwnC_intro (l : Loc) (v : etcdserverpb.HashKVResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire hashKVRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      hashKVRespOwnC (GF := GF) l ⟨oh, v.Hash', v.CompactRevision', v.HashRevision', uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold hashKVRespOwnC hashKVRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
