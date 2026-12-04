/-
**`etcdserverpb.LeaseKeepAliveResponse` as a protobuf message type at its wire content** (#37 S4.3 batch B,
2026-12-03; by the S4.1 recipe, `PbLeaseGrantResponse.lean` without its string): a nested instance with one
sub-message, `Header` (`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), and the
scalars `ID`, `TTL`, plain values.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.LeaseKeepAliveResponse :=
  ⟨etcdserverpb.LeaseKeepAliveResponse.ty⟩

theorem pbSchemaOf_leaseKeepAliveResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.LeaseKeepAliveResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.LeaseKeepAliveResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def leaseKeepAliveRespCells (l : Loc) (c : LeaseKeepAliveRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.LeaseKeepAliveResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.LeaseKeepAliveResponse, go!"ID"] ↦□ c.id ∗
    l.[etcdserverpb.LeaseKeepAliveResponse, go!"TTL"] ↦□ c.ttl ∗ optHdrFz ph c.header)

/-- **The level's visible fields frozen, with its frozen sub-message.** -/
def leaseKeepAliveRespSubs (l : Loc) (c : LeaseKeepAliveRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.LeaseKeepAliveResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.LeaseKeepAliveResponse, go!"ID"] ↦□ c.id ∗
    l.[etcdserverpb.LeaseKeepAliveResponse, go!"TTL"] ↦□ c.ttl ∗ optHdr ph c.header)

instance leaseKeepAliveRespCells_persistent (l : Loc) (c : LeaseKeepAliveRespC) :
    Persistent (leaseKeepAliveRespCells (GF := GF) l c) := by
  unfold leaseKeepAliveRespCells; infer_instance

instance leaseKeepAliveRespSubs_persistent (l : Loc) (c : LeaseKeepAliveRespC) :
    Persistent (leaseKeepAliveRespSubs (GF := GF) l c) := by
  unfold leaseKeepAliveRespSubs; infer_instance

instance leaseKeepAliveRespCells_timeless (l : Loc) (c : LeaseKeepAliveRespC) :
    Timeless (leaseKeepAliveRespCells (GF := GF) l c) := by
  unfold leaseKeepAliveRespCells; infer_instance

open Iris.ProofMode in
theorem leaseKeepAliveRespCells_agree (l : Loc) (c1 c2 : LeaseKeepAliveRespC) :
    leaseKeepAliveRespCells (GF := GF) l c1 ⊢ leaseKeepAliveRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.id = c2.id ∧ c1.ttl = c2.ttl⌝ := by
  unfold leaseKeepAliveRespCells
  iintro ⟨%ph, H1, H2, H3, Hh⟩ ⟨%ph', H1', H2', H3', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ H2 H2'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact ⟨a1, e2, e3⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_leaseKeepAliveResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.LeaseKeepAliveResponse where
  cells l uf n := iprop(∃ c : LeaseKeepAliveRespC, leaseKeepAliveRespCells l c ∗ ⌜c.uf = uf ∧ leaseKeepAliveRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := leaseKeepAliveRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold leaseKeepAliveRespSize
    rw [Ha.1, Ha.2.1, Ha.2.2, h1.1, h2.1]

theorem pbCells_leaseKeepAliveResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.LeaseKeepAliveResponse l uf n =
      iprop(∃ c : LeaseKeepAliveRespC, leaseKeepAliveRespCells l c ∗ ⌜c.uf = uf ∧ leaseKeepAliveRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*LeaseKeepAliveResponse` holding exactly `c`.** -/
def leaseKeepAliveRespRoC (l : Loc) (c : LeaseKeepAliveRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ leaseKeepAliveRespSubs l c ∗ pbMsg etcdserverpb.LeaseKeepAliveResponse l c.uf ∗
    ⌜ufWire leaseKeepAliveRespSchema c.uf⌝)

instance leaseKeepAliveRespRoC_persistent (l : Loc) (c : LeaseKeepAliveRespC) :
    Persistent (leaseKeepAliveRespRoC (GF := GF) l c) := by
  unfold leaseKeepAliveRespRoC; infer_instance

/-- The present sub-message's size cache fresh, for good. -/
def leaseKeepAliveRespSubFresh (ph : Loc) (c : LeaseKeepAliveRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance leaseKeepAliveRespSubFresh_persistent (ph : Loc) (c : LeaseKeepAliveRespC) :
    Persistent (leaseKeepAliveRespSubFresh (GF := GF) ph c) := by
  unfold leaseKeepAliveRespSubFresh
  rcases c with ⟨_ | _, _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-message fresh, for good** (`pbLeaseKeepAliveRespC`'s
`PbCodecOk` witness). -/
def leaseKeepAliveRespFresh (l : Loc) (c : LeaseKeepAliveRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.LeaseKeepAliveResponse l c.uf (leaseKeepAliveRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.LeaseKeepAliveResponse, go!"Header"] ↦□ ph ∗ leaseKeepAliveRespSubFresh ph c)

instance leaseKeepAliveRespFresh_persistent (l : Loc) (c : LeaseKeepAliveRespC) :
    Persistent (leaseKeepAliveRespFresh (GF := GF) l c) := by
  unfold leaseKeepAliveRespFresh; infer_instance

open Iris.ProofMode in
theorem leaseKeepAliveRespRoC_cells (l : Loc) (c : LeaseKeepAliveRespC) :
    leaseKeepAliveRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.LeaseKeepAliveResponse l c.uf (leaseKeepAliveRespSize c) := by
  rw [pbCells_leaseKeepAliveResp]
  unfold leaseKeepAliveRespRoC leaseKeepAliveRespSubs
  iintro ⟨-, ⟨%ph, #H1, #H2, #H3, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold leaseKeepAliveRespCells
    iexists ph
    iframe H1 H2 H3
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*LeaseKeepAliveResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def leaseKeepAliveRespOwnP (l : Loc) (c : LeaseKeepAliveRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseKeepAliveResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.ID' = c.id ∧ v.TTL' = c.ttl ∧ v.sizeCache' = sc ∧
      ufWire leaseKeepAliveRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*LeaseKeepAliveResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def leaseKeepAliveRespOwnC (l : Loc) (c : LeaseKeepAliveRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), leaseKeepAliveRespOwnP l c sc ph)

/-- An owned `*LeaseKeepAliveResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def leaseKeepAliveRespOwnFresh (l : Loc) (c : LeaseKeepAliveRespC) : IProp GF :=
  iprop(∃ ph : Loc, leaseKeepAliveRespOwnP l c (cacheStore (leaseKeepAliveRespSize c)) ph ∗ leaseKeepAliveRespSubFresh ph c)

/-- Any owned `*LeaseKeepAliveResponse`. -/
def leaseKeepAliveRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.LeaseKeepAliveResponse, l ↦ v)

/-- **A `*LeaseKeepAliveResponse` at `l` holding `c` while it is decoded or merged into**, its sub-message too. -/
def leaseKeepAliveRespDecSt (l : Loc) (c : LeaseKeepAliveRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseKeepAliveResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗ ⌜v.ID' = c.id ∧ v.TTL' = c.ttl⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-message frozen**: the owned object. -/
theorem leaseKeepAliveRespDecSt_freeze (l : Loc) (c : LeaseKeepAliveRespC) (hu : leaseKeepAliveRespUfValid c) (E : CoPset) :
    leaseKeepAliveRespDecSt (GF := GF) l c ⊢ |={E}=> leaseKeepAliveRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold leaseKeepAliveRespDecSt leaseKeepAliveRespOwnC leaseKeepAliveRespOwnP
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
  · ipureintro; exact ⟨rfl, Hd.1, Hd.2, rfl, hu0⟩
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem leaseKeepAliveRespDecSt_any (l : Loc) (c : LeaseKeepAliveRespC) :
    leaseKeepAliveRespDecSt (GF := GF) l c ⊢ leaseKeepAliveRespAny l := by
  unfold leaseKeepAliveRespDecSt leaseKeepAliveRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if
nil), a non-zero scalar overwrites, `src`'s unknown fields appended. -/
def leaseKeepAliveRespMergeC (c src : LeaseKeepAliveRespC) : LeaseKeepAliveRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   if src.id = 0 then c.id else src.id,
   if src.ttl = 0 then c.ttl else src.ttl,
   c.uf ++ src.uf⟩

theorem leaseKeepAliveRespMergeC_empty (src : LeaseKeepAliveRespC) :
    leaseKeepAliveRespMergeC leaseKeepAliveRespEmpty src = src := by
  rcases src with ⟨_ | h, x, y, u⟩ <;>
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp only [leaseKeepAliveRespMergeC, leaseKeepAliveRespEmpty, hdrMergeC_empty, hx, hy, ite_true, ite_false,
      List.nil_append, Option.getD_none] <;>
    (try subst hx) <;> (try subst hy) <;> rfl

/-- **The store of a `LeaseKeepAliveResponse`** (`Store.lean`): the present `Header` a pointer to its store,
`ID`, `TTL`. The unknown fields are not stored. -/
def leaseKeepAliveRespTree (m : LeaseKeepAliveRespC) : VTree :=
  .strct etcdserverpb.LeaseKeepAliveResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty), (go!"ID", go.int64),
     (go!"TTL", go.int64)]
    [optHdrTree m.header, .leaf #m.id, .leaf #m.ttl]

/-- The levels of a `LeaseKeepAliveResponse`: its own, and its `Header`'s if present. -/
def leaseKeepAliveRespLevels (c : LeaseKeepAliveRespC) : List (FieldSchema × List w8) :=
  (leaseKeepAliveRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem leaseKeepAliveRespLevels_valid (c : LeaseKeepAliveRespC) :
    (∀ p ∈ leaseKeepAliveRespLevels c, ufWire p.1 p.2) ↔ leaseKeepAliveRespUfValid c := by
  rcases c with ⟨_ | h, x, y, u⟩ <;> simp [leaseKeepAliveRespLevels, leaseKeepAliveRespUfValid]

open Iris.ProofMode in
theorem leaseKeepAliveRespRoC_valid (l : Loc) (c : LeaseKeepAliveRespC) :
    leaseKeepAliveRespRoC (GF := GF) l c ⊢ ⌜leaseKeepAliveRespUfValid c⌝ := by
  unfold leaseKeepAliveRespRoC leaseKeepAliveRespSubs
  iintro ⟨-, ⟨%ph, -, -, -, Hh⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hu, H1⟩

open Iris.ProofMode in
/-- **`LeaseKeepAliveResponse` at its wire content: the data** (no axiom). Its model is its content; it
every content marshals. -/
def pbLeaseKeepAliveRespM : PbModelC GF where
  ty := etcdserverpb.LeaseKeepAliveResponse.ty
  M := LeaseKeepAliveRespC
  ro l m := iprop(∃ c, leaseKeepAliveRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := leaseKeepAliveRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseKeepAliveResponse))
  dec l m := iprop(∃ c, leaseKeepAliveRespOwnC l c ∗ ⌜id c = m⌝)
  C := LeaseKeepAliveRespC
  roC := leaseKeepAliveRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := leaseKeepAliveRespLevels
  size := leaseKeepAliveRespSize
  tree := leaseKeepAliveRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := leaseKeepAliveRespRoC_valid l c $$ H
    ipureintro
    exact (leaseKeepAliveRespLevels_valid c).2 Hu
  decC := leaseKeepAliveRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`LeaseKeepAliveResponse`'s encoder**: `leaseKeepAliveRespEnc`, its `enc_ok` the round trip (a theorem: no
axiom). -/
def pbLeaseKeepAliveRespC : PbTypeC GF where
  data := pbLeaseKeepAliveRespM
  encd := { enc := leaseKeepAliveRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨leaseKeepAliveRespDecodeC_enc c ((leaseKeepAliveRespLevels_valid c).1 hu) hs,
                leaseKeepAliveRespEnc_length c⟩ }

/-- **`LeaseKeepAliveResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbLeaseKeepAliveRespO : PbOwned (pbLeaseKeepAliveRespC (GF := GF)) where
  ownC := leaseKeepAliveRespOwnC
  ownCFresh := leaseKeepAliveRespOwnFresh
  anyC := leaseKeepAliveRespAny

@[simp] theorem pbEncC_pbLeaseKeepAliveRespC (c : LeaseKeepAliveRespC) :
    pbEncC (pbLeaseKeepAliveRespC (GF := GF)) c = leaseKeepAliveRespEnc c := rfl
@[simp] theorem pbLeaseKeepAliveRespC_ty :
    (pbLeaseKeepAliveRespC (GF := GF)).data.ty = etcdserverpb.LeaseKeepAliveResponse.ty := rfl
@[simp] theorem pbLeaseKeepAliveRespC_roC : (pbLeaseKeepAliveRespC (GF := GF)).data.roC = leaseKeepAliveRespRoC := rfl
@[simp] theorem pbLeaseKeepAliveRespC_size : (pbLeaseKeepAliveRespC (GF := GF)).data.size = leaseKeepAliveRespSize := rfl
@[simp] theorem pbLeaseKeepAliveRespC_decC (l : Loc) (c : LeaseKeepAliveRespC) :
    (pbLeaseKeepAliveRespC (GF := GF)).data.decC l c = leaseKeepAliveRespOwnC l c := rfl
@[simp] theorem pbLeaseKeepAliveRespC_blank (l : Loc) :
    (pbLeaseKeepAliveRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.LeaseKeepAliveResponse)) := rfl
theorem pbLeaseKeepAliveRespC_ufValid (c : LeaseKeepAliveRespC) :
    (pbLeaseKeepAliveRespC (GF := GF)).data.ufValid c ↔ leaseKeepAliveRespUfValid c := leaseKeepAliveRespLevels_valid c
open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `LeaseKeepAliveResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem leaseKeepAliveRespOwnC_intro (l : Loc) (v : etcdserverpb.LeaseKeepAliveResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire leaseKeepAliveRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      leaseKeepAliveRespOwnC (GF := GF) l ⟨oh, v.ID', v.TTL', uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold leaseKeepAliveRespOwnC leaseKeepAliveRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
