/-
**`etcdserverpb.LeaseGrantResponse` as a protobuf message type at its wire content** (#37 S4.3 batch B,
2026-12-03; by the S4.1 recipe, from `PbCompactionResponse.lean` with three scalar fields added as
`PbRangeResponse.lean`'s `More`/`Count`): a nested instance with one sub-message, `Header`
(`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), and the scalars `ID`, `TTL`
and the string `Error`, plain values (a Go string is immutable: its field's points-to is all of it). The
first type with a proto3 `string`: a content **marshals** iff its string is valid UTF-8 (`pbcodec`'s
`utf8Valid`), the decoder refuses any other (`PbLeaseGrantResponseWire.lean`'s header).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseGrantResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.LeaseGrantResponse :=
  ⟨etcdserverpb.LeaseGrantResponse.ty⟩

theorem pbSchemaOf_leaseGrantResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.LeaseGrantResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.LeaseGrantResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-- **The level's visible fields frozen, with its sub-message's frozen fields** (the carrier). -/
def leaseGrantRespCells (l : Loc) (c : LeaseGrantRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.LeaseGrantResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.LeaseGrantResponse, go!"ID"] ↦□ c.id ∗
    l.[etcdserverpb.LeaseGrantResponse, go!"TTL"] ↦□ c.ttl ∗
    l.[etcdserverpb.LeaseGrantResponse, go!"Error"] ↦□ c.error ∗ optHdrFz ph c.header)

/-- **The level's visible fields frozen, with its frozen sub-message.** -/
def leaseGrantRespSubs (l : Loc) (c : LeaseGrantRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.LeaseGrantResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.LeaseGrantResponse, go!"ID"] ↦□ c.id ∗
    l.[etcdserverpb.LeaseGrantResponse, go!"TTL"] ↦□ c.ttl ∗
    l.[etcdserverpb.LeaseGrantResponse, go!"Error"] ↦□ c.error ∗ optHdr ph c.header)

instance leaseGrantRespCells_persistent (l : Loc) (c : LeaseGrantRespC) :
    Persistent (leaseGrantRespCells (GF := GF) l c) := by
  unfold leaseGrantRespCells; infer_instance

instance leaseGrantRespSubs_persistent (l : Loc) (c : LeaseGrantRespC) :
    Persistent (leaseGrantRespSubs (GF := GF) l c) := by
  unfold leaseGrantRespSubs; infer_instance

instance leaseGrantRespCells_timeless (l : Loc) (c : LeaseGrantRespC) :
    Timeless (leaseGrantRespCells (GF := GF) l c) := by
  unfold leaseGrantRespCells; infer_instance

open Iris.ProofMode in
theorem leaseGrantRespCells_agree (l : Loc) (c1 c2 : LeaseGrantRespC) :
    leaseGrantRespCells (GF := GF) l c1 ⊢ leaseGrantRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.id = c2.id ∧ c1.ttl = c2.ttl ∧ c1.error = c2.error⌝ := by
  unfold leaseGrantRespCells
  iintro ⟨%ph, H1, H2, H3, H4, Hh⟩ ⟨%ph', H1', H2', H3', H4', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ H2 H2'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  ihave %e4 := typedPointsto_agree_wand _ _ _ _ _ $$ H4 H4'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact ⟨a1, e2, e3, e4⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_leaseGrantResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.LeaseGrantResponse where
  cells l uf n := iprop(∃ c : LeaseGrantRespC, leaseGrantRespCells l c ∗ ⌜c.uf = uf ∧ leaseGrantRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := leaseGrantRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold leaseGrantRespSize
    rw [Ha.1, Ha.2.1, Ha.2.2.1, Ha.2.2.2, h1.1, h2.1]

theorem pbCells_leaseGrantResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.LeaseGrantResponse l uf n =
      iprop(∃ c : LeaseGrantRespC, leaseGrantRespCells l c ∗ ⌜c.uf = uf ∧ leaseGrantRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*LeaseGrantResponse` holding exactly `c`.** -/
def leaseGrantRespRoC (l : Loc) (c : LeaseGrantRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ leaseGrantRespSubs l c ∗ pbMsg etcdserverpb.LeaseGrantResponse l c.uf ∗
    ⌜ufWire leaseGrantRespSchema c.uf⌝)

instance leaseGrantRespRoC_persistent (l : Loc) (c : LeaseGrantRespC) :
    Persistent (leaseGrantRespRoC (GF := GF) l c) := by
  unfold leaseGrantRespRoC; infer_instance

/-- The present sub-message's size cache fresh, for good. -/
def leaseGrantRespSubFresh (ph : Loc) (c : LeaseGrantRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance leaseGrantRespSubFresh_persistent (ph : Loc) (c : LeaseGrantRespC) :
    Persistent (leaseGrantRespSubFresh (GF := GF) ph c) := by
  unfold leaseGrantRespSubFresh
  rcases c with ⟨_ | _, _, _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-message fresh, for good** (`pbLeaseGrantRespC`'s
`PbCodecOk` witness), with `sync/atomic`'s initialization (as `compactRespFresh`). -/
def leaseGrantRespFresh (l : Loc) (c : LeaseGrantRespC) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
    pbFresh etcdserverpb.LeaseGrantResponse l c.uf (leaseGrantRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.LeaseGrantResponse, go!"Header"] ↦□ ph ∗ leaseGrantRespSubFresh ph c)

instance leaseGrantRespFresh_persistent (l : Loc) (c : LeaseGrantRespC) :
    Persistent (leaseGrantRespFresh (GF := GF) l c) := by
  unfold leaseGrantRespFresh; infer_instance

open Iris.ProofMode in
theorem leaseGrantRespRoC_cells (l : Loc) (c : LeaseGrantRespC) :
    leaseGrantRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.LeaseGrantResponse l c.uf (leaseGrantRespSize c) := by
  rw [pbCells_leaseGrantResp]
  unfold leaseGrantRespRoC leaseGrantRespSubs
  iintro ⟨-, ⟨%ph, #H1, #H2, #H3, #H4, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold leaseGrantRespCells
    iexists ph
    iframe H1 H2 H3 H4
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*LeaseGrantResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def leaseGrantRespOwnP (l : Loc) (c : LeaseGrantRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseGrantResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.ID' = c.id ∧ v.TTL' = c.ttl ∧ v.Error' = c.error ∧ v.sizeCache' = sc ∧
      ufWire leaseGrantRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*LeaseGrantResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def leaseGrantRespOwnC (l : Loc) (c : LeaseGrantRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), leaseGrantRespOwnP l c sc ph)

/-- An owned `*LeaseGrantResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def leaseGrantRespOwnFresh (l : Loc) (c : LeaseGrantRespC) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
    ∃ ph : Loc, leaseGrantRespOwnP l c (cacheStore (leaseGrantRespSize c)) ph ∗ leaseGrantRespSubFresh ph c)

/-- Any owned `*LeaseGrantResponse`. -/
def leaseGrantRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.LeaseGrantResponse, l ↦ v)

/-- **A `*LeaseGrantResponse` at `l` holding `c` while it is decoded or merged into**, its sub-message too. -/
def leaseGrantRespDecSt (l : Loc) (c : LeaseGrantRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseGrantResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗ ⌜v.ID' = c.id ∧ v.TTL' = c.ttl ∧ v.Error' = c.error⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-message frozen**: the owned object. -/
theorem leaseGrantRespDecSt_freeze (l : Loc) (c : LeaseGrantRespC) (hu : leaseGrantRespUfValid c) (E : CoPset) :
    leaseGrantRespDecSt (GF := GF) l c ⊢ |={E}=> leaseGrantRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold leaseGrantRespDecSt leaseGrantRespOwnC leaseGrantRespOwnP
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
theorem leaseGrantRespDecSt_any (l : Loc) (c : LeaseGrantRespC) :
    leaseGrantRespDecSt (GF := GF) l c ⊢ leaseGrantRespAny l := by
  unfold leaseGrantRespDecSt leaseGrantRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if
nil), a non-zero scalar and a non-empty string overwrite, `src`'s unknown fields appended. -/
def leaseGrantRespMergeC (c src : LeaseGrantRespC) : LeaseGrantRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   if src.id = 0 then c.id else src.id,
   if src.ttl = 0 then c.ttl else src.ttl,
   if src.error = [] then c.error else src.error,
   c.uf ++ src.uf⟩

theorem leaseGrantRespMergeC_empty (src : LeaseGrantRespC) :
    leaseGrantRespMergeC leaseGrantRespEmpty src = src := by
  rcases src with ⟨_ | h, x, y, e, u⟩ <;>
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases he : e = [] <;>
    simp only [leaseGrantRespMergeC, leaseGrantRespEmpty, hdrMergeC_empty, hx, hy, he, ite_true, ite_false,
      List.nil_append, Option.getD_none] <;>
    (try subst hx) <;> (try subst hy) <;> (try subst he) <;> rfl

/-- **The store of a `LeaseGrantResponse`** (`Store.lean`): the present `Header` a pointer to its store,
`ID`, `TTL`, `Error`. The unknown fields are not stored. -/
def leaseGrantRespTree (m : LeaseGrantRespC) : VTree :=
  .strct etcdserverpb.LeaseGrantResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty), (go!"ID", go.int64),
     (go!"TTL", go.int64), (go!"Error", go.string)]
    [optHdrTree m.header, .leaf #m.id, .leaf #m.ttl, .leaf #m.error]

/-- The levels of a `LeaseGrantResponse`: its own, and its `Header`'s if present. -/
def leaseGrantRespLevels (c : LeaseGrantRespC) : List (FieldSchema × List w8) :=
  (leaseGrantRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem leaseGrantRespLevels_valid (c : LeaseGrantRespC) :
    (∀ p ∈ leaseGrantRespLevels c, ufWire p.1 p.2) ↔ leaseGrantRespUfValid c := by
  rcases c with ⟨_ | h, x, y, e, u⟩ <;> simp [leaseGrantRespLevels, leaseGrantRespUfValid]

open Iris.ProofMode in
theorem leaseGrantRespRoC_valid (l : Loc) (c : LeaseGrantRespC) :
    leaseGrantRespRoC (GF := GF) l c ⊢ ⌜leaseGrantRespUfValid c⌝ := by
  unfold leaseGrantRespRoC leaseGrantRespSubs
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
/-- **`LeaseGrantResponse` at its wire content: the data** (no axiom). Its model is its content; it
marshals iff its string is valid UTF-8. -/
def pbLeaseGrantRespM : PbModelC GF where
  ty := etcdserverpb.LeaseGrantResponse.ty
  M := LeaseGrantRespC
  ro l m := iprop(∃ c, leaseGrantRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := utf8Valid m.error = true
  wire m bs := leaseGrantRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseGrantResponse))
  dec l m := iprop(∃ c, leaseGrantRespOwnC l c ∗ ⌜id c = m⌝)
  C := LeaseGrantRespC
  roC := leaseGrantRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := leaseGrantRespLevels
  size := leaseGrantRespSize
  tree := leaseGrantRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := leaseGrantRespRoC_valid l c $$ H
    ipureintro
    exact (leaseGrantRespLevels_valid c).2 Hu
  decC := leaseGrantRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`LeaseGrantResponse`'s encoder**: `leaseGrantRespEnc`, its `enc_ok` the round trip (a theorem: no
axiom), for a content that marshals. -/
def pbLeaseGrantRespC : PbTypeC GF where
  data := pbLeaseGrantRespM
  encd := { enc := leaseGrantRespEnc
            enc_ok := fun c hm hu hs =>
              ⟨leaseGrantRespDecodeC_enc c ((leaseGrantRespLevels_valid c).1 hu) hm hs,
                leaseGrantRespEnc_length c⟩ }

/-- **`LeaseGrantResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbLeaseGrantRespO : PbOwned (pbLeaseGrantRespC (GF := GF)) where
  ownC := leaseGrantRespOwnC
  ownCFresh := leaseGrantRespOwnFresh
  anyC := leaseGrantRespAny

@[simp] theorem pbEncC_pbLeaseGrantRespC (c : LeaseGrantRespC) :
    pbEncC (pbLeaseGrantRespC (GF := GF)) c = leaseGrantRespEnc c := rfl
@[simp] theorem pbLeaseGrantRespC_ty :
    (pbLeaseGrantRespC (GF := GF)).data.ty = etcdserverpb.LeaseGrantResponse.ty := rfl
@[simp] theorem pbLeaseGrantRespC_roC : (pbLeaseGrantRespC (GF := GF)).data.roC = leaseGrantRespRoC := rfl
@[simp] theorem pbLeaseGrantRespC_size : (pbLeaseGrantRespC (GF := GF)).data.size = leaseGrantRespSize := rfl
@[simp] theorem pbLeaseGrantRespC_decC (l : Loc) (c : LeaseGrantRespC) :
    (pbLeaseGrantRespC (GF := GF)).data.decC l c = leaseGrantRespOwnC l c := rfl
@[simp] theorem pbLeaseGrantRespC_blank (l : Loc) :
    (pbLeaseGrantRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.LeaseGrantResponse)) := rfl
theorem pbLeaseGrantRespC_ufValid (c : LeaseGrantRespC) :
    (pbLeaseGrantRespC (GF := GF)).data.ufValid c ↔ leaseGrantRespUfValid c := leaseGrantRespLevels_valid c
theorem pbLeaseGrantRespC_marshals (c : LeaseGrantRespC) :
    (pbLeaseGrantRespC (GF := GF)).data.marshals ((pbLeaseGrantRespC (GF := GF)).data.modelOf c) ↔
      utf8Valid c.error = true := .rfl

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `LeaseGrantResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem leaseGrantRespOwnC_intro (l : Loc) (v : etcdserverpb.LeaseGrantResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire leaseGrantRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      leaseGrantRespOwnC (GF := GF) l ⟨oh, v.ID', v.TTL', v.Error', uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold leaseGrantRespOwnC leaseGrantRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
