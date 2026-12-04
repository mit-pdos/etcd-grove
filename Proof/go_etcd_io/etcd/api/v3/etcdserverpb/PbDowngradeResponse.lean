/-
**`etcdserverpb.DowngradeResponse` as a protobuf message type at its wire content** (#37 S4.3 batch D,
2026-12-03; by the S4.1 recipe: `PbLeaseGrantResponse.lean` without its two `int64`s): a nested instance
with one sub-message, `Header` (`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil),
and the string `Version`, a plain value (a Go string is immutable: its field's points-to is all of it). As
`LeaseGrantResponse`'s string: a content **marshals** iff its string is valid UTF-8 (`pbcodec`'s
`utf8Valid`), the decoder refuses any other (`PbDowngradeResponseWire.lean`'s header).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.DowngradeResponse :=
  ⟨etcdserverpb.DowngradeResponse.ty⟩

theorem pbSchemaOf_downgradeResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.DowngradeResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.DowngradeResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def downgradeRespCells (l : Loc) (c : DowngradeRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.DowngradeResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.DowngradeResponse, go!"Version"] ↦□ c.version ∗ optHdrFz ph c.header)

/-- **The level's visible fields frozen, with its frozen sub-message.** -/
def downgradeRespSubs (l : Loc) (c : DowngradeRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.DowngradeResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.DowngradeResponse, go!"Version"] ↦□ c.version ∗ optHdr ph c.header)

instance downgradeRespCells_persistent (l : Loc) (c : DowngradeRespC) :
    Persistent (downgradeRespCells (GF := GF) l c) := by
  unfold downgradeRespCells; infer_instance

instance downgradeRespSubs_persistent (l : Loc) (c : DowngradeRespC) :
    Persistent (downgradeRespSubs (GF := GF) l c) := by
  unfold downgradeRespSubs; infer_instance

instance downgradeRespCells_timeless (l : Loc) (c : DowngradeRespC) :
    Timeless (downgradeRespCells (GF := GF) l c) := by
  unfold downgradeRespCells; infer_instance

open Iris.ProofMode in
theorem downgradeRespCells_agree (l : Loc) (c1 c2 : DowngradeRespC) :
    downgradeRespCells (GF := GF) l c1 ⊢ downgradeRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.version = c2.version⌝ := by
  unfold downgradeRespCells
  iintro ⟨%ph, H1, H4, Hh⟩ ⟨%ph', H1', H4', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e4 := typedPointsto_agree_wand _ _ _ _ _ $$ H4 H4'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact ⟨a1, e4⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_downgradeResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.DowngradeResponse where
  cells l uf n := iprop(∃ c : DowngradeRespC, downgradeRespCells l c ∗ ⌜c.uf = uf ∧ downgradeRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := downgradeRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold downgradeRespSize
    rw [Ha.1, Ha.2, h1.1, h2.1]

theorem pbCells_downgradeResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.DowngradeResponse l uf n =
      iprop(∃ c : DowngradeRespC, downgradeRespCells l c ∗ ⌜c.uf = uf ∧ downgradeRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*DowngradeResponse` holding exactly `c`.** -/
def downgradeRespRoC (l : Loc) (c : DowngradeRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ downgradeRespSubs l c ∗ pbMsg etcdserverpb.DowngradeResponse l c.uf ∗
    ⌜ufWire downgradeRespSchema c.uf⌝)

instance downgradeRespRoC_persistent (l : Loc) (c : DowngradeRespC) :
    Persistent (downgradeRespRoC (GF := GF) l c) := by
  unfold downgradeRespRoC; infer_instance

/-- The present sub-message's size cache fresh, for good. -/
def downgradeRespSubFresh (ph : Loc) (c : DowngradeRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance downgradeRespSubFresh_persistent (ph : Loc) (c : DowngradeRespC) :
    Persistent (downgradeRespSubFresh (GF := GF) ph c) := by
  unfold downgradeRespSubFresh
  rcases c with ⟨_ | _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-message fresh, for good** (`pbDowngradeRespC`'s
`PbCodecOk` witness). -/
def downgradeRespFresh (l : Loc) (c : DowngradeRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.DowngradeResponse l c.uf (downgradeRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.DowngradeResponse, go!"Header"] ↦□ ph ∗ downgradeRespSubFresh ph c)

instance downgradeRespFresh_persistent (l : Loc) (c : DowngradeRespC) :
    Persistent (downgradeRespFresh (GF := GF) l c) := by
  unfold downgradeRespFresh; infer_instance

open Iris.ProofMode in
theorem downgradeRespRoC_cells (l : Loc) (c : DowngradeRespC) :
    downgradeRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.DowngradeResponse l c.uf (downgradeRespSize c) := by
  rw [pbCells_downgradeResp]
  unfold downgradeRespRoC downgradeRespSubs
  iintro ⟨-, ⟨%ph, #H1, #H4, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold downgradeRespCells
    iexists ph
    iframe H1 H4
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*DowngradeResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def downgradeRespOwnP (l : Loc) (c : DowngradeRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.DowngradeResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.Version' = c.version ∧ v.sizeCache' = sc ∧
      ufWire downgradeRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*DowngradeResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def downgradeRespOwnC (l : Loc) (c : DowngradeRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), downgradeRespOwnP l c sc ph)

/-- An owned `*DowngradeResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def downgradeRespOwnFresh (l : Loc) (c : DowngradeRespC) : IProp GF :=
  iprop(∃ ph : Loc, downgradeRespOwnP l c (cacheStore (downgradeRespSize c)) ph ∗ downgradeRespSubFresh ph c)

/-- Any owned `*DowngradeResponse`. -/
def downgradeRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.DowngradeResponse, l ↦ v)

/-- **A `*DowngradeResponse` at `l` holding `c` while it is decoded or merged into**, its sub-message too. -/
def downgradeRespDecSt (l : Loc) (c : DowngradeRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.DowngradeResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗ ⌜v.Version' = c.version⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-message frozen**: the owned object. -/
theorem downgradeRespDecSt_freeze (l : Loc) (c : DowngradeRespC) (hu : downgradeRespUfValid c) (E : CoPset) :
    downgradeRespDecSt (GF := GF) l c ⊢ |={E}=> downgradeRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold downgradeRespDecSt downgradeRespOwnC downgradeRespOwnP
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
  · ipureintro; exact ⟨rfl, Hd, rfl, hu0⟩
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem downgradeRespDecSt_any (l : Loc) (c : DowngradeRespC) :
    downgradeRespDecSt (GF := GF) l c ⊢ downgradeRespAny l := by
  unfold downgradeRespDecSt downgradeRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if
nil), a non-empty string overwrites, `src`'s unknown fields appended. -/
def downgradeRespMergeC (c src : DowngradeRespC) : DowngradeRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   if src.version = [] then c.version else src.version,
   c.uf ++ src.uf⟩

theorem downgradeRespMergeC_empty (src : DowngradeRespC) :
    downgradeRespMergeC downgradeRespEmpty src = src := by
  rcases src with ⟨_ | h, e, u⟩ <;>
    by_cases he : e = [] <;>
    simp only [downgradeRespMergeC, downgradeRespEmpty, hdrMergeC_empty, he, ite_true, ite_false,
      List.nil_append, Option.getD_none] <;>
    (try subst he) <;> rfl

/-- **The store of a `DowngradeResponse`** (`Store.lean`): the present `Header` a pointer to its store,
`Version`. The unknown fields are not stored. -/
def downgradeRespTree (m : DowngradeRespC) : VTree :=
  .strct etcdserverpb.DowngradeResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty), (go!"Version", go.string)]
    [optHdrTree m.header, .leaf #m.version]

/-- The levels of a `DowngradeResponse`: its own, and its `Header`'s if present. -/
def downgradeRespLevels (c : DowngradeRespC) : List (FieldSchema × List w8) :=
  (downgradeRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem downgradeRespLevels_valid (c : DowngradeRespC) :
    (∀ p ∈ downgradeRespLevels c, ufWire p.1 p.2) ↔ downgradeRespUfValid c := by
  rcases c with ⟨_ | h, e, u⟩ <;> simp [downgradeRespLevels, downgradeRespUfValid]

open Iris.ProofMode in
theorem downgradeRespRoC_valid (l : Loc) (c : DowngradeRespC) :
    downgradeRespRoC (GF := GF) l c ⊢ ⌜downgradeRespUfValid c⌝ := by
  unfold downgradeRespRoC downgradeRespSubs
  iintro ⟨-, ⟨%ph, -, -, Hh⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hu, H1⟩

open Iris.ProofMode in
/-- **`DowngradeResponse` at its wire content: the data** (no axiom). Its model is its content; it
marshals iff its string is valid UTF-8. -/
def pbDowngradeRespM : PbModelC GF where
  ty := etcdserverpb.DowngradeResponse.ty
  M := DowngradeRespC
  ro l m := iprop(∃ c, downgradeRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := utf8Valid m.version = true
  wire m bs := downgradeRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.DowngradeResponse))
  dec l m := iprop(∃ c, downgradeRespOwnC l c ∗ ⌜id c = m⌝)
  C := DowngradeRespC
  roC := downgradeRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := downgradeRespLevels
  size := downgradeRespSize
  tree := downgradeRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := downgradeRespRoC_valid l c $$ H
    ipureintro
    exact (downgradeRespLevels_valid c).2 Hu
  decC := downgradeRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`DowngradeResponse`'s encoder**: `downgradeRespEnc`, its `enc_ok` the round trip (a theorem: no
axiom), for a content that marshals. -/
def pbDowngradeRespC : PbTypeC GF where
  data := pbDowngradeRespM
  encd := { enc := downgradeRespEnc
            enc_ok := fun c hm hu hs =>
              ⟨downgradeRespDecodeC_enc c ((downgradeRespLevels_valid c).1 hu) hm hs,
                downgradeRespEnc_length c⟩ }

/-- **`DowngradeResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbDowngradeRespO : PbOwned (pbDowngradeRespC (GF := GF)) where
  ownC := downgradeRespOwnC
  ownCFresh := downgradeRespOwnFresh
  anyC := downgradeRespAny

@[simp] theorem pbEncC_pbDowngradeRespC (c : DowngradeRespC) :
    pbEncC (pbDowngradeRespC (GF := GF)) c = downgradeRespEnc c := rfl
@[simp] theorem pbDowngradeRespC_ty :
    (pbDowngradeRespC (GF := GF)).data.ty = etcdserverpb.DowngradeResponse.ty := rfl
@[simp] theorem pbDowngradeRespC_roC : (pbDowngradeRespC (GF := GF)).data.roC = downgradeRespRoC := rfl
@[simp] theorem pbDowngradeRespC_size : (pbDowngradeRespC (GF := GF)).data.size = downgradeRespSize := rfl
@[simp] theorem pbDowngradeRespC_decC (l : Loc) (c : DowngradeRespC) :
    (pbDowngradeRespC (GF := GF)).data.decC l c = downgradeRespOwnC l c := rfl
@[simp] theorem pbDowngradeRespC_blank (l : Loc) :
    (pbDowngradeRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.DowngradeResponse)) := rfl
theorem pbDowngradeRespC_ufValid (c : DowngradeRespC) :
    (pbDowngradeRespC (GF := GF)).data.ufValid c ↔ downgradeRespUfValid c := downgradeRespLevels_valid c
theorem pbDowngradeRespC_marshals (c : DowngradeRespC) :
    (pbDowngradeRespC (GF := GF)).data.marshals ((pbDowngradeRespC (GF := GF)).data.modelOf c) ↔
      utf8Valid c.version = true := .rfl

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `DowngradeResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem downgradeRespOwnC_intro (l : Loc) (v : etcdserverpb.DowngradeResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire downgradeRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      downgradeRespOwnC (GF := GF) l ⟨oh, v.Version', uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold downgradeRespOwnC downgradeRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
