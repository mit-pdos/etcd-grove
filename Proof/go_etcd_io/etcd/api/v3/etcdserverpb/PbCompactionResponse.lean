/-
**`etcdserverpb.CompactionResponse` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03;
by the S4.1 recipe, from `PbPutResponse.lean` with its `PrevKv` removed): a nested instance with one
sub-message, `Header` (`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), in
the frozen message and in the owned one alike; the decoder and `Clone` freeze it before handing the
message out. The carrier, witness, owned and decoded objects are `PutResponse`'s with one sub-message
(`PbPutResponse.lean`'s header); `optHdr`, `hdrFz`, `optHdrFz`, `optHdrDec` are that file's.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompactionResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.CompactionResponse :=
  ⟨etcdserverpb.CompactionResponse.ty⟩

theorem pbSchemaOf_compactResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.CompactionResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.CompactionResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def compactRespCells (l : Loc) (c : CompactRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.CompactionResponse, go!"Header"] ↦□ ph ∗ optHdrFz ph c.header)

/-- **The level's pointer fields frozen, with its frozen sub-messages.** -/
def compactRespSubs (l : Loc) (c : CompactRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.CompactionResponse, go!"Header"] ↦□ ph ∗ optHdr ph c.header)

instance compactRespCells_persistent (l : Loc) (c : CompactRespC) : Persistent (compactRespCells (GF := GF) l c) := by
  unfold compactRespCells; infer_instance

instance compactRespSubs_persistent (l : Loc) (c : CompactRespC) : Persistent (compactRespSubs (GF := GF) l c) := by
  unfold compactRespSubs; infer_instance

instance compactRespCells_timeless (l : Loc) (c : CompactRespC) : Timeless (compactRespCells (GF := GF) l c) := by
  unfold compactRespCells; infer_instance

open Iris.ProofMode in
theorem compactRespCells_agree (l : Loc) (c1 c2 : CompactRespC) :
    compactRespCells (GF := GF) l c1 ⊢ compactRespCells l c2 -∗
      ⌜c1.header = c2.header⌝ := by
  unfold compactRespCells
  iintro ⟨%ph, H1, Hh⟩ ⟨%ph', H1', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact a1

end defs

open Iris.ProofMode in
instance pbLevelCells_compactResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.CompactionResponse where
  cells l uf n := iprop(∃ c : CompactRespC, compactRespCells l c ∗ ⌜c.uf = uf ∧ compactRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := compactRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold compactRespSize
    rw [Ha, h1.1, h2.1]

theorem pbCells_compactResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.CompactionResponse l uf n =
      iprop(∃ c : CompactRespC, compactRespCells l c ∗ ⌜c.uf = uf ∧ compactRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*CompactionResponse` holding exactly `c`.** -/
def compactRespRoC (l : Loc) (c : CompactRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ compactRespSubs l c ∗ pbMsg etcdserverpb.CompactionResponse l c.uf ∗
    ⌜ufWire compactRespSchema c.uf⌝)

instance compactRespRoC_persistent (l : Loc) (c : CompactRespC) : Persistent (compactRespRoC (GF := GF) l c) := by
  unfold compactRespRoC; infer_instance

/-- The present sub-messages' size caches fresh, for good. -/
def compactRespSubFresh (ph : Loc) (c : CompactRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance compactRespSubFresh_persistent (ph : Loc) (c : CompactRespC) :
    Persistent (compactRespSubFresh (GF := GF) ph c) := by
  unfold compactRespSubFresh
  rcases c with ⟨_ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbCompactRespC`'s
`PbCodecOk` witness). It carries `sync/atomic`'s initialization (persistent, true once the program
runs): the nested `PbModelAppend(b, true)` sizes its sub-messages (`LoadInt32`), and `PbFreshOk`'s append
contract has no `isPkgInit` of its own. -/
def compactRespFresh (l : Loc) (c : CompactRespC) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
    pbFresh etcdserverpb.CompactionResponse l c.uf (compactRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.CompactionResponse, go!"Header"] ↦□ ph ∗ compactRespSubFresh ph c)

instance compactRespFresh_persistent (l : Loc) (c : CompactRespC) : Persistent (compactRespFresh (GF := GF) l c) := by
  unfold compactRespFresh; infer_instance

open Iris.ProofMode in
theorem compactRespRoC_cells (l : Loc) (c : CompactRespC) :
    compactRespRoC (GF := GF) l c ⊢ pbCells etcdserverpb.CompactionResponse l c.uf (compactRespSize c) := by
  rw [pbCells_compactResp]
  unfold compactRespRoC compactRespSubs
  iintro ⟨-, ⟨%ph, #H1, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold compactRespCells
    iexists ph
    iframe H1
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*CompactionResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def compactRespOwnP (l : Loc) (c : CompactRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.CompactionResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.sizeCache' = sc ∧ ufWire compactRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*CompactionResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def compactRespOwnC (l : Loc) (c : CompactRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), compactRespOwnP l c sc ph)

/-- An owned `*CompactionResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`; with `sync/atomic`'s
initialization, as `compactRespFresh`). -/
def compactRespOwnFresh (l : Loc) (c : CompactRespC) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
    ∃ ph : Loc, compactRespOwnP l c (cacheStore (compactRespSize c)) ph ∗ compactRespSubFresh ph c)

/-- Any owned `*CompactionResponse`. -/
def compactRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.CompactionResponse, l ↦ v)

/-- **A `*CompactionResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages too. -/
def compactRespDecSt (l : Loc) (c : CompactRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.CompactionResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem compactRespDecSt_freeze (l : Loc) (c : CompactRespC) (hu : compactRespUfValid c) (E : CoPset) :
    compactRespDecSt (GF := GF) l c ⊢ |={E}=> compactRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold compactRespDecSt compactRespOwnC compactRespOwnP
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
theorem compactRespDecSt_any (l : Loc) (c : CompactRespC) : compactRespDecSt (GF := GF) l c ⊢ compactRespAny l := by
  unfold compactRespDecSt compactRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a present sub-message of `src` merged into `c`'s
(allocated empty if nil), `src`'s unknown fields appended. -/
def compactRespMergeC (c src : CompactRespC) : CompactRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.uf ++ src.uf⟩

theorem compactRespMergeC_empty (src : CompactRespC) : compactRespMergeC compactRespEmpty src = src := by
  rcases src with ⟨_ | h, u⟩ <;>
    simp [compactRespMergeC, compactRespEmpty, hdrMergeC_empty]

/-- **The store of a `CompactionResponse`** (`Store.lean`): each present sub-message a pointer to its own
store (`hdrTree`), an absent one nil. The unknown fields are not stored (a program's literal
cannot set them). -/
def compactRespTree (m : CompactRespC) : VTree :=
  .strct etcdserverpb.CompactionResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty)]
    [optHdrTree m.header]

/-- The levels of a `CompactionResponse`: its own, and each present sub-message's. -/
def compactRespLevels (c : CompactRespC) : List (FieldSchema × List w8) :=
  (compactRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem compactRespLevels_valid (c : CompactRespC) :
    (∀ p ∈ compactRespLevels c, ufWire p.1 p.2) ↔ compactRespUfValid c := by
  rcases c with ⟨_ | h, u⟩ <;> simp [compactRespLevels, compactRespUfValid]

open Iris.ProofMode in
theorem compactRespRoC_valid (l : Loc) (c : CompactRespC) : compactRespRoC (GF := GF) l c ⊢ ⌜compactRespUfValid c⌝ := by
  unfold compactRespRoC compactRespSubs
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
/-- **`CompactionResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbCompactRespM : PbModelC GF where
  ty := etcdserverpb.CompactionResponse.ty
  M := CompactRespC
  ro l m := iprop(∃ c, compactRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := compactRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.CompactionResponse))
  dec l m := iprop(∃ c, compactRespOwnC l c ∗ ⌜id c = m⌝)
  C := CompactRespC
  roC := compactRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := compactRespLevels
  size := compactRespSize
  tree := compactRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := compactRespRoC_valid l c $$ H
    ipureintro
    exact (compactRespLevels_valid c).2 Hu
  decC := compactRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`CompactionResponse`'s encoder**: `compactRespEnc`, its `enc_ok` the round trip (a theorem: no axiom). -/
def pbCompactRespC : PbTypeC GF where
  data := pbCompactRespM
  encd := { enc := compactRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨compactRespDecodeC_enc c ((compactRespLevels_valid c).1 hu) hs, compactRespEnc_length c⟩ }

/-- **`CompactionResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbCompactRespO : PbOwned (pbCompactRespC (GF := GF)) where
  ownC := compactRespOwnC
  ownCFresh := compactRespOwnFresh
  anyC := compactRespAny

@[simp] theorem pbEncC_pbCompactRespC (c : CompactRespC) : pbEncC (pbCompactRespC (GF := GF)) c = compactRespEnc c := rfl
@[simp] theorem pbCompactRespC_ty : (pbCompactRespC (GF := GF)).data.ty = etcdserverpb.CompactionResponse.ty := rfl
@[simp] theorem pbCompactRespC_roC : (pbCompactRespC (GF := GF)).data.roC = compactRespRoC := rfl
@[simp] theorem pbCompactRespC_size : (pbCompactRespC (GF := GF)).data.size = compactRespSize := rfl
@[simp] theorem pbCompactRespC_decC (l : Loc) (c : CompactRespC) :
    (pbCompactRespC (GF := GF)).data.decC l c = compactRespOwnC l c := rfl
@[simp] theorem pbCompactRespC_blank (l : Loc) :
    (pbCompactRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.CompactionResponse)) := rfl
theorem pbCompactRespC_ufValid (c : CompactRespC) :
    (pbCompactRespC (GF := GF)).data.ufValid c ↔ compactRespUfValid c := compactRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `CompactionResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem compactRespOwnC_intro (l : Loc) (v : etcdserverpb.CompactionResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire compactRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      compactRespOwnC (GF := GF) l ⟨oh, uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold compactRespOwnC compactRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
