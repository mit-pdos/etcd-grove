/-
**`etcdserverpb.MoveLeaderResponse` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03;
by the S4.1 recipe, from `PbPutResponse.lean` with its `PrevKv` removed): a nested instance with one
sub-message, `Header` (`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), in
the frozen message and in the owned one alike; the decoder and `Clone` freeze it before handing the
message out. The carrier, witness, owned and decoded objects are `PutResponse`'s with one sub-message
(`PbPutResponse.lean`'s header); `optHdr`, `hdrFz`, `optHdrFz`, `optHdrDec` are that file's.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMoveLeaderResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.MoveLeaderResponse :=
  ⟨etcdserverpb.MoveLeaderResponse.ty⟩

theorem pbSchemaOf_moveLeaderResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.MoveLeaderResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.MoveLeaderResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def moveLeaderRespCells (l : Loc) (c : MoveLeaderRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.MoveLeaderResponse, go!"Header"] ↦□ ph ∗ optHdrFz ph c.header)

/-- **The level's pointer fields frozen, with its frozen sub-messages.** -/
def moveLeaderRespSubs (l : Loc) (c : MoveLeaderRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.MoveLeaderResponse, go!"Header"] ↦□ ph ∗ optHdr ph c.header)

instance moveLeaderRespCells_persistent (l : Loc) (c : MoveLeaderRespC) : Persistent (moveLeaderRespCells (GF := GF) l c) := by
  unfold moveLeaderRespCells; infer_instance

instance moveLeaderRespSubs_persistent (l : Loc) (c : MoveLeaderRespC) : Persistent (moveLeaderRespSubs (GF := GF) l c) := by
  unfold moveLeaderRespSubs; infer_instance

instance moveLeaderRespCells_timeless (l : Loc) (c : MoveLeaderRespC) : Timeless (moveLeaderRespCells (GF := GF) l c) := by
  unfold moveLeaderRespCells; infer_instance

open Iris.ProofMode in
theorem moveLeaderRespCells_agree (l : Loc) (c1 c2 : MoveLeaderRespC) :
    moveLeaderRespCells (GF := GF) l c1 ⊢ moveLeaderRespCells l c2 -∗
      ⌜c1.header = c2.header⌝ := by
  unfold moveLeaderRespCells
  iintro ⟨%ph, H1, Hh⟩ ⟨%ph', H1', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact a1

end defs

open Iris.ProofMode in
instance pbLevelCells_moveLeaderResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.MoveLeaderResponse where
  cells l uf n := iprop(∃ c : MoveLeaderRespC, moveLeaderRespCells l c ∗ ⌜c.uf = uf ∧ moveLeaderRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := moveLeaderRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold moveLeaderRespSize
    rw [Ha, h1.1, h2.1]

theorem pbCells_moveLeaderResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.MoveLeaderResponse l uf n =
      iprop(∃ c : MoveLeaderRespC, moveLeaderRespCells l c ∗ ⌜c.uf = uf ∧ moveLeaderRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*MoveLeaderResponse` holding exactly `c`.** -/
def moveLeaderRespRoC (l : Loc) (c : MoveLeaderRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ moveLeaderRespSubs l c ∗ pbMsg etcdserverpb.MoveLeaderResponse l c.uf ∗
    ⌜ufWire moveLeaderRespSchema c.uf⌝)

instance moveLeaderRespRoC_persistent (l : Loc) (c : MoveLeaderRespC) : Persistent (moveLeaderRespRoC (GF := GF) l c) := by
  unfold moveLeaderRespRoC; infer_instance

/-- The present sub-messages' size caches fresh, for good. -/
def moveLeaderRespSubFresh (ph : Loc) (c : MoveLeaderRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance moveLeaderRespSubFresh_persistent (ph : Loc) (c : MoveLeaderRespC) :
    Persistent (moveLeaderRespSubFresh (GF := GF) ph c) := by
  unfold moveLeaderRespSubFresh
  rcases c with ⟨_ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbMoveLeaderRespC`'s
`PbCodecOk` witness). -/
def moveLeaderRespFresh (l : Loc) (c : MoveLeaderRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.MoveLeaderResponse l c.uf (moveLeaderRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.MoveLeaderResponse, go!"Header"] ↦□ ph ∗ moveLeaderRespSubFresh ph c)

instance moveLeaderRespFresh_persistent (l : Loc) (c : MoveLeaderRespC) : Persistent (moveLeaderRespFresh (GF := GF) l c) := by
  unfold moveLeaderRespFresh; infer_instance

open Iris.ProofMode in
theorem moveLeaderRespRoC_cells (l : Loc) (c : MoveLeaderRespC) :
    moveLeaderRespRoC (GF := GF) l c ⊢ pbCells etcdserverpb.MoveLeaderResponse l c.uf (moveLeaderRespSize c) := by
  rw [pbCells_moveLeaderResp]
  unfold moveLeaderRespRoC moveLeaderRespSubs
  iintro ⟨-, ⟨%ph, #H1, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold moveLeaderRespCells
    iexists ph
    iframe H1
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*MoveLeaderResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def moveLeaderRespOwnP (l : Loc) (c : MoveLeaderRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.MoveLeaderResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.sizeCache' = sc ∧ ufWire moveLeaderRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*MoveLeaderResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def moveLeaderRespOwnC (l : Loc) (c : MoveLeaderRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), moveLeaderRespOwnP l c sc ph)

/-- An owned `*MoveLeaderResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def moveLeaderRespOwnFresh (l : Loc) (c : MoveLeaderRespC) : IProp GF :=
  iprop(∃ ph : Loc, moveLeaderRespOwnP l c (cacheStore (moveLeaderRespSize c)) ph ∗ moveLeaderRespSubFresh ph c)

/-- Any owned `*MoveLeaderResponse`. -/
def moveLeaderRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.MoveLeaderResponse, l ↦ v)

/-- **A `*MoveLeaderResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages too. -/
def moveLeaderRespDecSt (l : Loc) (c : MoveLeaderRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.MoveLeaderResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem moveLeaderRespDecSt_freeze (l : Loc) (c : MoveLeaderRespC) (hu : moveLeaderRespUfValid c) (E : CoPset) :
    moveLeaderRespDecSt (GF := GF) l c ⊢ |={E}=> moveLeaderRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold moveLeaderRespDecSt moveLeaderRespOwnC moveLeaderRespOwnP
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
theorem moveLeaderRespDecSt_any (l : Loc) (c : MoveLeaderRespC) : moveLeaderRespDecSt (GF := GF) l c ⊢ moveLeaderRespAny l := by
  unfold moveLeaderRespDecSt moveLeaderRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a present sub-message of `src` merged into `c`'s
(allocated empty if nil), `src`'s unknown fields appended. -/
def moveLeaderRespMergeC (c src : MoveLeaderRespC) : MoveLeaderRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.uf ++ src.uf⟩

theorem moveLeaderRespMergeC_empty (src : MoveLeaderRespC) : moveLeaderRespMergeC moveLeaderRespEmpty src = src := by
  rcases src with ⟨_ | h, u⟩ <;>
    simp [moveLeaderRespMergeC, moveLeaderRespEmpty, hdrMergeC_empty]

/-- **The store of a `MoveLeaderResponse`** (`Store.lean`): each present sub-message a pointer to its own
store (`hdrTree`), an absent one nil. The unknown fields are not stored (a program's literal
cannot set them). -/
def moveLeaderRespTree (m : MoveLeaderRespC) : VTree :=
  .strct etcdserverpb.MoveLeaderResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty)]
    [optHdrTree m.header]

/-- The levels of a `MoveLeaderResponse`: its own, and each present sub-message's. -/
def moveLeaderRespLevels (c : MoveLeaderRespC) : List (FieldSchema × List w8) :=
  (moveLeaderRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem moveLeaderRespLevels_valid (c : MoveLeaderRespC) :
    (∀ p ∈ moveLeaderRespLevels c, ufWire p.1 p.2) ↔ moveLeaderRespUfValid c := by
  rcases c with ⟨_ | h, u⟩ <;> simp [moveLeaderRespLevels, moveLeaderRespUfValid]

open Iris.ProofMode in
theorem moveLeaderRespRoC_valid (l : Loc) (c : MoveLeaderRespC) : moveLeaderRespRoC (GF := GF) l c ⊢ ⌜moveLeaderRespUfValid c⌝ := by
  unfold moveLeaderRespRoC moveLeaderRespSubs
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
/-- **`MoveLeaderResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbMoveLeaderRespM : PbModelC GF where
  ty := etcdserverpb.MoveLeaderResponse.ty
  M := MoveLeaderRespC
  ro l m := iprop(∃ c, moveLeaderRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := moveLeaderRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.MoveLeaderResponse))
  dec l m := iprop(∃ c, moveLeaderRespOwnC l c ∗ ⌜id c = m⌝)
  C := MoveLeaderRespC
  roC := moveLeaderRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := moveLeaderRespLevels
  size := moveLeaderRespSize
  tree := moveLeaderRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := moveLeaderRespRoC_valid l c $$ H
    ipureintro
    exact (moveLeaderRespLevels_valid c).2 Hu
  decC := moveLeaderRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`MoveLeaderResponse`'s encoder**: `moveLeaderRespEnc`, its `enc_ok` the round trip (a theorem: no axiom). -/
def pbMoveLeaderRespC : PbTypeC GF where
  data := pbMoveLeaderRespM
  encd := { enc := moveLeaderRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨moveLeaderRespDecodeC_enc c ((moveLeaderRespLevels_valid c).1 hu) hs, moveLeaderRespEnc_length c⟩ }

/-- **`MoveLeaderResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbMoveLeaderRespO : PbOwned (pbMoveLeaderRespC (GF := GF)) where
  ownC := moveLeaderRespOwnC
  ownCFresh := moveLeaderRespOwnFresh
  anyC := moveLeaderRespAny

@[simp] theorem pbEncC_pbMoveLeaderRespC (c : MoveLeaderRespC) : pbEncC (pbMoveLeaderRespC (GF := GF)) c = moveLeaderRespEnc c := rfl
@[simp] theorem pbMoveLeaderRespC_ty : (pbMoveLeaderRespC (GF := GF)).data.ty = etcdserverpb.MoveLeaderResponse.ty := rfl
@[simp] theorem pbMoveLeaderRespC_roC : (pbMoveLeaderRespC (GF := GF)).data.roC = moveLeaderRespRoC := rfl
@[simp] theorem pbMoveLeaderRespC_size : (pbMoveLeaderRespC (GF := GF)).data.size = moveLeaderRespSize := rfl
@[simp] theorem pbMoveLeaderRespC_decC (l : Loc) (c : MoveLeaderRespC) :
    (pbMoveLeaderRespC (GF := GF)).data.decC l c = moveLeaderRespOwnC l c := rfl
@[simp] theorem pbMoveLeaderRespC_blank (l : Loc) :
    (pbMoveLeaderRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.MoveLeaderResponse)) := rfl
theorem pbMoveLeaderRespC_ufValid (c : MoveLeaderRespC) :
    (pbMoveLeaderRespC (GF := GF)).data.ufValid c ↔ moveLeaderRespUfValid c := moveLeaderRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `MoveLeaderResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem moveLeaderRespOwnC_intro (l : Loc) (v : etcdserverpb.MoveLeaderResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire moveLeaderRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      moveLeaderRespOwnC (GF := GF) l ⟨oh, uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold moveLeaderRespOwnC moveLeaderRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
