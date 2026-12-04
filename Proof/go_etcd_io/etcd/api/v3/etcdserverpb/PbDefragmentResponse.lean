/-
**`etcdserverpb.DefragmentResponse` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03;
by the S4.1 recipe, from `PbPutResponse.lean` with its `PrevKv` removed): a nested instance with one
sub-message, `Header` (`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), in
the frozen message and in the owned one alike; the decoder and `Clone` freeze it before handing the
message out. The carrier, witness, owned and decoded objects are `PutResponse`'s with one sub-message
(`PbPutResponse.lean`'s header); `optHdr`, `hdrFz`, `optHdrFz`, `optHdrDec` are that file's.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDefragmentResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.DefragmentResponse :=
  ⟨etcdserverpb.DefragmentResponse.ty⟩

theorem pbSchemaOf_defragResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.DefragmentResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.DefragmentResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def defragRespCells (l : Loc) (c : DefragRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.DefragmentResponse, go!"Header"] ↦□ ph ∗ optHdrFz ph c.header)

/-- **The level's pointer fields frozen, with its frozen sub-messages.** -/
def defragRespSubs (l : Loc) (c : DefragRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.DefragmentResponse, go!"Header"] ↦□ ph ∗ optHdr ph c.header)

instance defragRespCells_persistent (l : Loc) (c : DefragRespC) : Persistent (defragRespCells (GF := GF) l c) := by
  unfold defragRespCells; infer_instance

instance defragRespSubs_persistent (l : Loc) (c : DefragRespC) : Persistent (defragRespSubs (GF := GF) l c) := by
  unfold defragRespSubs; infer_instance

instance defragRespCells_timeless (l : Loc) (c : DefragRespC) : Timeless (defragRespCells (GF := GF) l c) := by
  unfold defragRespCells; infer_instance

open Iris.ProofMode in
theorem defragRespCells_agree (l : Loc) (c1 c2 : DefragRespC) :
    defragRespCells (GF := GF) l c1 ⊢ defragRespCells l c2 -∗
      ⌜c1.header = c2.header⌝ := by
  unfold defragRespCells
  iintro ⟨%ph, H1, Hh⟩ ⟨%ph', H1', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact a1

end defs

open Iris.ProofMode in
instance pbLevelCells_defragResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.DefragmentResponse where
  cells l uf n := iprop(∃ c : DefragRespC, defragRespCells l c ∗ ⌜c.uf = uf ∧ defragRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := defragRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold defragRespSize
    rw [Ha, h1.1, h2.1]

theorem pbCells_defragResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.DefragmentResponse l uf n =
      iprop(∃ c : DefragRespC, defragRespCells l c ∗ ⌜c.uf = uf ∧ defragRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*DefragmentResponse` holding exactly `c`.** -/
def defragRespRoC (l : Loc) (c : DefragRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ defragRespSubs l c ∗ pbMsg etcdserverpb.DefragmentResponse l c.uf ∗
    ⌜ufWire defragRespSchema c.uf⌝)

instance defragRespRoC_persistent (l : Loc) (c : DefragRespC) : Persistent (defragRespRoC (GF := GF) l c) := by
  unfold defragRespRoC; infer_instance

/-- The present sub-messages' size caches fresh, for good. -/
def defragRespSubFresh (ph : Loc) (c : DefragRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance defragRespSubFresh_persistent (ph : Loc) (c : DefragRespC) :
    Persistent (defragRespSubFresh (GF := GF) ph c) := by
  unfold defragRespSubFresh
  rcases c with ⟨_ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbDefragRespC`'s
`PbCodecOk` witness). -/
def defragRespFresh (l : Loc) (c : DefragRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.DefragmentResponse l c.uf (defragRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.DefragmentResponse, go!"Header"] ↦□ ph ∗ defragRespSubFresh ph c)

instance defragRespFresh_persistent (l : Loc) (c : DefragRespC) : Persistent (defragRespFresh (GF := GF) l c) := by
  unfold defragRespFresh; infer_instance

open Iris.ProofMode in
theorem defragRespRoC_cells (l : Loc) (c : DefragRespC) :
    defragRespRoC (GF := GF) l c ⊢ pbCells etcdserverpb.DefragmentResponse l c.uf (defragRespSize c) := by
  rw [pbCells_defragResp]
  unfold defragRespRoC defragRespSubs
  iintro ⟨-, ⟨%ph, #H1, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold defragRespCells
    iexists ph
    iframe H1
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*DefragmentResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def defragRespOwnP (l : Loc) (c : DefragRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.DefragmentResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.sizeCache' = sc ∧ ufWire defragRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*DefragmentResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def defragRespOwnC (l : Loc) (c : DefragRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), defragRespOwnP l c sc ph)

/-- An owned `*DefragmentResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def defragRespOwnFresh (l : Loc) (c : DefragRespC) : IProp GF :=
  iprop(∃ ph : Loc, defragRespOwnP l c (cacheStore (defragRespSize c)) ph ∗ defragRespSubFresh ph c)

/-- Any owned `*DefragmentResponse`. -/
def defragRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.DefragmentResponse, l ↦ v)

/-- **A `*DefragmentResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages too. -/
def defragRespDecSt (l : Loc) (c : DefragRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.DefragmentResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem defragRespDecSt_freeze (l : Loc) (c : DefragRespC) (hu : defragRespUfValid c) (E : CoPset) :
    defragRespDecSt (GF := GF) l c ⊢ |={E}=> defragRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold defragRespDecSt defragRespOwnC defragRespOwnP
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
theorem defragRespDecSt_any (l : Loc) (c : DefragRespC) : defragRespDecSt (GF := GF) l c ⊢ defragRespAny l := by
  unfold defragRespDecSt defragRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a present sub-message of `src` merged into `c`'s
(allocated empty if nil), `src`'s unknown fields appended. -/
def defragRespMergeC (c src : DefragRespC) : DefragRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.uf ++ src.uf⟩

theorem defragRespMergeC_empty (src : DefragRespC) : defragRespMergeC defragRespEmpty src = src := by
  rcases src with ⟨_ | h, u⟩ <;>
    simp [defragRespMergeC, defragRespEmpty, hdrMergeC_empty]

/-- **The store of a `DefragmentResponse`** (`Store.lean`): each present sub-message a pointer to its own
store (`hdrTree`), an absent one nil. The unknown fields are not stored (a program's literal
cannot set them). -/
def defragRespTree (m : DefragRespC) : VTree :=
  .strct etcdserverpb.DefragmentResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty)]
    [optHdrTree m.header]

/-- The levels of a `DefragmentResponse`: its own, and each present sub-message's. -/
def defragRespLevels (c : DefragRespC) : List (FieldSchema × List w8) :=
  (defragRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem defragRespLevels_valid (c : DefragRespC) :
    (∀ p ∈ defragRespLevels c, ufWire p.1 p.2) ↔ defragRespUfValid c := by
  rcases c with ⟨_ | h, u⟩ <;> simp [defragRespLevels, defragRespUfValid]

open Iris.ProofMode in
theorem defragRespRoC_valid (l : Loc) (c : DefragRespC) : defragRespRoC (GF := GF) l c ⊢ ⌜defragRespUfValid c⌝ := by
  unfold defragRespRoC defragRespSubs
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
/-- **`DefragmentResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbDefragRespM : PbModelC GF where
  ty := etcdserverpb.DefragmentResponse.ty
  M := DefragRespC
  ro l m := iprop(∃ c, defragRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := defragRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.DefragmentResponse))
  dec l m := iprop(∃ c, defragRespOwnC l c ∗ ⌜id c = m⌝)
  C := DefragRespC
  roC := defragRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := defragRespLevels
  size := defragRespSize
  tree := defragRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := defragRespRoC_valid l c $$ H
    ipureintro
    exact (defragRespLevels_valid c).2 Hu
  decC := defragRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`DefragmentResponse`'s encoder**: `defragRespEnc`, its `enc_ok` the round trip (a theorem: no axiom). -/
def pbDefragRespC : PbTypeC GF where
  data := pbDefragRespM
  encd := { enc := defragRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨defragRespDecodeC_enc c ((defragRespLevels_valid c).1 hu) hs, defragRespEnc_length c⟩ }

/-- **`DefragmentResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbDefragRespO : PbOwned (pbDefragRespC (GF := GF)) where
  ownC := defragRespOwnC
  ownCFresh := defragRespOwnFresh
  anyC := defragRespAny

@[simp] theorem pbEncC_pbDefragRespC (c : DefragRespC) : pbEncC (pbDefragRespC (GF := GF)) c = defragRespEnc c := rfl
@[simp] theorem pbDefragRespC_ty : (pbDefragRespC (GF := GF)).data.ty = etcdserverpb.DefragmentResponse.ty := rfl
@[simp] theorem pbDefragRespC_roC : (pbDefragRespC (GF := GF)).data.roC = defragRespRoC := rfl
@[simp] theorem pbDefragRespC_size : (pbDefragRespC (GF := GF)).data.size = defragRespSize := rfl
@[simp] theorem pbDefragRespC_decC (l : Loc) (c : DefragRespC) :
    (pbDefragRespC (GF := GF)).data.decC l c = defragRespOwnC l c := rfl
@[simp] theorem pbDefragRespC_blank (l : Loc) :
    (pbDefragRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.DefragmentResponse)) := rfl
theorem pbDefragRespC_ufValid (c : DefragRespC) :
    (pbDefragRespC (GF := GF)).data.ufValid c ↔ defragRespUfValid c := defragRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `DefragmentResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem defragRespOwnC_intro (l : Loc) (v : etcdserverpb.DefragmentResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire defragRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      defragRespOwnC (GF := GF) l ⟨oh, uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold defragRespOwnC defragRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
