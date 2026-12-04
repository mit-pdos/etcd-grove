/-
**`etcdserverpb.AuthEnableResponse` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03;
by the S4.1 recipe, from `PbPutResponse.lean` with its `PrevKv` removed): a nested instance with one
sub-message, `Header` (`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), in
the frozen message and in the owned one alike; the decoder and `Clone` freeze it before handing the
message out. The carrier, witness, owned and decoded objects are `PutResponse`'s with one sub-message
(`PbPutResponse.lean`'s header); `optHdr`, `hdrFz`, `optHdrFz`, `optHdrDec` are that file's.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthEnableResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthEnableResponse :=
  ⟨etcdserverpb.AuthEnableResponse.ty⟩

theorem pbSchemaOf_authEnableResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.AuthEnableResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.AuthEnableResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def authEnableRespCells (l : Loc) (c : AuthEnableRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthEnableResponse, go!"Header"] ↦□ ph ∗ optHdrFz ph c.header)

/-- **The level's pointer fields frozen, with its frozen sub-messages.** -/
def authEnableRespSubs (l : Loc) (c : AuthEnableRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthEnableResponse, go!"Header"] ↦□ ph ∗ optHdr ph c.header)

instance authEnableRespCells_persistent (l : Loc) (c : AuthEnableRespC) : Persistent (authEnableRespCells (GF := GF) l c) := by
  unfold authEnableRespCells; infer_instance

instance authEnableRespSubs_persistent (l : Loc) (c : AuthEnableRespC) : Persistent (authEnableRespSubs (GF := GF) l c) := by
  unfold authEnableRespSubs; infer_instance

instance authEnableRespCells_timeless (l : Loc) (c : AuthEnableRespC) : Timeless (authEnableRespCells (GF := GF) l c) := by
  unfold authEnableRespCells; infer_instance

open Iris.ProofMode in
theorem authEnableRespCells_agree (l : Loc) (c1 c2 : AuthEnableRespC) :
    authEnableRespCells (GF := GF) l c1 ⊢ authEnableRespCells l c2 -∗
      ⌜c1.header = c2.header⌝ := by
  unfold authEnableRespCells
  iintro ⟨%ph, H1, Hh⟩ ⟨%ph', H1', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact a1

end defs

open Iris.ProofMode in
instance pbLevelCells_authEnableResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthEnableResponse where
  cells l uf n := iprop(∃ c : AuthEnableRespC, authEnableRespCells l c ∗ ⌜c.uf = uf ∧ authEnableRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authEnableRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold authEnableRespSize
    rw [Ha, h1.1, h2.1]

theorem pbCells_authEnableResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthEnableResponse l uf n =
      iprop(∃ c : AuthEnableRespC, authEnableRespCells l c ∗ ⌜c.uf = uf ∧ authEnableRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthEnableResponse` holding exactly `c`.** -/
def authEnableRespRoC (l : Loc) (c : AuthEnableRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authEnableRespSubs l c ∗ pbMsg etcdserverpb.AuthEnableResponse l c.uf ∗
    ⌜ufWire authEnableRespSchema c.uf⌝)

instance authEnableRespRoC_persistent (l : Loc) (c : AuthEnableRespC) : Persistent (authEnableRespRoC (GF := GF) l c) := by
  unfold authEnableRespRoC; infer_instance

/-- The present sub-messages' size caches fresh, for good. -/
def authEnableRespSubFresh (ph : Loc) (c : AuthEnableRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance authEnableRespSubFresh_persistent (ph : Loc) (c : AuthEnableRespC) :
    Persistent (authEnableRespSubFresh (GF := GF) ph c) := by
  unfold authEnableRespSubFresh
  rcases c with ⟨_ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbAuthEnableRespC`'s
`PbCodecOk` witness). -/
def authEnableRespFresh (l : Loc) (c : AuthEnableRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.AuthEnableResponse l c.uf (authEnableRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.AuthEnableResponse, go!"Header"] ↦□ ph ∗ authEnableRespSubFresh ph c)

instance authEnableRespFresh_persistent (l : Loc) (c : AuthEnableRespC) : Persistent (authEnableRespFresh (GF := GF) l c) := by
  unfold authEnableRespFresh; infer_instance

open Iris.ProofMode in
theorem authEnableRespRoC_cells (l : Loc) (c : AuthEnableRespC) :
    authEnableRespRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthEnableResponse l c.uf (authEnableRespSize c) := by
  rw [pbCells_authEnableResp]
  unfold authEnableRespRoC authEnableRespSubs
  iintro ⟨-, ⟨%ph, #H1, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold authEnableRespCells
    iexists ph
    iframe H1
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*AuthEnableResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def authEnableRespOwnP (l : Loc) (c : AuthEnableRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthEnableResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.sizeCache' = sc ∧ ufWire authEnableRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*AuthEnableResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def authEnableRespOwnC (l : Loc) (c : AuthEnableRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), authEnableRespOwnP l c sc ph)

/-- An owned `*AuthEnableResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def authEnableRespOwnFresh (l : Loc) (c : AuthEnableRespC) : IProp GF :=
  iprop(∃ ph : Loc, authEnableRespOwnP l c (cacheStore (authEnableRespSize c)) ph ∗ authEnableRespSubFresh ph c)

/-- Any owned `*AuthEnableResponse`. -/
def authEnableRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthEnableResponse, l ↦ v)

/-- **A `*AuthEnableResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages too. -/
def authEnableRespDecSt (l : Loc) (c : AuthEnableRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthEnableResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem authEnableRespDecSt_freeze (l : Loc) (c : AuthEnableRespC) (hu : authEnableRespUfValid c) (E : CoPset) :
    authEnableRespDecSt (GF := GF) l c ⊢ |={E}=> authEnableRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold authEnableRespDecSt authEnableRespOwnC authEnableRespOwnP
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
theorem authEnableRespDecSt_any (l : Loc) (c : AuthEnableRespC) : authEnableRespDecSt (GF := GF) l c ⊢ authEnableRespAny l := by
  unfold authEnableRespDecSt authEnableRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a present sub-message of `src` merged into `c`'s
(allocated empty if nil), `src`'s unknown fields appended. -/
def authEnableRespMergeC (c src : AuthEnableRespC) : AuthEnableRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.uf ++ src.uf⟩

theorem authEnableRespMergeC_empty (src : AuthEnableRespC) : authEnableRespMergeC authEnableRespEmpty src = src := by
  rcases src with ⟨_ | h, u⟩ <;>
    simp [authEnableRespMergeC, authEnableRespEmpty, hdrMergeC_empty]

/-- **The store of a `AuthEnableResponse`** (`Store.lean`): each present sub-message a pointer to its own
store (`hdrTree`), an absent one nil. The unknown fields are not stored (a program's literal
cannot set them). -/
def authEnableRespTree (m : AuthEnableRespC) : VTree :=
  .strct etcdserverpb.AuthEnableResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty)]
    [optHdrTree m.header]

/-- The levels of a `AuthEnableResponse`: its own, and each present sub-message's. -/
def authEnableRespLevels (c : AuthEnableRespC) : List (FieldSchema × List w8) :=
  (authEnableRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem authEnableRespLevels_valid (c : AuthEnableRespC) :
    (∀ p ∈ authEnableRespLevels c, ufWire p.1 p.2) ↔ authEnableRespUfValid c := by
  rcases c with ⟨_ | h, u⟩ <;> simp [authEnableRespLevels, authEnableRespUfValid]

open Iris.ProofMode in
theorem authEnableRespRoC_valid (l : Loc) (c : AuthEnableRespC) : authEnableRespRoC (GF := GF) l c ⊢ ⌜authEnableRespUfValid c⌝ := by
  unfold authEnableRespRoC authEnableRespSubs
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
/-- **`AuthEnableResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthEnableRespM : PbModelC GF where
  ty := etcdserverpb.AuthEnableResponse.ty
  M := AuthEnableRespC
  ro l m := iprop(∃ c, authEnableRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := authEnableRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthEnableResponse))
  dec l m := iprop(∃ c, authEnableRespOwnC l c ∗ ⌜id c = m⌝)
  C := AuthEnableRespC
  roC := authEnableRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := authEnableRespLevels
  size := authEnableRespSize
  tree := authEnableRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := authEnableRespRoC_valid l c $$ H
    ipureintro
    exact (authEnableRespLevels_valid c).2 Hu
  decC := authEnableRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthEnableResponse`'s encoder**: `authEnableRespEnc`, its `enc_ok` the round trip (a theorem: no axiom). -/
def pbAuthEnableRespC : PbTypeC GF where
  data := pbAuthEnableRespM
  encd := { enc := authEnableRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨authEnableRespDecodeC_enc c ((authEnableRespLevels_valid c).1 hu) hs, authEnableRespEnc_length c⟩ }

/-- **`AuthEnableResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthEnableRespO : PbOwned (pbAuthEnableRespC (GF := GF)) where
  ownC := authEnableRespOwnC
  ownCFresh := authEnableRespOwnFresh
  anyC := authEnableRespAny

@[simp] theorem pbEncC_pbAuthEnableRespC (c : AuthEnableRespC) : pbEncC (pbAuthEnableRespC (GF := GF)) c = authEnableRespEnc c := rfl
@[simp] theorem pbAuthEnableRespC_ty : (pbAuthEnableRespC (GF := GF)).data.ty = etcdserverpb.AuthEnableResponse.ty := rfl
@[simp] theorem pbAuthEnableRespC_roC : (pbAuthEnableRespC (GF := GF)).data.roC = authEnableRespRoC := rfl
@[simp] theorem pbAuthEnableRespC_size : (pbAuthEnableRespC (GF := GF)).data.size = authEnableRespSize := rfl
@[simp] theorem pbAuthEnableRespC_decC (l : Loc) (c : AuthEnableRespC) :
    (pbAuthEnableRespC (GF := GF)).data.decC l c = authEnableRespOwnC l c := rfl
@[simp] theorem pbAuthEnableRespC_blank (l : Loc) :
    (pbAuthEnableRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthEnableResponse)) := rfl
theorem pbAuthEnableRespC_ufValid (c : AuthEnableRespC) :
    (pbAuthEnableRespC (GF := GF)).data.ufValid c ↔ authEnableRespUfValid c := authEnableRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `AuthEnableResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem authEnableRespOwnC_intro (l : Loc) (v : etcdserverpb.AuthEnableResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire authEnableRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      authEnableRespOwnC (GF := GF) l ⟨oh, uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold authEnableRespOwnC authEnableRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
