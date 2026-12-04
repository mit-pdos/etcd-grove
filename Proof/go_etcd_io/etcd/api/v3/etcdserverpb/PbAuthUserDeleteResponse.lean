/-
**`etcdserverpb.AuthUserDeleteResponse` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03;
by the S4.1 recipe, from `PbPutResponse.lean` with its `PrevKv` removed): a nested instance with one
sub-message, `Header` (`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), in
the frozen message and in the owned one alike; the decoder and `Clone` freeze it before handing the
message out. The carrier, witness, owned and decoded objects are `PutResponse`'s with one sub-message
(`PbPutResponse.lean`'s header); `optHdr`, `hdrFz`, `optHdrFz`, `optHdrDec` are that file's.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserDeleteResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthUserDeleteResponse :=
  ⟨etcdserverpb.AuthUserDeleteResponse.ty⟩

theorem pbSchemaOf_authUserDeleteResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.AuthUserDeleteResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.AuthUserDeleteResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def authUserDeleteRespCells (l : Loc) (c : AuthUserDeleteRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthUserDeleteResponse, go!"Header"] ↦□ ph ∗ optHdrFz ph c.header)

/-- **The level's pointer fields frozen, with its frozen sub-messages.** -/
def authUserDeleteRespSubs (l : Loc) (c : AuthUserDeleteRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthUserDeleteResponse, go!"Header"] ↦□ ph ∗ optHdr ph c.header)

instance authUserDeleteRespCells_persistent (l : Loc) (c : AuthUserDeleteRespC) : Persistent (authUserDeleteRespCells (GF := GF) l c) := by
  unfold authUserDeleteRespCells; infer_instance

instance authUserDeleteRespSubs_persistent (l : Loc) (c : AuthUserDeleteRespC) : Persistent (authUserDeleteRespSubs (GF := GF) l c) := by
  unfold authUserDeleteRespSubs; infer_instance

instance authUserDeleteRespCells_timeless (l : Loc) (c : AuthUserDeleteRespC) : Timeless (authUserDeleteRespCells (GF := GF) l c) := by
  unfold authUserDeleteRespCells; infer_instance

open Iris.ProofMode in
theorem authUserDeleteRespCells_agree (l : Loc) (c1 c2 : AuthUserDeleteRespC) :
    authUserDeleteRespCells (GF := GF) l c1 ⊢ authUserDeleteRespCells l c2 -∗
      ⌜c1.header = c2.header⌝ := by
  unfold authUserDeleteRespCells
  iintro ⟨%ph, H1, Hh⟩ ⟨%ph', H1', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact a1

end defs

open Iris.ProofMode in
instance pbLevelCells_authUserDeleteResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthUserDeleteResponse where
  cells l uf n := iprop(∃ c : AuthUserDeleteRespC, authUserDeleteRespCells l c ∗ ⌜c.uf = uf ∧ authUserDeleteRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authUserDeleteRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold authUserDeleteRespSize
    rw [Ha, h1.1, h2.1]

theorem pbCells_authUserDeleteResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthUserDeleteResponse l uf n =
      iprop(∃ c : AuthUserDeleteRespC, authUserDeleteRespCells l c ∗ ⌜c.uf = uf ∧ authUserDeleteRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthUserDeleteResponse` holding exactly `c`.** -/
def authUserDeleteRespRoC (l : Loc) (c : AuthUserDeleteRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authUserDeleteRespSubs l c ∗ pbMsg etcdserverpb.AuthUserDeleteResponse l c.uf ∗
    ⌜ufWire authUserDeleteRespSchema c.uf⌝)

instance authUserDeleteRespRoC_persistent (l : Loc) (c : AuthUserDeleteRespC) : Persistent (authUserDeleteRespRoC (GF := GF) l c) := by
  unfold authUserDeleteRespRoC; infer_instance

/-- The present sub-messages' size caches fresh, for good. -/
def authUserDeleteRespSubFresh (ph : Loc) (c : AuthUserDeleteRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance authUserDeleteRespSubFresh_persistent (ph : Loc) (c : AuthUserDeleteRespC) :
    Persistent (authUserDeleteRespSubFresh (GF := GF) ph c) := by
  unfold authUserDeleteRespSubFresh
  rcases c with ⟨_ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbAuthUserDeleteRespC`'s
`PbCodecOk` witness). -/
def authUserDeleteRespFresh (l : Loc) (c : AuthUserDeleteRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.AuthUserDeleteResponse l c.uf (authUserDeleteRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.AuthUserDeleteResponse, go!"Header"] ↦□ ph ∗ authUserDeleteRespSubFresh ph c)

instance authUserDeleteRespFresh_persistent (l : Loc) (c : AuthUserDeleteRespC) : Persistent (authUserDeleteRespFresh (GF := GF) l c) := by
  unfold authUserDeleteRespFresh; infer_instance

open Iris.ProofMode in
theorem authUserDeleteRespRoC_cells (l : Loc) (c : AuthUserDeleteRespC) :
    authUserDeleteRespRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthUserDeleteResponse l c.uf (authUserDeleteRespSize c) := by
  rw [pbCells_authUserDeleteResp]
  unfold authUserDeleteRespRoC authUserDeleteRespSubs
  iintro ⟨-, ⟨%ph, #H1, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold authUserDeleteRespCells
    iexists ph
    iframe H1
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*AuthUserDeleteResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def authUserDeleteRespOwnP (l : Loc) (c : AuthUserDeleteRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserDeleteResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.sizeCache' = sc ∧ ufWire authUserDeleteRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*AuthUserDeleteResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def authUserDeleteRespOwnC (l : Loc) (c : AuthUserDeleteRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), authUserDeleteRespOwnP l c sc ph)

/-- An owned `*AuthUserDeleteResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def authUserDeleteRespOwnFresh (l : Loc) (c : AuthUserDeleteRespC) : IProp GF :=
  iprop(∃ ph : Loc, authUserDeleteRespOwnP l c (cacheStore (authUserDeleteRespSize c)) ph ∗ authUserDeleteRespSubFresh ph c)

/-- Any owned `*AuthUserDeleteResponse`. -/
def authUserDeleteRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthUserDeleteResponse, l ↦ v)

/-- **A `*AuthUserDeleteResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages too. -/
def authUserDeleteRespDecSt (l : Loc) (c : AuthUserDeleteRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserDeleteResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem authUserDeleteRespDecSt_freeze (l : Loc) (c : AuthUserDeleteRespC) (hu : authUserDeleteRespUfValid c) (E : CoPset) :
    authUserDeleteRespDecSt (GF := GF) l c ⊢ |={E}=> authUserDeleteRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold authUserDeleteRespDecSt authUserDeleteRespOwnC authUserDeleteRespOwnP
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
theorem authUserDeleteRespDecSt_any (l : Loc) (c : AuthUserDeleteRespC) : authUserDeleteRespDecSt (GF := GF) l c ⊢ authUserDeleteRespAny l := by
  unfold authUserDeleteRespDecSt authUserDeleteRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a present sub-message of `src` merged into `c`'s
(allocated empty if nil), `src`'s unknown fields appended. -/
def authUserDeleteRespMergeC (c src : AuthUserDeleteRespC) : AuthUserDeleteRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.uf ++ src.uf⟩

theorem authUserDeleteRespMergeC_empty (src : AuthUserDeleteRespC) : authUserDeleteRespMergeC authUserDeleteRespEmpty src = src := by
  rcases src with ⟨_ | h, u⟩ <;>
    simp [authUserDeleteRespMergeC, authUserDeleteRespEmpty, hdrMergeC_empty]

/-- **The store of a `AuthUserDeleteResponse`** (`Store.lean`): each present sub-message a pointer to its own
store (`hdrTree`), an absent one nil. The unknown fields are not stored (a program's literal
cannot set them). -/
def authUserDeleteRespTree (m : AuthUserDeleteRespC) : VTree :=
  .strct etcdserverpb.AuthUserDeleteResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty)]
    [optHdrTree m.header]

/-- The levels of a `AuthUserDeleteResponse`: its own, and each present sub-message's. -/
def authUserDeleteRespLevels (c : AuthUserDeleteRespC) : List (FieldSchema × List w8) :=
  (authUserDeleteRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem authUserDeleteRespLevels_valid (c : AuthUserDeleteRespC) :
    (∀ p ∈ authUserDeleteRespLevels c, ufWire p.1 p.2) ↔ authUserDeleteRespUfValid c := by
  rcases c with ⟨_ | h, u⟩ <;> simp [authUserDeleteRespLevels, authUserDeleteRespUfValid]

open Iris.ProofMode in
theorem authUserDeleteRespRoC_valid (l : Loc) (c : AuthUserDeleteRespC) : authUserDeleteRespRoC (GF := GF) l c ⊢ ⌜authUserDeleteRespUfValid c⌝ := by
  unfold authUserDeleteRespRoC authUserDeleteRespSubs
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
/-- **`AuthUserDeleteResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthUserDeleteRespM : PbModelC GF where
  ty := etcdserverpb.AuthUserDeleteResponse.ty
  M := AuthUserDeleteRespC
  ro l m := iprop(∃ c, authUserDeleteRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := authUserDeleteRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserDeleteResponse))
  dec l m := iprop(∃ c, authUserDeleteRespOwnC l c ∗ ⌜id c = m⌝)
  C := AuthUserDeleteRespC
  roC := authUserDeleteRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := authUserDeleteRespLevels
  size := authUserDeleteRespSize
  tree := authUserDeleteRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := authUserDeleteRespRoC_valid l c $$ H
    ipureintro
    exact (authUserDeleteRespLevels_valid c).2 Hu
  decC := authUserDeleteRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthUserDeleteResponse`'s encoder**: `authUserDeleteRespEnc`, its `enc_ok` the round trip (a theorem: no axiom). -/
def pbAuthUserDeleteRespC : PbTypeC GF where
  data := pbAuthUserDeleteRespM
  encd := { enc := authUserDeleteRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨authUserDeleteRespDecodeC_enc c ((authUserDeleteRespLevels_valid c).1 hu) hs, authUserDeleteRespEnc_length c⟩ }

/-- **`AuthUserDeleteResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthUserDeleteRespO : PbOwned (pbAuthUserDeleteRespC (GF := GF)) where
  ownC := authUserDeleteRespOwnC
  ownCFresh := authUserDeleteRespOwnFresh
  anyC := authUserDeleteRespAny

@[simp] theorem pbEncC_pbAuthUserDeleteRespC (c : AuthUserDeleteRespC) : pbEncC (pbAuthUserDeleteRespC (GF := GF)) c = authUserDeleteRespEnc c := rfl
@[simp] theorem pbAuthUserDeleteRespC_ty : (pbAuthUserDeleteRespC (GF := GF)).data.ty = etcdserverpb.AuthUserDeleteResponse.ty := rfl
@[simp] theorem pbAuthUserDeleteRespC_roC : (pbAuthUserDeleteRespC (GF := GF)).data.roC = authUserDeleteRespRoC := rfl
@[simp] theorem pbAuthUserDeleteRespC_size : (pbAuthUserDeleteRespC (GF := GF)).data.size = authUserDeleteRespSize := rfl
@[simp] theorem pbAuthUserDeleteRespC_decC (l : Loc) (c : AuthUserDeleteRespC) :
    (pbAuthUserDeleteRespC (GF := GF)).data.decC l c = authUserDeleteRespOwnC l c := rfl
@[simp] theorem pbAuthUserDeleteRespC_blank (l : Loc) :
    (pbAuthUserDeleteRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthUserDeleteResponse)) := rfl
theorem pbAuthUserDeleteRespC_ufValid (c : AuthUserDeleteRespC) :
    (pbAuthUserDeleteRespC (GF := GF)).data.ufValid c ↔ authUserDeleteRespUfValid c := authUserDeleteRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `AuthUserDeleteResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem authUserDeleteRespOwnC_intro (l : Loc) (v : etcdserverpb.AuthUserDeleteResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire authUserDeleteRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      authUserDeleteRespOwnC (GF := GF) l ⟨oh, uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold authUserDeleteRespOwnC authUserDeleteRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
