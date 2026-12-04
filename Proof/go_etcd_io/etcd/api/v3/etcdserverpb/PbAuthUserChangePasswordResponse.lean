/-
**`etcdserverpb.AuthUserChangePasswordResponse` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03;
by the S4.1 recipe, from `PbPutResponse.lean` with its `PrevKv` removed): a nested instance with one
sub-message, `Header` (`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), in
the frozen message and in the owned one alike; the decoder and `Clone` freeze it before handing the
message out. The carrier, witness, owned and decoded objects are `PutResponse`'s with one sub-message
(`PbPutResponse.lean`'s header); `optHdr`, `hdrFz`, `optHdrFz`, `optHdrDec` are that file's.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserChangePasswordResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthUserChangePasswordResponse :=
  ⟨etcdserverpb.AuthUserChangePasswordResponse.ty⟩

theorem pbSchemaOf_authUserChangePasswordResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.AuthUserChangePasswordResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.AuthUserChangePasswordResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def authUserChangePasswordRespCells (l : Loc) (c : AuthUserChangePasswordRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthUserChangePasswordResponse, go!"Header"] ↦□ ph ∗ optHdrFz ph c.header)

/-- **The level's pointer fields frozen, with its frozen sub-messages.** -/
def authUserChangePasswordRespSubs (l : Loc) (c : AuthUserChangePasswordRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthUserChangePasswordResponse, go!"Header"] ↦□ ph ∗ optHdr ph c.header)

instance authUserChangePasswordRespCells_persistent (l : Loc) (c : AuthUserChangePasswordRespC) : Persistent (authUserChangePasswordRespCells (GF := GF) l c) := by
  unfold authUserChangePasswordRespCells; infer_instance

instance authUserChangePasswordRespSubs_persistent (l : Loc) (c : AuthUserChangePasswordRespC) : Persistent (authUserChangePasswordRespSubs (GF := GF) l c) := by
  unfold authUserChangePasswordRespSubs; infer_instance

instance authUserChangePasswordRespCells_timeless (l : Loc) (c : AuthUserChangePasswordRespC) : Timeless (authUserChangePasswordRespCells (GF := GF) l c) := by
  unfold authUserChangePasswordRespCells; infer_instance

open Iris.ProofMode in
theorem authUserChangePasswordRespCells_agree (l : Loc) (c1 c2 : AuthUserChangePasswordRespC) :
    authUserChangePasswordRespCells (GF := GF) l c1 ⊢ authUserChangePasswordRespCells l c2 -∗
      ⌜c1.header = c2.header⌝ := by
  unfold authUserChangePasswordRespCells
  iintro ⟨%ph, H1, Hh⟩ ⟨%ph', H1', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact a1

end defs

open Iris.ProofMode in
instance pbLevelCells_authUserChangePasswordResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthUserChangePasswordResponse where
  cells l uf n := iprop(∃ c : AuthUserChangePasswordRespC, authUserChangePasswordRespCells l c ∗ ⌜c.uf = uf ∧ authUserChangePasswordRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authUserChangePasswordRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold authUserChangePasswordRespSize
    rw [Ha, h1.1, h2.1]

theorem pbCells_authUserChangePasswordResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthUserChangePasswordResponse l uf n =
      iprop(∃ c : AuthUserChangePasswordRespC, authUserChangePasswordRespCells l c ∗ ⌜c.uf = uf ∧ authUserChangePasswordRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthUserChangePasswordResponse` holding exactly `c`.** -/
def authUserChangePasswordRespRoC (l : Loc) (c : AuthUserChangePasswordRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authUserChangePasswordRespSubs l c ∗ pbMsg etcdserverpb.AuthUserChangePasswordResponse l c.uf ∗
    ⌜ufWire authUserChangePasswordRespSchema c.uf⌝)

instance authUserChangePasswordRespRoC_persistent (l : Loc) (c : AuthUserChangePasswordRespC) : Persistent (authUserChangePasswordRespRoC (GF := GF) l c) := by
  unfold authUserChangePasswordRespRoC; infer_instance

/-- The present sub-messages' size caches fresh, for good. -/
def authUserChangePasswordRespSubFresh (ph : Loc) (c : AuthUserChangePasswordRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance authUserChangePasswordRespSubFresh_persistent (ph : Loc) (c : AuthUserChangePasswordRespC) :
    Persistent (authUserChangePasswordRespSubFresh (GF := GF) ph c) := by
  unfold authUserChangePasswordRespSubFresh
  rcases c with ⟨_ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbAuthUserChangePasswordRespC`'s
`PbCodecOk` witness). -/
def authUserChangePasswordRespFresh (l : Loc) (c : AuthUserChangePasswordRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.AuthUserChangePasswordResponse l c.uf (authUserChangePasswordRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.AuthUserChangePasswordResponse, go!"Header"] ↦□ ph ∗ authUserChangePasswordRespSubFresh ph c)

instance authUserChangePasswordRespFresh_persistent (l : Loc) (c : AuthUserChangePasswordRespC) : Persistent (authUserChangePasswordRespFresh (GF := GF) l c) := by
  unfold authUserChangePasswordRespFresh; infer_instance

open Iris.ProofMode in
theorem authUserChangePasswordRespRoC_cells (l : Loc) (c : AuthUserChangePasswordRespC) :
    authUserChangePasswordRespRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthUserChangePasswordResponse l c.uf (authUserChangePasswordRespSize c) := by
  rw [pbCells_authUserChangePasswordResp]
  unfold authUserChangePasswordRespRoC authUserChangePasswordRespSubs
  iintro ⟨-, ⟨%ph, #H1, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold authUserChangePasswordRespCells
    iexists ph
    iframe H1
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*AuthUserChangePasswordResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def authUserChangePasswordRespOwnP (l : Loc) (c : AuthUserChangePasswordRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserChangePasswordResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.sizeCache' = sc ∧ ufWire authUserChangePasswordRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*AuthUserChangePasswordResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def authUserChangePasswordRespOwnC (l : Loc) (c : AuthUserChangePasswordRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), authUserChangePasswordRespOwnP l c sc ph)

/-- An owned `*AuthUserChangePasswordResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def authUserChangePasswordRespOwnFresh (l : Loc) (c : AuthUserChangePasswordRespC) : IProp GF :=
  iprop(∃ ph : Loc, authUserChangePasswordRespOwnP l c (cacheStore (authUserChangePasswordRespSize c)) ph ∗ authUserChangePasswordRespSubFresh ph c)

/-- Any owned `*AuthUserChangePasswordResponse`. -/
def authUserChangePasswordRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthUserChangePasswordResponse, l ↦ v)

/-- **A `*AuthUserChangePasswordResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages too. -/
def authUserChangePasswordRespDecSt (l : Loc) (c : AuthUserChangePasswordRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserChangePasswordResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem authUserChangePasswordRespDecSt_freeze (l : Loc) (c : AuthUserChangePasswordRespC) (hu : authUserChangePasswordRespUfValid c) (E : CoPset) :
    authUserChangePasswordRespDecSt (GF := GF) l c ⊢ |={E}=> authUserChangePasswordRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold authUserChangePasswordRespDecSt authUserChangePasswordRespOwnC authUserChangePasswordRespOwnP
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
theorem authUserChangePasswordRespDecSt_any (l : Loc) (c : AuthUserChangePasswordRespC) : authUserChangePasswordRespDecSt (GF := GF) l c ⊢ authUserChangePasswordRespAny l := by
  unfold authUserChangePasswordRespDecSt authUserChangePasswordRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a present sub-message of `src` merged into `c`'s
(allocated empty if nil), `src`'s unknown fields appended. -/
def authUserChangePasswordRespMergeC (c src : AuthUserChangePasswordRespC) : AuthUserChangePasswordRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.uf ++ src.uf⟩

theorem authUserChangePasswordRespMergeC_empty (src : AuthUserChangePasswordRespC) : authUserChangePasswordRespMergeC authUserChangePasswordRespEmpty src = src := by
  rcases src with ⟨_ | h, u⟩ <;>
    simp [authUserChangePasswordRespMergeC, authUserChangePasswordRespEmpty, hdrMergeC_empty]

/-- **The store of a `AuthUserChangePasswordResponse`** (`Store.lean`): each present sub-message a pointer to its own
store (`hdrTree`), an absent one nil. The unknown fields are not stored (a program's literal
cannot set them). -/
def authUserChangePasswordRespTree (m : AuthUserChangePasswordRespC) : VTree :=
  .strct etcdserverpb.AuthUserChangePasswordResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty)]
    [optHdrTree m.header]

/-- The levels of a `AuthUserChangePasswordResponse`: its own, and each present sub-message's. -/
def authUserChangePasswordRespLevels (c : AuthUserChangePasswordRespC) : List (FieldSchema × List w8) :=
  (authUserChangePasswordRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem authUserChangePasswordRespLevels_valid (c : AuthUserChangePasswordRespC) :
    (∀ p ∈ authUserChangePasswordRespLevels c, ufWire p.1 p.2) ↔ authUserChangePasswordRespUfValid c := by
  rcases c with ⟨_ | h, u⟩ <;> simp [authUserChangePasswordRespLevels, authUserChangePasswordRespUfValid]

open Iris.ProofMode in
theorem authUserChangePasswordRespRoC_valid (l : Loc) (c : AuthUserChangePasswordRespC) : authUserChangePasswordRespRoC (GF := GF) l c ⊢ ⌜authUserChangePasswordRespUfValid c⌝ := by
  unfold authUserChangePasswordRespRoC authUserChangePasswordRespSubs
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
/-- **`AuthUserChangePasswordResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthUserChangePasswordRespM : PbModelC GF where
  ty := etcdserverpb.AuthUserChangePasswordResponse.ty
  M := AuthUserChangePasswordRespC
  ro l m := iprop(∃ c, authUserChangePasswordRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := authUserChangePasswordRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserChangePasswordResponse))
  dec l m := iprop(∃ c, authUserChangePasswordRespOwnC l c ∗ ⌜id c = m⌝)
  C := AuthUserChangePasswordRespC
  roC := authUserChangePasswordRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := authUserChangePasswordRespLevels
  size := authUserChangePasswordRespSize
  tree := authUserChangePasswordRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := authUserChangePasswordRespRoC_valid l c $$ H
    ipureintro
    exact (authUserChangePasswordRespLevels_valid c).2 Hu
  decC := authUserChangePasswordRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthUserChangePasswordResponse`'s encoder**: `authUserChangePasswordRespEnc`, its `enc_ok` the round trip (a theorem: no axiom). -/
def pbAuthUserChangePasswordRespC : PbTypeC GF where
  data := pbAuthUserChangePasswordRespM
  encd := { enc := authUserChangePasswordRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨authUserChangePasswordRespDecodeC_enc c ((authUserChangePasswordRespLevels_valid c).1 hu) hs, authUserChangePasswordRespEnc_length c⟩ }

/-- **`AuthUserChangePasswordResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthUserChangePasswordRespO : PbOwned (pbAuthUserChangePasswordRespC (GF := GF)) where
  ownC := authUserChangePasswordRespOwnC
  ownCFresh := authUserChangePasswordRespOwnFresh
  anyC := authUserChangePasswordRespAny

@[simp] theorem pbEncC_pbAuthUserChangePasswordRespC (c : AuthUserChangePasswordRespC) : pbEncC (pbAuthUserChangePasswordRespC (GF := GF)) c = authUserChangePasswordRespEnc c := rfl
@[simp] theorem pbAuthUserChangePasswordRespC_ty : (pbAuthUserChangePasswordRespC (GF := GF)).data.ty = etcdserverpb.AuthUserChangePasswordResponse.ty := rfl
@[simp] theorem pbAuthUserChangePasswordRespC_roC : (pbAuthUserChangePasswordRespC (GF := GF)).data.roC = authUserChangePasswordRespRoC := rfl
@[simp] theorem pbAuthUserChangePasswordRespC_size : (pbAuthUserChangePasswordRespC (GF := GF)).data.size = authUserChangePasswordRespSize := rfl
@[simp] theorem pbAuthUserChangePasswordRespC_decC (l : Loc) (c : AuthUserChangePasswordRespC) :
    (pbAuthUserChangePasswordRespC (GF := GF)).data.decC l c = authUserChangePasswordRespOwnC l c := rfl
@[simp] theorem pbAuthUserChangePasswordRespC_blank (l : Loc) :
    (pbAuthUserChangePasswordRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthUserChangePasswordResponse)) := rfl
theorem pbAuthUserChangePasswordRespC_ufValid (c : AuthUserChangePasswordRespC) :
    (pbAuthUserChangePasswordRespC (GF := GF)).data.ufValid c ↔ authUserChangePasswordRespUfValid c := authUserChangePasswordRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `AuthUserChangePasswordResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem authUserChangePasswordRespOwnC_intro (l : Loc) (v : etcdserverpb.AuthUserChangePasswordResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire authUserChangePasswordRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      authUserChangePasswordRespOwnC (GF := GF) l ⟨oh, uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold authUserChangePasswordRespOwnC authUserChangePasswordRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
