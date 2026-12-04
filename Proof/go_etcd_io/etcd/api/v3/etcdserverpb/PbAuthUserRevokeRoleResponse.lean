/-
**`etcdserverpb.AuthUserRevokeRoleResponse` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03;
by the S4.1 recipe, from `PbPutResponse.lean` with its `PrevKv` removed): a nested instance with one
sub-message, `Header` (`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), in
the frozen message and in the owned one alike; the decoder and `Clone` freeze it before handing the
message out. The carrier, witness, owned and decoded objects are `PutResponse`'s with one sub-message
(`PbPutResponse.lean`'s header); `optHdr`, `hdrFz`, `optHdrFz`, `optHdrDec` are that file's.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserRevokeRoleResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthUserRevokeRoleResponse :=
  ⟨etcdserverpb.AuthUserRevokeRoleResponse.ty⟩

theorem pbSchemaOf_authUserRevokeRoleResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.AuthUserRevokeRoleResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.AuthUserRevokeRoleResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def authUserRevokeRoleRespCells (l : Loc) (c : AuthUserRevokeRoleRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthUserRevokeRoleResponse, go!"Header"] ↦□ ph ∗ optHdrFz ph c.header)

/-- **The level's pointer fields frozen, with its frozen sub-messages.** -/
def authUserRevokeRoleRespSubs (l : Loc) (c : AuthUserRevokeRoleRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthUserRevokeRoleResponse, go!"Header"] ↦□ ph ∗ optHdr ph c.header)

instance authUserRevokeRoleRespCells_persistent (l : Loc) (c : AuthUserRevokeRoleRespC) : Persistent (authUserRevokeRoleRespCells (GF := GF) l c) := by
  unfold authUserRevokeRoleRespCells; infer_instance

instance authUserRevokeRoleRespSubs_persistent (l : Loc) (c : AuthUserRevokeRoleRespC) : Persistent (authUserRevokeRoleRespSubs (GF := GF) l c) := by
  unfold authUserRevokeRoleRespSubs; infer_instance

instance authUserRevokeRoleRespCells_timeless (l : Loc) (c : AuthUserRevokeRoleRespC) : Timeless (authUserRevokeRoleRespCells (GF := GF) l c) := by
  unfold authUserRevokeRoleRespCells; infer_instance

open Iris.ProofMode in
theorem authUserRevokeRoleRespCells_agree (l : Loc) (c1 c2 : AuthUserRevokeRoleRespC) :
    authUserRevokeRoleRespCells (GF := GF) l c1 ⊢ authUserRevokeRoleRespCells l c2 -∗
      ⌜c1.header = c2.header⌝ := by
  unfold authUserRevokeRoleRespCells
  iintro ⟨%ph, H1, Hh⟩ ⟨%ph', H1', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact a1

end defs

open Iris.ProofMode in
instance pbLevelCells_authUserRevokeRoleResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthUserRevokeRoleResponse where
  cells l uf n := iprop(∃ c : AuthUserRevokeRoleRespC, authUserRevokeRoleRespCells l c ∗ ⌜c.uf = uf ∧ authUserRevokeRoleRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authUserRevokeRoleRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold authUserRevokeRoleRespSize
    rw [Ha, h1.1, h2.1]

theorem pbCells_authUserRevokeRoleResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthUserRevokeRoleResponse l uf n =
      iprop(∃ c : AuthUserRevokeRoleRespC, authUserRevokeRoleRespCells l c ∗ ⌜c.uf = uf ∧ authUserRevokeRoleRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthUserRevokeRoleResponse` holding exactly `c`.** -/
def authUserRevokeRoleRespRoC (l : Loc) (c : AuthUserRevokeRoleRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authUserRevokeRoleRespSubs l c ∗ pbMsg etcdserverpb.AuthUserRevokeRoleResponse l c.uf ∗
    ⌜ufWire authUserRevokeRoleRespSchema c.uf⌝)

instance authUserRevokeRoleRespRoC_persistent (l : Loc) (c : AuthUserRevokeRoleRespC) : Persistent (authUserRevokeRoleRespRoC (GF := GF) l c) := by
  unfold authUserRevokeRoleRespRoC; infer_instance

/-- The present sub-messages' size caches fresh, for good. -/
def authUserRevokeRoleRespSubFresh (ph : Loc) (c : AuthUserRevokeRoleRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance authUserRevokeRoleRespSubFresh_persistent (ph : Loc) (c : AuthUserRevokeRoleRespC) :
    Persistent (authUserRevokeRoleRespSubFresh (GF := GF) ph c) := by
  unfold authUserRevokeRoleRespSubFresh
  rcases c with ⟨_ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbAuthUserRevokeRoleRespC`'s
`PbCodecOk` witness). -/
def authUserRevokeRoleRespFresh (l : Loc) (c : AuthUserRevokeRoleRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.AuthUserRevokeRoleResponse l c.uf (authUserRevokeRoleRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.AuthUserRevokeRoleResponse, go!"Header"] ↦□ ph ∗ authUserRevokeRoleRespSubFresh ph c)

instance authUserRevokeRoleRespFresh_persistent (l : Loc) (c : AuthUserRevokeRoleRespC) : Persistent (authUserRevokeRoleRespFresh (GF := GF) l c) := by
  unfold authUserRevokeRoleRespFresh; infer_instance

open Iris.ProofMode in
theorem authUserRevokeRoleRespRoC_cells (l : Loc) (c : AuthUserRevokeRoleRespC) :
    authUserRevokeRoleRespRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthUserRevokeRoleResponse l c.uf (authUserRevokeRoleRespSize c) := by
  rw [pbCells_authUserRevokeRoleResp]
  unfold authUserRevokeRoleRespRoC authUserRevokeRoleRespSubs
  iintro ⟨-, ⟨%ph, #H1, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold authUserRevokeRoleRespCells
    iexists ph
    iframe H1
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*AuthUserRevokeRoleResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def authUserRevokeRoleRespOwnP (l : Loc) (c : AuthUserRevokeRoleRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserRevokeRoleResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.sizeCache' = sc ∧ ufWire authUserRevokeRoleRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*AuthUserRevokeRoleResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def authUserRevokeRoleRespOwnC (l : Loc) (c : AuthUserRevokeRoleRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), authUserRevokeRoleRespOwnP l c sc ph)

/-- An owned `*AuthUserRevokeRoleResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def authUserRevokeRoleRespOwnFresh (l : Loc) (c : AuthUserRevokeRoleRespC) : IProp GF :=
  iprop(∃ ph : Loc, authUserRevokeRoleRespOwnP l c (cacheStore (authUserRevokeRoleRespSize c)) ph ∗ authUserRevokeRoleRespSubFresh ph c)

/-- Any owned `*AuthUserRevokeRoleResponse`. -/
def authUserRevokeRoleRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthUserRevokeRoleResponse, l ↦ v)

/-- **A `*AuthUserRevokeRoleResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages too. -/
def authUserRevokeRoleRespDecSt (l : Loc) (c : AuthUserRevokeRoleRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserRevokeRoleResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem authUserRevokeRoleRespDecSt_freeze (l : Loc) (c : AuthUserRevokeRoleRespC) (hu : authUserRevokeRoleRespUfValid c) (E : CoPset) :
    authUserRevokeRoleRespDecSt (GF := GF) l c ⊢ |={E}=> authUserRevokeRoleRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold authUserRevokeRoleRespDecSt authUserRevokeRoleRespOwnC authUserRevokeRoleRespOwnP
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
theorem authUserRevokeRoleRespDecSt_any (l : Loc) (c : AuthUserRevokeRoleRespC) : authUserRevokeRoleRespDecSt (GF := GF) l c ⊢ authUserRevokeRoleRespAny l := by
  unfold authUserRevokeRoleRespDecSt authUserRevokeRoleRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a present sub-message of `src` merged into `c`'s
(allocated empty if nil), `src`'s unknown fields appended. -/
def authUserRevokeRoleRespMergeC (c src : AuthUserRevokeRoleRespC) : AuthUserRevokeRoleRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.uf ++ src.uf⟩

theorem authUserRevokeRoleRespMergeC_empty (src : AuthUserRevokeRoleRespC) : authUserRevokeRoleRespMergeC authUserRevokeRoleRespEmpty src = src := by
  rcases src with ⟨_ | h, u⟩ <;>
    simp [authUserRevokeRoleRespMergeC, authUserRevokeRoleRespEmpty, hdrMergeC_empty]

/-- **The store of a `AuthUserRevokeRoleResponse`** (`Store.lean`): each present sub-message a pointer to its own
store (`hdrTree`), an absent one nil. The unknown fields are not stored (a program's literal
cannot set them). -/
def authUserRevokeRoleRespTree (m : AuthUserRevokeRoleRespC) : VTree :=
  .strct etcdserverpb.AuthUserRevokeRoleResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty)]
    [optHdrTree m.header]

/-- The levels of a `AuthUserRevokeRoleResponse`: its own, and each present sub-message's. -/
def authUserRevokeRoleRespLevels (c : AuthUserRevokeRoleRespC) : List (FieldSchema × List w8) :=
  (authUserRevokeRoleRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem authUserRevokeRoleRespLevels_valid (c : AuthUserRevokeRoleRespC) :
    (∀ p ∈ authUserRevokeRoleRespLevels c, ufWire p.1 p.2) ↔ authUserRevokeRoleRespUfValid c := by
  rcases c with ⟨_ | h, u⟩ <;> simp [authUserRevokeRoleRespLevels, authUserRevokeRoleRespUfValid]

open Iris.ProofMode in
theorem authUserRevokeRoleRespRoC_valid (l : Loc) (c : AuthUserRevokeRoleRespC) : authUserRevokeRoleRespRoC (GF := GF) l c ⊢ ⌜authUserRevokeRoleRespUfValid c⌝ := by
  unfold authUserRevokeRoleRespRoC authUserRevokeRoleRespSubs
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
/-- **`AuthUserRevokeRoleResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthUserRevokeRoleRespM : PbModelC GF where
  ty := etcdserverpb.AuthUserRevokeRoleResponse.ty
  M := AuthUserRevokeRoleRespC
  ro l m := iprop(∃ c, authUserRevokeRoleRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := authUserRevokeRoleRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserRevokeRoleResponse))
  dec l m := iprop(∃ c, authUserRevokeRoleRespOwnC l c ∗ ⌜id c = m⌝)
  C := AuthUserRevokeRoleRespC
  roC := authUserRevokeRoleRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := authUserRevokeRoleRespLevels
  size := authUserRevokeRoleRespSize
  tree := authUserRevokeRoleRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := authUserRevokeRoleRespRoC_valid l c $$ H
    ipureintro
    exact (authUserRevokeRoleRespLevels_valid c).2 Hu
  decC := authUserRevokeRoleRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthUserRevokeRoleResponse`'s encoder**: `authUserRevokeRoleRespEnc`, its `enc_ok` the round trip (a theorem: no axiom). -/
def pbAuthUserRevokeRoleRespC : PbTypeC GF where
  data := pbAuthUserRevokeRoleRespM
  encd := { enc := authUserRevokeRoleRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨authUserRevokeRoleRespDecodeC_enc c ((authUserRevokeRoleRespLevels_valid c).1 hu) hs, authUserRevokeRoleRespEnc_length c⟩ }

/-- **`AuthUserRevokeRoleResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthUserRevokeRoleRespO : PbOwned (pbAuthUserRevokeRoleRespC (GF := GF)) where
  ownC := authUserRevokeRoleRespOwnC
  ownCFresh := authUserRevokeRoleRespOwnFresh
  anyC := authUserRevokeRoleRespAny

@[simp] theorem pbEncC_pbAuthUserRevokeRoleRespC (c : AuthUserRevokeRoleRespC) : pbEncC (pbAuthUserRevokeRoleRespC (GF := GF)) c = authUserRevokeRoleRespEnc c := rfl
@[simp] theorem pbAuthUserRevokeRoleRespC_ty : (pbAuthUserRevokeRoleRespC (GF := GF)).data.ty = etcdserverpb.AuthUserRevokeRoleResponse.ty := rfl
@[simp] theorem pbAuthUserRevokeRoleRespC_roC : (pbAuthUserRevokeRoleRespC (GF := GF)).data.roC = authUserRevokeRoleRespRoC := rfl
@[simp] theorem pbAuthUserRevokeRoleRespC_size : (pbAuthUserRevokeRoleRespC (GF := GF)).data.size = authUserRevokeRoleRespSize := rfl
@[simp] theorem pbAuthUserRevokeRoleRespC_decC (l : Loc) (c : AuthUserRevokeRoleRespC) :
    (pbAuthUserRevokeRoleRespC (GF := GF)).data.decC l c = authUserRevokeRoleRespOwnC l c := rfl
@[simp] theorem pbAuthUserRevokeRoleRespC_blank (l : Loc) :
    (pbAuthUserRevokeRoleRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthUserRevokeRoleResponse)) := rfl
theorem pbAuthUserRevokeRoleRespC_ufValid (c : AuthUserRevokeRoleRespC) :
    (pbAuthUserRevokeRoleRespC (GF := GF)).data.ufValid c ↔ authUserRevokeRoleRespUfValid c := authUserRevokeRoleRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `AuthUserRevokeRoleResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem authUserRevokeRoleRespOwnC_intro (l : Loc) (v : etcdserverpb.AuthUserRevokeRoleResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire authUserRevokeRoleRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      authUserRevokeRoleRespOwnC (GF := GF) l ⟨oh, uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold authUserRevokeRoleRespOwnC authUserRevokeRoleRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
