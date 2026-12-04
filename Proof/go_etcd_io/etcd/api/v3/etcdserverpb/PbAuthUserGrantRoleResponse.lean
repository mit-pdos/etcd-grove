/-
**`etcdserverpb.AuthUserGrantRoleResponse` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03;
by the S4.1 recipe, from `PbPutResponse.lean` with its `PrevKv` removed): a nested instance with one
sub-message, `Header` (`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), in
the frozen message and in the owned one alike; the decoder and `Clone` freeze it before handing the
message out. The carrier, witness, owned and decoded objects are `PutResponse`'s with one sub-message
(`PbPutResponse.lean`'s header); `optHdr`, `hdrFz`, `optHdrFz`, `optHdrDec` are that file's.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGrantRoleResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthUserGrantRoleResponse :=
  ⟨etcdserverpb.AuthUserGrantRoleResponse.ty⟩

theorem pbSchemaOf_authUserGrantRoleResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.AuthUserGrantRoleResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.AuthUserGrantRoleResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def authUserGrantRoleRespCells (l : Loc) (c : AuthUserGrantRoleRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthUserGrantRoleResponse, go!"Header"] ↦□ ph ∗ optHdrFz ph c.header)

/-- **The level's pointer fields frozen, with its frozen sub-messages.** -/
def authUserGrantRoleRespSubs (l : Loc) (c : AuthUserGrantRoleRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthUserGrantRoleResponse, go!"Header"] ↦□ ph ∗ optHdr ph c.header)

instance authUserGrantRoleRespCells_persistent (l : Loc) (c : AuthUserGrantRoleRespC) : Persistent (authUserGrantRoleRespCells (GF := GF) l c) := by
  unfold authUserGrantRoleRespCells; infer_instance

instance authUserGrantRoleRespSubs_persistent (l : Loc) (c : AuthUserGrantRoleRespC) : Persistent (authUserGrantRoleRespSubs (GF := GF) l c) := by
  unfold authUserGrantRoleRespSubs; infer_instance

instance authUserGrantRoleRespCells_timeless (l : Loc) (c : AuthUserGrantRoleRespC) : Timeless (authUserGrantRoleRespCells (GF := GF) l c) := by
  unfold authUserGrantRoleRespCells; infer_instance

open Iris.ProofMode in
theorem authUserGrantRoleRespCells_agree (l : Loc) (c1 c2 : AuthUserGrantRoleRespC) :
    authUserGrantRoleRespCells (GF := GF) l c1 ⊢ authUserGrantRoleRespCells l c2 -∗
      ⌜c1.header = c2.header⌝ := by
  unfold authUserGrantRoleRespCells
  iintro ⟨%ph, H1, Hh⟩ ⟨%ph', H1', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact a1

end defs

open Iris.ProofMode in
instance pbLevelCells_authUserGrantRoleResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthUserGrantRoleResponse where
  cells l uf n := iprop(∃ c : AuthUserGrantRoleRespC, authUserGrantRoleRespCells l c ∗ ⌜c.uf = uf ∧ authUserGrantRoleRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authUserGrantRoleRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold authUserGrantRoleRespSize
    rw [Ha, h1.1, h2.1]

theorem pbCells_authUserGrantRoleResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthUserGrantRoleResponse l uf n =
      iprop(∃ c : AuthUserGrantRoleRespC, authUserGrantRoleRespCells l c ∗ ⌜c.uf = uf ∧ authUserGrantRoleRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthUserGrantRoleResponse` holding exactly `c`.** -/
def authUserGrantRoleRespRoC (l : Loc) (c : AuthUserGrantRoleRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authUserGrantRoleRespSubs l c ∗ pbMsg etcdserverpb.AuthUserGrantRoleResponse l c.uf ∗
    ⌜ufWire authUserGrantRoleRespSchema c.uf⌝)

instance authUserGrantRoleRespRoC_persistent (l : Loc) (c : AuthUserGrantRoleRespC) : Persistent (authUserGrantRoleRespRoC (GF := GF) l c) := by
  unfold authUserGrantRoleRespRoC; infer_instance

/-- The present sub-messages' size caches fresh, for good. -/
def authUserGrantRoleRespSubFresh (ph : Loc) (c : AuthUserGrantRoleRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance authUserGrantRoleRespSubFresh_persistent (ph : Loc) (c : AuthUserGrantRoleRespC) :
    Persistent (authUserGrantRoleRespSubFresh (GF := GF) ph c) := by
  unfold authUserGrantRoleRespSubFresh
  rcases c with ⟨_ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbAuthUserGrantRoleRespC`'s
`PbCodecOk` witness). -/
def authUserGrantRoleRespFresh (l : Loc) (c : AuthUserGrantRoleRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.AuthUserGrantRoleResponse l c.uf (authUserGrantRoleRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.AuthUserGrantRoleResponse, go!"Header"] ↦□ ph ∗ authUserGrantRoleRespSubFresh ph c)

instance authUserGrantRoleRespFresh_persistent (l : Loc) (c : AuthUserGrantRoleRespC) : Persistent (authUserGrantRoleRespFresh (GF := GF) l c) := by
  unfold authUserGrantRoleRespFresh; infer_instance

open Iris.ProofMode in
theorem authUserGrantRoleRespRoC_cells (l : Loc) (c : AuthUserGrantRoleRespC) :
    authUserGrantRoleRespRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthUserGrantRoleResponse l c.uf (authUserGrantRoleRespSize c) := by
  rw [pbCells_authUserGrantRoleResp]
  unfold authUserGrantRoleRespRoC authUserGrantRoleRespSubs
  iintro ⟨-, ⟨%ph, #H1, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold authUserGrantRoleRespCells
    iexists ph
    iframe H1
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*AuthUserGrantRoleResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def authUserGrantRoleRespOwnP (l : Loc) (c : AuthUserGrantRoleRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserGrantRoleResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.sizeCache' = sc ∧ ufWire authUserGrantRoleRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*AuthUserGrantRoleResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def authUserGrantRoleRespOwnC (l : Loc) (c : AuthUserGrantRoleRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), authUserGrantRoleRespOwnP l c sc ph)

/-- An owned `*AuthUserGrantRoleResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def authUserGrantRoleRespOwnFresh (l : Loc) (c : AuthUserGrantRoleRespC) : IProp GF :=
  iprop(∃ ph : Loc, authUserGrantRoleRespOwnP l c (cacheStore (authUserGrantRoleRespSize c)) ph ∗ authUserGrantRoleRespSubFresh ph c)

/-- Any owned `*AuthUserGrantRoleResponse`. -/
def authUserGrantRoleRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthUserGrantRoleResponse, l ↦ v)

/-- **A `*AuthUserGrantRoleResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages too. -/
def authUserGrantRoleRespDecSt (l : Loc) (c : AuthUserGrantRoleRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserGrantRoleResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem authUserGrantRoleRespDecSt_freeze (l : Loc) (c : AuthUserGrantRoleRespC) (hu : authUserGrantRoleRespUfValid c) (E : CoPset) :
    authUserGrantRoleRespDecSt (GF := GF) l c ⊢ |={E}=> authUserGrantRoleRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold authUserGrantRoleRespDecSt authUserGrantRoleRespOwnC authUserGrantRoleRespOwnP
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
theorem authUserGrantRoleRespDecSt_any (l : Loc) (c : AuthUserGrantRoleRespC) : authUserGrantRoleRespDecSt (GF := GF) l c ⊢ authUserGrantRoleRespAny l := by
  unfold authUserGrantRoleRespDecSt authUserGrantRoleRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a present sub-message of `src` merged into `c`'s
(allocated empty if nil), `src`'s unknown fields appended. -/
def authUserGrantRoleRespMergeC (c src : AuthUserGrantRoleRespC) : AuthUserGrantRoleRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.uf ++ src.uf⟩

theorem authUserGrantRoleRespMergeC_empty (src : AuthUserGrantRoleRespC) : authUserGrantRoleRespMergeC authUserGrantRoleRespEmpty src = src := by
  rcases src with ⟨_ | h, u⟩ <;>
    simp [authUserGrantRoleRespMergeC, authUserGrantRoleRespEmpty, hdrMergeC_empty]

/-- **The store of a `AuthUserGrantRoleResponse`** (`Store.lean`): each present sub-message a pointer to its own
store (`hdrTree`), an absent one nil. The unknown fields are not stored (a program's literal
cannot set them). -/
def authUserGrantRoleRespTree (m : AuthUserGrantRoleRespC) : VTree :=
  .strct etcdserverpb.AuthUserGrantRoleResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty)]
    [optHdrTree m.header]

/-- The levels of a `AuthUserGrantRoleResponse`: its own, and each present sub-message's. -/
def authUserGrantRoleRespLevels (c : AuthUserGrantRoleRespC) : List (FieldSchema × List w8) :=
  (authUserGrantRoleRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem authUserGrantRoleRespLevels_valid (c : AuthUserGrantRoleRespC) :
    (∀ p ∈ authUserGrantRoleRespLevels c, ufWire p.1 p.2) ↔ authUserGrantRoleRespUfValid c := by
  rcases c with ⟨_ | h, u⟩ <;> simp [authUserGrantRoleRespLevels, authUserGrantRoleRespUfValid]

open Iris.ProofMode in
theorem authUserGrantRoleRespRoC_valid (l : Loc) (c : AuthUserGrantRoleRespC) : authUserGrantRoleRespRoC (GF := GF) l c ⊢ ⌜authUserGrantRoleRespUfValid c⌝ := by
  unfold authUserGrantRoleRespRoC authUserGrantRoleRespSubs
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
/-- **`AuthUserGrantRoleResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthUserGrantRoleRespM : PbModelC GF where
  ty := etcdserverpb.AuthUserGrantRoleResponse.ty
  M := AuthUserGrantRoleRespC
  ro l m := iprop(∃ c, authUserGrantRoleRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := authUserGrantRoleRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserGrantRoleResponse))
  dec l m := iprop(∃ c, authUserGrantRoleRespOwnC l c ∗ ⌜id c = m⌝)
  C := AuthUserGrantRoleRespC
  roC := authUserGrantRoleRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := authUserGrantRoleRespLevels
  size := authUserGrantRoleRespSize
  tree := authUserGrantRoleRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := authUserGrantRoleRespRoC_valid l c $$ H
    ipureintro
    exact (authUserGrantRoleRespLevels_valid c).2 Hu
  decC := authUserGrantRoleRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthUserGrantRoleResponse`'s encoder**: `authUserGrantRoleRespEnc`, its `enc_ok` the round trip (a theorem: no axiom). -/
def pbAuthUserGrantRoleRespC : PbTypeC GF where
  data := pbAuthUserGrantRoleRespM
  encd := { enc := authUserGrantRoleRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨authUserGrantRoleRespDecodeC_enc c ((authUserGrantRoleRespLevels_valid c).1 hu) hs, authUserGrantRoleRespEnc_length c⟩ }

/-- **`AuthUserGrantRoleResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthUserGrantRoleRespO : PbOwned (pbAuthUserGrantRoleRespC (GF := GF)) where
  ownC := authUserGrantRoleRespOwnC
  ownCFresh := authUserGrantRoleRespOwnFresh
  anyC := authUserGrantRoleRespAny

@[simp] theorem pbEncC_pbAuthUserGrantRoleRespC (c : AuthUserGrantRoleRespC) : pbEncC (pbAuthUserGrantRoleRespC (GF := GF)) c = authUserGrantRoleRespEnc c := rfl
@[simp] theorem pbAuthUserGrantRoleRespC_ty : (pbAuthUserGrantRoleRespC (GF := GF)).data.ty = etcdserverpb.AuthUserGrantRoleResponse.ty := rfl
@[simp] theorem pbAuthUserGrantRoleRespC_roC : (pbAuthUserGrantRoleRespC (GF := GF)).data.roC = authUserGrantRoleRespRoC := rfl
@[simp] theorem pbAuthUserGrantRoleRespC_size : (pbAuthUserGrantRoleRespC (GF := GF)).data.size = authUserGrantRoleRespSize := rfl
@[simp] theorem pbAuthUserGrantRoleRespC_decC (l : Loc) (c : AuthUserGrantRoleRespC) :
    (pbAuthUserGrantRoleRespC (GF := GF)).data.decC l c = authUserGrantRoleRespOwnC l c := rfl
@[simp] theorem pbAuthUserGrantRoleRespC_blank (l : Loc) :
    (pbAuthUserGrantRoleRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthUserGrantRoleResponse)) := rfl
theorem pbAuthUserGrantRoleRespC_ufValid (c : AuthUserGrantRoleRespC) :
    (pbAuthUserGrantRoleRespC (GF := GF)).data.ufValid c ↔ authUserGrantRoleRespUfValid c := authUserGrantRoleRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `AuthUserGrantRoleResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem authUserGrantRoleRespOwnC_intro (l : Loc) (v : etcdserverpb.AuthUserGrantRoleResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire authUserGrantRoleRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      authUserGrantRoleRespOwnC (GF := GF) l ⟨oh, uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold authUserGrantRoleRespOwnC authUserGrantRoleRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
