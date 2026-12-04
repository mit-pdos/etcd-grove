/-
**`etcdserverpb.AuthRoleDeleteResponse` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03;
by the S4.1 recipe, from `PbPutResponse.lean` with its `PrevKv` removed): a nested instance with one
sub-message, `Header` (`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), in
the frozen message and in the owned one alike; the decoder and `Clone` freeze it before handing the
message out. The carrier, witness, owned and decoded objects are `PutResponse`'s with one sub-message
(`PbPutResponse.lean`'s header); `optHdr`, `hdrFz`, `optHdrFz`, `optHdrDec` are that file's.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleDeleteResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthRoleDeleteResponse :=
  ⟨etcdserverpb.AuthRoleDeleteResponse.ty⟩

theorem pbSchemaOf_authRoleDeleteResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.AuthRoleDeleteResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.AuthRoleDeleteResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def authRoleDeleteRespCells (l : Loc) (c : AuthRoleDeleteRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthRoleDeleteResponse, go!"Header"] ↦□ ph ∗ optHdrFz ph c.header)

/-- **The level's pointer fields frozen, with its frozen sub-messages.** -/
def authRoleDeleteRespSubs (l : Loc) (c : AuthRoleDeleteRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthRoleDeleteResponse, go!"Header"] ↦□ ph ∗ optHdr ph c.header)

instance authRoleDeleteRespCells_persistent (l : Loc) (c : AuthRoleDeleteRespC) : Persistent (authRoleDeleteRespCells (GF := GF) l c) := by
  unfold authRoleDeleteRespCells; infer_instance

instance authRoleDeleteRespSubs_persistent (l : Loc) (c : AuthRoleDeleteRespC) : Persistent (authRoleDeleteRespSubs (GF := GF) l c) := by
  unfold authRoleDeleteRespSubs; infer_instance

instance authRoleDeleteRespCells_timeless (l : Loc) (c : AuthRoleDeleteRespC) : Timeless (authRoleDeleteRespCells (GF := GF) l c) := by
  unfold authRoleDeleteRespCells; infer_instance

open Iris.ProofMode in
theorem authRoleDeleteRespCells_agree (l : Loc) (c1 c2 : AuthRoleDeleteRespC) :
    authRoleDeleteRespCells (GF := GF) l c1 ⊢ authRoleDeleteRespCells l c2 -∗
      ⌜c1.header = c2.header⌝ := by
  unfold authRoleDeleteRespCells
  iintro ⟨%ph, H1, Hh⟩ ⟨%ph', H1', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact a1

end defs

open Iris.ProofMode in
instance pbLevelCells_authRoleDeleteResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthRoleDeleteResponse where
  cells l uf n := iprop(∃ c : AuthRoleDeleteRespC, authRoleDeleteRespCells l c ∗ ⌜c.uf = uf ∧ authRoleDeleteRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authRoleDeleteRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold authRoleDeleteRespSize
    rw [Ha, h1.1, h2.1]

theorem pbCells_authRoleDeleteResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthRoleDeleteResponse l uf n =
      iprop(∃ c : AuthRoleDeleteRespC, authRoleDeleteRespCells l c ∗ ⌜c.uf = uf ∧ authRoleDeleteRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthRoleDeleteResponse` holding exactly `c`.** -/
def authRoleDeleteRespRoC (l : Loc) (c : AuthRoleDeleteRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authRoleDeleteRespSubs l c ∗ pbMsg etcdserverpb.AuthRoleDeleteResponse l c.uf ∗
    ⌜ufWire authRoleDeleteRespSchema c.uf⌝)

instance authRoleDeleteRespRoC_persistent (l : Loc) (c : AuthRoleDeleteRespC) : Persistent (authRoleDeleteRespRoC (GF := GF) l c) := by
  unfold authRoleDeleteRespRoC; infer_instance

/-- The present sub-messages' size caches fresh, for good. -/
def authRoleDeleteRespSubFresh (ph : Loc) (c : AuthRoleDeleteRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance authRoleDeleteRespSubFresh_persistent (ph : Loc) (c : AuthRoleDeleteRespC) :
    Persistent (authRoleDeleteRespSubFresh (GF := GF) ph c) := by
  unfold authRoleDeleteRespSubFresh
  rcases c with ⟨_ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbAuthRoleDeleteRespC`'s
`PbCodecOk` witness). -/
def authRoleDeleteRespFresh (l : Loc) (c : AuthRoleDeleteRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.AuthRoleDeleteResponse l c.uf (authRoleDeleteRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.AuthRoleDeleteResponse, go!"Header"] ↦□ ph ∗ authRoleDeleteRespSubFresh ph c)

instance authRoleDeleteRespFresh_persistent (l : Loc) (c : AuthRoleDeleteRespC) : Persistent (authRoleDeleteRespFresh (GF := GF) l c) := by
  unfold authRoleDeleteRespFresh; infer_instance

open Iris.ProofMode in
theorem authRoleDeleteRespRoC_cells (l : Loc) (c : AuthRoleDeleteRespC) :
    authRoleDeleteRespRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthRoleDeleteResponse l c.uf (authRoleDeleteRespSize c) := by
  rw [pbCells_authRoleDeleteResp]
  unfold authRoleDeleteRespRoC authRoleDeleteRespSubs
  iintro ⟨-, ⟨%ph, #H1, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold authRoleDeleteRespCells
    iexists ph
    iframe H1
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*AuthRoleDeleteResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def authRoleDeleteRespOwnP (l : Loc) (c : AuthRoleDeleteRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleDeleteResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.sizeCache' = sc ∧ ufWire authRoleDeleteRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*AuthRoleDeleteResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def authRoleDeleteRespOwnC (l : Loc) (c : AuthRoleDeleteRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), authRoleDeleteRespOwnP l c sc ph)

/-- An owned `*AuthRoleDeleteResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def authRoleDeleteRespOwnFresh (l : Loc) (c : AuthRoleDeleteRespC) : IProp GF :=
  iprop(∃ ph : Loc, authRoleDeleteRespOwnP l c (cacheStore (authRoleDeleteRespSize c)) ph ∗ authRoleDeleteRespSubFresh ph c)

/-- Any owned `*AuthRoleDeleteResponse`. -/
def authRoleDeleteRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthRoleDeleteResponse, l ↦ v)

/-- **A `*AuthRoleDeleteResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages too. -/
def authRoleDeleteRespDecSt (l : Loc) (c : AuthRoleDeleteRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleDeleteResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem authRoleDeleteRespDecSt_freeze (l : Loc) (c : AuthRoleDeleteRespC) (hu : authRoleDeleteRespUfValid c) (E : CoPset) :
    authRoleDeleteRespDecSt (GF := GF) l c ⊢ |={E}=> authRoleDeleteRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold authRoleDeleteRespDecSt authRoleDeleteRespOwnC authRoleDeleteRespOwnP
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
theorem authRoleDeleteRespDecSt_any (l : Loc) (c : AuthRoleDeleteRespC) : authRoleDeleteRespDecSt (GF := GF) l c ⊢ authRoleDeleteRespAny l := by
  unfold authRoleDeleteRespDecSt authRoleDeleteRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a present sub-message of `src` merged into `c`'s
(allocated empty if nil), `src`'s unknown fields appended. -/
def authRoleDeleteRespMergeC (c src : AuthRoleDeleteRespC) : AuthRoleDeleteRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.uf ++ src.uf⟩

theorem authRoleDeleteRespMergeC_empty (src : AuthRoleDeleteRespC) : authRoleDeleteRespMergeC authRoleDeleteRespEmpty src = src := by
  rcases src with ⟨_ | h, u⟩ <;>
    simp [authRoleDeleteRespMergeC, authRoleDeleteRespEmpty, hdrMergeC_empty]

/-- **The store of a `AuthRoleDeleteResponse`** (`Store.lean`): each present sub-message a pointer to its own
store (`hdrTree`), an absent one nil. The unknown fields are not stored (a program's literal
cannot set them). -/
def authRoleDeleteRespTree (m : AuthRoleDeleteRespC) : VTree :=
  .strct etcdserverpb.AuthRoleDeleteResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty)]
    [optHdrTree m.header]

/-- The levels of a `AuthRoleDeleteResponse`: its own, and each present sub-message's. -/
def authRoleDeleteRespLevels (c : AuthRoleDeleteRespC) : List (FieldSchema × List w8) :=
  (authRoleDeleteRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem authRoleDeleteRespLevels_valid (c : AuthRoleDeleteRespC) :
    (∀ p ∈ authRoleDeleteRespLevels c, ufWire p.1 p.2) ↔ authRoleDeleteRespUfValid c := by
  rcases c with ⟨_ | h, u⟩ <;> simp [authRoleDeleteRespLevels, authRoleDeleteRespUfValid]

open Iris.ProofMode in
theorem authRoleDeleteRespRoC_valid (l : Loc) (c : AuthRoleDeleteRespC) : authRoleDeleteRespRoC (GF := GF) l c ⊢ ⌜authRoleDeleteRespUfValid c⌝ := by
  unfold authRoleDeleteRespRoC authRoleDeleteRespSubs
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
/-- **`AuthRoleDeleteResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthRoleDeleteRespM : PbModelC GF where
  ty := etcdserverpb.AuthRoleDeleteResponse.ty
  M := AuthRoleDeleteRespC
  ro l m := iprop(∃ c, authRoleDeleteRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := authRoleDeleteRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthRoleDeleteResponse))
  dec l m := iprop(∃ c, authRoleDeleteRespOwnC l c ∗ ⌜id c = m⌝)
  C := AuthRoleDeleteRespC
  roC := authRoleDeleteRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := authRoleDeleteRespLevels
  size := authRoleDeleteRespSize
  tree := authRoleDeleteRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := authRoleDeleteRespRoC_valid l c $$ H
    ipureintro
    exact (authRoleDeleteRespLevels_valid c).2 Hu
  decC := authRoleDeleteRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthRoleDeleteResponse`'s encoder**: `authRoleDeleteRespEnc`, its `enc_ok` the round trip (a theorem: no axiom). -/
def pbAuthRoleDeleteRespC : PbTypeC GF where
  data := pbAuthRoleDeleteRespM
  encd := { enc := authRoleDeleteRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨authRoleDeleteRespDecodeC_enc c ((authRoleDeleteRespLevels_valid c).1 hu) hs, authRoleDeleteRespEnc_length c⟩ }

/-- **`AuthRoleDeleteResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthRoleDeleteRespO : PbOwned (pbAuthRoleDeleteRespC (GF := GF)) where
  ownC := authRoleDeleteRespOwnC
  ownCFresh := authRoleDeleteRespOwnFresh
  anyC := authRoleDeleteRespAny

@[simp] theorem pbEncC_pbAuthRoleDeleteRespC (c : AuthRoleDeleteRespC) : pbEncC (pbAuthRoleDeleteRespC (GF := GF)) c = authRoleDeleteRespEnc c := rfl
@[simp] theorem pbAuthRoleDeleteRespC_ty : (pbAuthRoleDeleteRespC (GF := GF)).data.ty = etcdserverpb.AuthRoleDeleteResponse.ty := rfl
@[simp] theorem pbAuthRoleDeleteRespC_roC : (pbAuthRoleDeleteRespC (GF := GF)).data.roC = authRoleDeleteRespRoC := rfl
@[simp] theorem pbAuthRoleDeleteRespC_size : (pbAuthRoleDeleteRespC (GF := GF)).data.size = authRoleDeleteRespSize := rfl
@[simp] theorem pbAuthRoleDeleteRespC_decC (l : Loc) (c : AuthRoleDeleteRespC) :
    (pbAuthRoleDeleteRespC (GF := GF)).data.decC l c = authRoleDeleteRespOwnC l c := rfl
@[simp] theorem pbAuthRoleDeleteRespC_blank (l : Loc) :
    (pbAuthRoleDeleteRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthRoleDeleteResponse)) := rfl
theorem pbAuthRoleDeleteRespC_ufValid (c : AuthRoleDeleteRespC) :
    (pbAuthRoleDeleteRespC (GF := GF)).data.ufValid c ↔ authRoleDeleteRespUfValid c := authRoleDeleteRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `AuthRoleDeleteResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem authRoleDeleteRespOwnC_intro (l : Loc) (v : etcdserverpb.AuthRoleDeleteResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire authRoleDeleteRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      authRoleDeleteRespOwnC (GF := GF) l ⟨oh, uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold authRoleDeleteRespOwnC authRoleDeleteRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
