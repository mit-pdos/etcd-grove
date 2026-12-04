/-
**`etcdserverpb.AuthRoleRevokePermissionResponse` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03;
by the S4.1 recipe, from `PbPutResponse.lean` with its `PrevKv` removed): a nested instance with one
sub-message, `Header` (`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), in
the frozen message and in the owned one alike; the decoder and `Clone` freeze it before handing the
message out. The carrier, witness, owned and decoded objects are `PutResponse`'s with one sub-message
(`PbPutResponse.lean`'s header); `optHdr`, `hdrFz`, `optHdrFz`, `optHdrDec` are that file's.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleRevokePermissionResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthRoleRevokePermissionResponse :=
  ⟨etcdserverpb.AuthRoleRevokePermissionResponse.ty⟩

theorem pbSchemaOf_authRoleRevokePermissionResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.AuthRoleRevokePermissionResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.AuthRoleRevokePermissionResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def authRoleRevokePermissionRespCells (l : Loc) (c : AuthRoleRevokePermissionRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthRoleRevokePermissionResponse, go!"Header"] ↦□ ph ∗ optHdrFz ph c.header)

/-- **The level's pointer fields frozen, with its frozen sub-messages.** -/
def authRoleRevokePermissionRespSubs (l : Loc) (c : AuthRoleRevokePermissionRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthRoleRevokePermissionResponse, go!"Header"] ↦□ ph ∗ optHdr ph c.header)

instance authRoleRevokePermissionRespCells_persistent (l : Loc) (c : AuthRoleRevokePermissionRespC) : Persistent (authRoleRevokePermissionRespCells (GF := GF) l c) := by
  unfold authRoleRevokePermissionRespCells; infer_instance

instance authRoleRevokePermissionRespSubs_persistent (l : Loc) (c : AuthRoleRevokePermissionRespC) : Persistent (authRoleRevokePermissionRespSubs (GF := GF) l c) := by
  unfold authRoleRevokePermissionRespSubs; infer_instance

instance authRoleRevokePermissionRespCells_timeless (l : Loc) (c : AuthRoleRevokePermissionRespC) : Timeless (authRoleRevokePermissionRespCells (GF := GF) l c) := by
  unfold authRoleRevokePermissionRespCells; infer_instance

open Iris.ProofMode in
theorem authRoleRevokePermissionRespCells_agree (l : Loc) (c1 c2 : AuthRoleRevokePermissionRespC) :
    authRoleRevokePermissionRespCells (GF := GF) l c1 ⊢ authRoleRevokePermissionRespCells l c2 -∗
      ⌜c1.header = c2.header⌝ := by
  unfold authRoleRevokePermissionRespCells
  iintro ⟨%ph, H1, Hh⟩ ⟨%ph', H1', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact a1

end defs

open Iris.ProofMode in
instance pbLevelCells_authRoleRevokePermissionResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthRoleRevokePermissionResponse where
  cells l uf n := iprop(∃ c : AuthRoleRevokePermissionRespC, authRoleRevokePermissionRespCells l c ∗ ⌜c.uf = uf ∧ authRoleRevokePermissionRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authRoleRevokePermissionRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold authRoleRevokePermissionRespSize
    rw [Ha, h1.1, h2.1]

theorem pbCells_authRoleRevokePermissionResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthRoleRevokePermissionResponse l uf n =
      iprop(∃ c : AuthRoleRevokePermissionRespC, authRoleRevokePermissionRespCells l c ∗ ⌜c.uf = uf ∧ authRoleRevokePermissionRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthRoleRevokePermissionResponse` holding exactly `c`.** -/
def authRoleRevokePermissionRespRoC (l : Loc) (c : AuthRoleRevokePermissionRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authRoleRevokePermissionRespSubs l c ∗ pbMsg etcdserverpb.AuthRoleRevokePermissionResponse l c.uf ∗
    ⌜ufWire authRoleRevokePermissionRespSchema c.uf⌝)

instance authRoleRevokePermissionRespRoC_persistent (l : Loc) (c : AuthRoleRevokePermissionRespC) : Persistent (authRoleRevokePermissionRespRoC (GF := GF) l c) := by
  unfold authRoleRevokePermissionRespRoC; infer_instance

/-- The present sub-messages' size caches fresh, for good. -/
def authRoleRevokePermissionRespSubFresh (ph : Loc) (c : AuthRoleRevokePermissionRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance authRoleRevokePermissionRespSubFresh_persistent (ph : Loc) (c : AuthRoleRevokePermissionRespC) :
    Persistent (authRoleRevokePermissionRespSubFresh (GF := GF) ph c) := by
  unfold authRoleRevokePermissionRespSubFresh
  rcases c with ⟨_ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbAuthRoleRevokePermissionRespC`'s
`PbCodecOk` witness). -/
def authRoleRevokePermissionRespFresh (l : Loc) (c : AuthRoleRevokePermissionRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.AuthRoleRevokePermissionResponse l c.uf (authRoleRevokePermissionRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.AuthRoleRevokePermissionResponse, go!"Header"] ↦□ ph ∗ authRoleRevokePermissionRespSubFresh ph c)

instance authRoleRevokePermissionRespFresh_persistent (l : Loc) (c : AuthRoleRevokePermissionRespC) : Persistent (authRoleRevokePermissionRespFresh (GF := GF) l c) := by
  unfold authRoleRevokePermissionRespFresh; infer_instance

open Iris.ProofMode in
theorem authRoleRevokePermissionRespRoC_cells (l : Loc) (c : AuthRoleRevokePermissionRespC) :
    authRoleRevokePermissionRespRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthRoleRevokePermissionResponse l c.uf (authRoleRevokePermissionRespSize c) := by
  rw [pbCells_authRoleRevokePermissionResp]
  unfold authRoleRevokePermissionRespRoC authRoleRevokePermissionRespSubs
  iintro ⟨-, ⟨%ph, #H1, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold authRoleRevokePermissionRespCells
    iexists ph
    iframe H1
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*AuthRoleRevokePermissionResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def authRoleRevokePermissionRespOwnP (l : Loc) (c : AuthRoleRevokePermissionRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleRevokePermissionResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.sizeCache' = sc ∧ ufWire authRoleRevokePermissionRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*AuthRoleRevokePermissionResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def authRoleRevokePermissionRespOwnC (l : Loc) (c : AuthRoleRevokePermissionRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), authRoleRevokePermissionRespOwnP l c sc ph)

/-- An owned `*AuthRoleRevokePermissionResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def authRoleRevokePermissionRespOwnFresh (l : Loc) (c : AuthRoleRevokePermissionRespC) : IProp GF :=
  iprop(∃ ph : Loc, authRoleRevokePermissionRespOwnP l c (cacheStore (authRoleRevokePermissionRespSize c)) ph ∗ authRoleRevokePermissionRespSubFresh ph c)

/-- Any owned `*AuthRoleRevokePermissionResponse`. -/
def authRoleRevokePermissionRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthRoleRevokePermissionResponse, l ↦ v)

/-- **A `*AuthRoleRevokePermissionResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages too. -/
def authRoleRevokePermissionRespDecSt (l : Loc) (c : AuthRoleRevokePermissionRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleRevokePermissionResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem authRoleRevokePermissionRespDecSt_freeze (l : Loc) (c : AuthRoleRevokePermissionRespC) (hu : authRoleRevokePermissionRespUfValid c) (E : CoPset) :
    authRoleRevokePermissionRespDecSt (GF := GF) l c ⊢ |={E}=> authRoleRevokePermissionRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold authRoleRevokePermissionRespDecSt authRoleRevokePermissionRespOwnC authRoleRevokePermissionRespOwnP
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
theorem authRoleRevokePermissionRespDecSt_any (l : Loc) (c : AuthRoleRevokePermissionRespC) : authRoleRevokePermissionRespDecSt (GF := GF) l c ⊢ authRoleRevokePermissionRespAny l := by
  unfold authRoleRevokePermissionRespDecSt authRoleRevokePermissionRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a present sub-message of `src` merged into `c`'s
(allocated empty if nil), `src`'s unknown fields appended. -/
def authRoleRevokePermissionRespMergeC (c src : AuthRoleRevokePermissionRespC) : AuthRoleRevokePermissionRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.uf ++ src.uf⟩

theorem authRoleRevokePermissionRespMergeC_empty (src : AuthRoleRevokePermissionRespC) : authRoleRevokePermissionRespMergeC authRoleRevokePermissionRespEmpty src = src := by
  rcases src with ⟨_ | h, u⟩ <;>
    simp [authRoleRevokePermissionRespMergeC, authRoleRevokePermissionRespEmpty, hdrMergeC_empty]

/-- **The store of a `AuthRoleRevokePermissionResponse`** (`Store.lean`): each present sub-message a pointer to its own
store (`hdrTree`), an absent one nil. The unknown fields are not stored (a program's literal
cannot set them). -/
def authRoleRevokePermissionRespTree (m : AuthRoleRevokePermissionRespC) : VTree :=
  .strct etcdserverpb.AuthRoleRevokePermissionResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty)]
    [optHdrTree m.header]

/-- The levels of a `AuthRoleRevokePermissionResponse`: its own, and each present sub-message's. -/
def authRoleRevokePermissionRespLevels (c : AuthRoleRevokePermissionRespC) : List (FieldSchema × List w8) :=
  (authRoleRevokePermissionRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem authRoleRevokePermissionRespLevels_valid (c : AuthRoleRevokePermissionRespC) :
    (∀ p ∈ authRoleRevokePermissionRespLevels c, ufWire p.1 p.2) ↔ authRoleRevokePermissionRespUfValid c := by
  rcases c with ⟨_ | h, u⟩ <;> simp [authRoleRevokePermissionRespLevels, authRoleRevokePermissionRespUfValid]

open Iris.ProofMode in
theorem authRoleRevokePermissionRespRoC_valid (l : Loc) (c : AuthRoleRevokePermissionRespC) : authRoleRevokePermissionRespRoC (GF := GF) l c ⊢ ⌜authRoleRevokePermissionRespUfValid c⌝ := by
  unfold authRoleRevokePermissionRespRoC authRoleRevokePermissionRespSubs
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
/-- **`AuthRoleRevokePermissionResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthRoleRevokePermissionRespM : PbModelC GF where
  ty := etcdserverpb.AuthRoleRevokePermissionResponse.ty
  M := AuthRoleRevokePermissionRespC
  ro l m := iprop(∃ c, authRoleRevokePermissionRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := authRoleRevokePermissionRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthRoleRevokePermissionResponse))
  dec l m := iprop(∃ c, authRoleRevokePermissionRespOwnC l c ∗ ⌜id c = m⌝)
  C := AuthRoleRevokePermissionRespC
  roC := authRoleRevokePermissionRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := authRoleRevokePermissionRespLevels
  size := authRoleRevokePermissionRespSize
  tree := authRoleRevokePermissionRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := authRoleRevokePermissionRespRoC_valid l c $$ H
    ipureintro
    exact (authRoleRevokePermissionRespLevels_valid c).2 Hu
  decC := authRoleRevokePermissionRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthRoleRevokePermissionResponse`'s encoder**: `authRoleRevokePermissionRespEnc`, its `enc_ok` the round trip (a theorem: no axiom). -/
def pbAuthRoleRevokePermissionRespC : PbTypeC GF where
  data := pbAuthRoleRevokePermissionRespM
  encd := { enc := authRoleRevokePermissionRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨authRoleRevokePermissionRespDecodeC_enc c ((authRoleRevokePermissionRespLevels_valid c).1 hu) hs, authRoleRevokePermissionRespEnc_length c⟩ }

/-- **`AuthRoleRevokePermissionResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthRoleRevokePermissionRespO : PbOwned (pbAuthRoleRevokePermissionRespC (GF := GF)) where
  ownC := authRoleRevokePermissionRespOwnC
  ownCFresh := authRoleRevokePermissionRespOwnFresh
  anyC := authRoleRevokePermissionRespAny

@[simp] theorem pbEncC_pbAuthRoleRevokePermissionRespC (c : AuthRoleRevokePermissionRespC) : pbEncC (pbAuthRoleRevokePermissionRespC (GF := GF)) c = authRoleRevokePermissionRespEnc c := rfl
@[simp] theorem pbAuthRoleRevokePermissionRespC_ty : (pbAuthRoleRevokePermissionRespC (GF := GF)).data.ty = etcdserverpb.AuthRoleRevokePermissionResponse.ty := rfl
@[simp] theorem pbAuthRoleRevokePermissionRespC_roC : (pbAuthRoleRevokePermissionRespC (GF := GF)).data.roC = authRoleRevokePermissionRespRoC := rfl
@[simp] theorem pbAuthRoleRevokePermissionRespC_size : (pbAuthRoleRevokePermissionRespC (GF := GF)).data.size = authRoleRevokePermissionRespSize := rfl
@[simp] theorem pbAuthRoleRevokePermissionRespC_decC (l : Loc) (c : AuthRoleRevokePermissionRespC) :
    (pbAuthRoleRevokePermissionRespC (GF := GF)).data.decC l c = authRoleRevokePermissionRespOwnC l c := rfl
@[simp] theorem pbAuthRoleRevokePermissionRespC_blank (l : Loc) :
    (pbAuthRoleRevokePermissionRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthRoleRevokePermissionResponse)) := rfl
theorem pbAuthRoleRevokePermissionRespC_ufValid (c : AuthRoleRevokePermissionRespC) :
    (pbAuthRoleRevokePermissionRespC (GF := GF)).data.ufValid c ↔ authRoleRevokePermissionRespUfValid c := authRoleRevokePermissionRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `AuthRoleRevokePermissionResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem authRoleRevokePermissionRespOwnC_intro (l : Loc) (v : etcdserverpb.AuthRoleRevokePermissionResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire authRoleRevokePermissionRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      authRoleRevokePermissionRespOwnC (GF := GF) l ⟨oh, uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold authRoleRevokePermissionRespOwnC authRoleRevokePermissionRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
