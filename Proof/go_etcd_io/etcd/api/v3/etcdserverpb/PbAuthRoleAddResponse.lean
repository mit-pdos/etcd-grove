/-
**`etcdserverpb.AuthRoleAddResponse` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03;
by the S4.1 recipe, from `PbPutResponse.lean` with its `PrevKv` removed): a nested instance with one
sub-message, `Header` (`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), in
the frozen message and in the owned one alike; the decoder and `Clone` freeze it before handing the
message out. The carrier, witness, owned and decoded objects are `PutResponse`'s with one sub-message
(`PbPutResponse.lean`'s header); `optHdr`, `hdrFz`, `optHdrFz`, `optHdrDec` are that file's.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleAddResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthRoleAddResponse :=
  ⟨etcdserverpb.AuthRoleAddResponse.ty⟩

theorem pbSchemaOf_authRoleAddResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.AuthRoleAddResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.AuthRoleAddResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def authRoleAddRespCells (l : Loc) (c : AuthRoleAddRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthRoleAddResponse, go!"Header"] ↦□ ph ∗ optHdrFz ph c.header)

/-- **The level's pointer fields frozen, with its frozen sub-messages.** -/
def authRoleAddRespSubs (l : Loc) (c : AuthRoleAddRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthRoleAddResponse, go!"Header"] ↦□ ph ∗ optHdr ph c.header)

instance authRoleAddRespCells_persistent (l : Loc) (c : AuthRoleAddRespC) : Persistent (authRoleAddRespCells (GF := GF) l c) := by
  unfold authRoleAddRespCells; infer_instance

instance authRoleAddRespSubs_persistent (l : Loc) (c : AuthRoleAddRespC) : Persistent (authRoleAddRespSubs (GF := GF) l c) := by
  unfold authRoleAddRespSubs; infer_instance

instance authRoleAddRespCells_timeless (l : Loc) (c : AuthRoleAddRespC) : Timeless (authRoleAddRespCells (GF := GF) l c) := by
  unfold authRoleAddRespCells; infer_instance

open Iris.ProofMode in
theorem authRoleAddRespCells_agree (l : Loc) (c1 c2 : AuthRoleAddRespC) :
    authRoleAddRespCells (GF := GF) l c1 ⊢ authRoleAddRespCells l c2 -∗
      ⌜c1.header = c2.header⌝ := by
  unfold authRoleAddRespCells
  iintro ⟨%ph, H1, Hh⟩ ⟨%ph', H1', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact a1

end defs

open Iris.ProofMode in
instance pbLevelCells_authRoleAddResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthRoleAddResponse where
  cells l uf n := iprop(∃ c : AuthRoleAddRespC, authRoleAddRespCells l c ∗ ⌜c.uf = uf ∧ authRoleAddRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authRoleAddRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold authRoleAddRespSize
    rw [Ha, h1.1, h2.1]

theorem pbCells_authRoleAddResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthRoleAddResponse l uf n =
      iprop(∃ c : AuthRoleAddRespC, authRoleAddRespCells l c ∗ ⌜c.uf = uf ∧ authRoleAddRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthRoleAddResponse` holding exactly `c`.** -/
def authRoleAddRespRoC (l : Loc) (c : AuthRoleAddRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authRoleAddRespSubs l c ∗ pbMsg etcdserverpb.AuthRoleAddResponse l c.uf ∗
    ⌜ufWire authRoleAddRespSchema c.uf⌝)

instance authRoleAddRespRoC_persistent (l : Loc) (c : AuthRoleAddRespC) : Persistent (authRoleAddRespRoC (GF := GF) l c) := by
  unfold authRoleAddRespRoC; infer_instance

/-- The present sub-messages' size caches fresh, for good. -/
def authRoleAddRespSubFresh (ph : Loc) (c : AuthRoleAddRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance authRoleAddRespSubFresh_persistent (ph : Loc) (c : AuthRoleAddRespC) :
    Persistent (authRoleAddRespSubFresh (GF := GF) ph c) := by
  unfold authRoleAddRespSubFresh
  rcases c with ⟨_ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbAuthRoleAddRespC`'s
`PbCodecOk` witness). -/
def authRoleAddRespFresh (l : Loc) (c : AuthRoleAddRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.AuthRoleAddResponse l c.uf (authRoleAddRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.AuthRoleAddResponse, go!"Header"] ↦□ ph ∗ authRoleAddRespSubFresh ph c)

instance authRoleAddRespFresh_persistent (l : Loc) (c : AuthRoleAddRespC) : Persistent (authRoleAddRespFresh (GF := GF) l c) := by
  unfold authRoleAddRespFresh; infer_instance

open Iris.ProofMode in
theorem authRoleAddRespRoC_cells (l : Loc) (c : AuthRoleAddRespC) :
    authRoleAddRespRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthRoleAddResponse l c.uf (authRoleAddRespSize c) := by
  rw [pbCells_authRoleAddResp]
  unfold authRoleAddRespRoC authRoleAddRespSubs
  iintro ⟨-, ⟨%ph, #H1, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold authRoleAddRespCells
    iexists ph
    iframe H1
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*AuthRoleAddResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def authRoleAddRespOwnP (l : Loc) (c : AuthRoleAddRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleAddResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.sizeCache' = sc ∧ ufWire authRoleAddRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*AuthRoleAddResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def authRoleAddRespOwnC (l : Loc) (c : AuthRoleAddRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), authRoleAddRespOwnP l c sc ph)

/-- An owned `*AuthRoleAddResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def authRoleAddRespOwnFresh (l : Loc) (c : AuthRoleAddRespC) : IProp GF :=
  iprop(∃ ph : Loc, authRoleAddRespOwnP l c (cacheStore (authRoleAddRespSize c)) ph ∗ authRoleAddRespSubFresh ph c)

/-- Any owned `*AuthRoleAddResponse`. -/
def authRoleAddRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthRoleAddResponse, l ↦ v)

/-- **A `*AuthRoleAddResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages too. -/
def authRoleAddRespDecSt (l : Loc) (c : AuthRoleAddRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleAddResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem authRoleAddRespDecSt_freeze (l : Loc) (c : AuthRoleAddRespC) (hu : authRoleAddRespUfValid c) (E : CoPset) :
    authRoleAddRespDecSt (GF := GF) l c ⊢ |={E}=> authRoleAddRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold authRoleAddRespDecSt authRoleAddRespOwnC authRoleAddRespOwnP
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
theorem authRoleAddRespDecSt_any (l : Loc) (c : AuthRoleAddRespC) : authRoleAddRespDecSt (GF := GF) l c ⊢ authRoleAddRespAny l := by
  unfold authRoleAddRespDecSt authRoleAddRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a present sub-message of `src` merged into `c`'s
(allocated empty if nil), `src`'s unknown fields appended. -/
def authRoleAddRespMergeC (c src : AuthRoleAddRespC) : AuthRoleAddRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.uf ++ src.uf⟩

theorem authRoleAddRespMergeC_empty (src : AuthRoleAddRespC) : authRoleAddRespMergeC authRoleAddRespEmpty src = src := by
  rcases src with ⟨_ | h, u⟩ <;>
    simp [authRoleAddRespMergeC, authRoleAddRespEmpty, hdrMergeC_empty]

/-- **The store of a `AuthRoleAddResponse`** (`Store.lean`): each present sub-message a pointer to its own
store (`hdrTree`), an absent one nil. The unknown fields are not stored (a program's literal
cannot set them). -/
def authRoleAddRespTree (m : AuthRoleAddRespC) : VTree :=
  .strct etcdserverpb.AuthRoleAddResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty)]
    [optHdrTree m.header]

/-- The levels of a `AuthRoleAddResponse`: its own, and each present sub-message's. -/
def authRoleAddRespLevels (c : AuthRoleAddRespC) : List (FieldSchema × List w8) :=
  (authRoleAddRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem authRoleAddRespLevels_valid (c : AuthRoleAddRespC) :
    (∀ p ∈ authRoleAddRespLevels c, ufWire p.1 p.2) ↔ authRoleAddRespUfValid c := by
  rcases c with ⟨_ | h, u⟩ <;> simp [authRoleAddRespLevels, authRoleAddRespUfValid]

open Iris.ProofMode in
theorem authRoleAddRespRoC_valid (l : Loc) (c : AuthRoleAddRespC) : authRoleAddRespRoC (GF := GF) l c ⊢ ⌜authRoleAddRespUfValid c⌝ := by
  unfold authRoleAddRespRoC authRoleAddRespSubs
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
/-- **`AuthRoleAddResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthRoleAddRespM : PbModelC GF where
  ty := etcdserverpb.AuthRoleAddResponse.ty
  M := AuthRoleAddRespC
  ro l m := iprop(∃ c, authRoleAddRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := authRoleAddRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthRoleAddResponse))
  dec l m := iprop(∃ c, authRoleAddRespOwnC l c ∗ ⌜id c = m⌝)
  C := AuthRoleAddRespC
  roC := authRoleAddRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := authRoleAddRespLevels
  size := authRoleAddRespSize
  tree := authRoleAddRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := authRoleAddRespRoC_valid l c $$ H
    ipureintro
    exact (authRoleAddRespLevels_valid c).2 Hu
  decC := authRoleAddRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthRoleAddResponse`'s encoder**: `authRoleAddRespEnc`, its `enc_ok` the round trip (a theorem: no axiom). -/
def pbAuthRoleAddRespC : PbTypeC GF where
  data := pbAuthRoleAddRespM
  encd := { enc := authRoleAddRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨authRoleAddRespDecodeC_enc c ((authRoleAddRespLevels_valid c).1 hu) hs, authRoleAddRespEnc_length c⟩ }

/-- **`AuthRoleAddResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthRoleAddRespO : PbOwned (pbAuthRoleAddRespC (GF := GF)) where
  ownC := authRoleAddRespOwnC
  ownCFresh := authRoleAddRespOwnFresh
  anyC := authRoleAddRespAny

@[simp] theorem pbEncC_pbAuthRoleAddRespC (c : AuthRoleAddRespC) : pbEncC (pbAuthRoleAddRespC (GF := GF)) c = authRoleAddRespEnc c := rfl
@[simp] theorem pbAuthRoleAddRespC_ty : (pbAuthRoleAddRespC (GF := GF)).data.ty = etcdserverpb.AuthRoleAddResponse.ty := rfl
@[simp] theorem pbAuthRoleAddRespC_roC : (pbAuthRoleAddRespC (GF := GF)).data.roC = authRoleAddRespRoC := rfl
@[simp] theorem pbAuthRoleAddRespC_size : (pbAuthRoleAddRespC (GF := GF)).data.size = authRoleAddRespSize := rfl
@[simp] theorem pbAuthRoleAddRespC_decC (l : Loc) (c : AuthRoleAddRespC) :
    (pbAuthRoleAddRespC (GF := GF)).data.decC l c = authRoleAddRespOwnC l c := rfl
@[simp] theorem pbAuthRoleAddRespC_blank (l : Loc) :
    (pbAuthRoleAddRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthRoleAddResponse)) := rfl
theorem pbAuthRoleAddRespC_ufValid (c : AuthRoleAddRespC) :
    (pbAuthRoleAddRespC (GF := GF)).data.ufValid c ↔ authRoleAddRespUfValid c := authRoleAddRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `AuthRoleAddResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem authRoleAddRespOwnC_intro (l : Loc) (v : etcdserverpb.AuthRoleAddResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire authRoleAddRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      authRoleAddRespOwnC (GF := GF) l ⟨oh, uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold authRoleAddRespOwnC authRoleAddRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
