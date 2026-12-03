/-
**`etcdserverpb.AuthUserAddResponse` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03;
by the S4.1 recipe, from `PbPutResponse.lean` with its `PrevKv` removed): a nested instance with one
sub-message, `Header` (`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), in
the frozen message and in the owned one alike; the decoder and `Clone` freeze it before handing the
message out. The carrier, witness, owned and decoded objects are `PutResponse`'s with one sub-message
(`PbPutResponse.lean`'s header); `optHdr`, `hdrFz`, `optHdrFz`, `optHdrDec` are that file's.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserAddResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthUserAddResponse :=
  ⟨etcdserverpb.AuthUserAddResponse.ty⟩

theorem pbSchemaOf_authUserAddResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.AuthUserAddResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.AuthUserAddResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def authUserAddRespCells (l : Loc) (c : AuthUserAddRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthUserAddResponse, go!"Header"] ↦□ ph ∗ optHdrFz ph c.header)

/-- **The level's pointer fields frozen, with its frozen sub-messages.** -/
def authUserAddRespSubs (l : Loc) (c : AuthUserAddRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthUserAddResponse, go!"Header"] ↦□ ph ∗ optHdr ph c.header)

instance authUserAddRespCells_persistent (l : Loc) (c : AuthUserAddRespC) : Persistent (authUserAddRespCells (GF := GF) l c) := by
  unfold authUserAddRespCells; infer_instance

instance authUserAddRespSubs_persistent (l : Loc) (c : AuthUserAddRespC) : Persistent (authUserAddRespSubs (GF := GF) l c) := by
  unfold authUserAddRespSubs; infer_instance

instance authUserAddRespCells_timeless (l : Loc) (c : AuthUserAddRespC) : Timeless (authUserAddRespCells (GF := GF) l c) := by
  unfold authUserAddRespCells; infer_instance

open Iris.ProofMode in
theorem authUserAddRespCells_agree (l : Loc) (c1 c2 : AuthUserAddRespC) :
    authUserAddRespCells (GF := GF) l c1 ⊢ authUserAddRespCells l c2 -∗
      ⌜c1.header = c2.header⌝ := by
  unfold authUserAddRespCells
  iintro ⟨%ph, H1, Hh⟩ ⟨%ph', H1', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact a1

end defs

open Iris.ProofMode in
instance pbLevelCells_authUserAddResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthUserAddResponse where
  cells l uf n := iprop(∃ c : AuthUserAddRespC, authUserAddRespCells l c ∗ ⌜c.uf = uf ∧ authUserAddRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authUserAddRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold authUserAddRespSize
    rw [Ha, h1.1, h2.1]

theorem pbCells_authUserAddResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthUserAddResponse l uf n =
      iprop(∃ c : AuthUserAddRespC, authUserAddRespCells l c ∗ ⌜c.uf = uf ∧ authUserAddRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthUserAddResponse` holding exactly `c`.** -/
def authUserAddRespRoC (l : Loc) (c : AuthUserAddRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authUserAddRespSubs l c ∗ pbMsg etcdserverpb.AuthUserAddResponse l c.uf ∗
    ⌜ufWire authUserAddRespSchema c.uf⌝)

instance authUserAddRespRoC_persistent (l : Loc) (c : AuthUserAddRespC) : Persistent (authUserAddRespRoC (GF := GF) l c) := by
  unfold authUserAddRespRoC; infer_instance

/-- The present sub-messages' size caches fresh, for good. -/
def authUserAddRespSubFresh (ph : Loc) (c : AuthUserAddRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance authUserAddRespSubFresh_persistent (ph : Loc) (c : AuthUserAddRespC) :
    Persistent (authUserAddRespSubFresh (GF := GF) ph c) := by
  unfold authUserAddRespSubFresh
  rcases c with ⟨_ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbAuthUserAddRespC`'s
`PbCodecOk` witness). -/
def authUserAddRespFresh (l : Loc) (c : AuthUserAddRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.AuthUserAddResponse l c.uf (authUserAddRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.AuthUserAddResponse, go!"Header"] ↦□ ph ∗ authUserAddRespSubFresh ph c)

instance authUserAddRespFresh_persistent (l : Loc) (c : AuthUserAddRespC) : Persistent (authUserAddRespFresh (GF := GF) l c) := by
  unfold authUserAddRespFresh; infer_instance

open Iris.ProofMode in
theorem authUserAddRespRoC_cells (l : Loc) (c : AuthUserAddRespC) :
    authUserAddRespRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthUserAddResponse l c.uf (authUserAddRespSize c) := by
  rw [pbCells_authUserAddResp]
  unfold authUserAddRespRoC authUserAddRespSubs
  iintro ⟨-, ⟨%ph, #H1, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold authUserAddRespCells
    iexists ph
    iframe H1
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*AuthUserAddResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def authUserAddRespOwnP (l : Loc) (c : AuthUserAddRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserAddResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.sizeCache' = sc ∧ ufWire authUserAddRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*AuthUserAddResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def authUserAddRespOwnC (l : Loc) (c : AuthUserAddRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), authUserAddRespOwnP l c sc ph)

/-- An owned `*AuthUserAddResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def authUserAddRespOwnFresh (l : Loc) (c : AuthUserAddRespC) : IProp GF :=
  iprop(∃ ph : Loc, authUserAddRespOwnP l c (cacheStore (authUserAddRespSize c)) ph ∗ authUserAddRespSubFresh ph c)

/-- Any owned `*AuthUserAddResponse`. -/
def authUserAddRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthUserAddResponse, l ↦ v)

/-- **A `*AuthUserAddResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages too. -/
def authUserAddRespDecSt (l : Loc) (c : AuthUserAddRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserAddResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem authUserAddRespDecSt_freeze (l : Loc) (c : AuthUserAddRespC) (hu : authUserAddRespUfValid c) (E : CoPset) :
    authUserAddRespDecSt (GF := GF) l c ⊢ |={E}=> authUserAddRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold authUserAddRespDecSt authUserAddRespOwnC authUserAddRespOwnP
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
theorem authUserAddRespDecSt_any (l : Loc) (c : AuthUserAddRespC) : authUserAddRespDecSt (GF := GF) l c ⊢ authUserAddRespAny l := by
  unfold authUserAddRespDecSt authUserAddRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a present sub-message of `src` merged into `c`'s
(allocated empty if nil), `src`'s unknown fields appended. -/
def authUserAddRespMergeC (c src : AuthUserAddRespC) : AuthUserAddRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.uf ++ src.uf⟩

theorem authUserAddRespMergeC_empty (src : AuthUserAddRespC) : authUserAddRespMergeC authUserAddRespEmpty src = src := by
  rcases src with ⟨_ | h, u⟩ <;>
    simp [authUserAddRespMergeC, authUserAddRespEmpty, hdrMergeC_empty]

/-- **The store of a `AuthUserAddResponse`** (`Store.lean`): each present sub-message a pointer to its own
store (`hdrTree`), an absent one nil. The unknown fields are not stored (a program's literal
cannot set them). -/
def authUserAddRespTree (m : AuthUserAddRespC) : VTree :=
  .strct etcdserverpb.AuthUserAddResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty)]
    [optHdrTree m.header]

/-- The levels of a `AuthUserAddResponse`: its own, and each present sub-message's. -/
def authUserAddRespLevels (c : AuthUserAddRespC) : List (FieldSchema × List w8) :=
  (authUserAddRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem authUserAddRespLevels_valid (c : AuthUserAddRespC) :
    (∀ p ∈ authUserAddRespLevels c, ufWire p.1 p.2) ↔ authUserAddRespUfValid c := by
  rcases c with ⟨_ | h, u⟩ <;> simp [authUserAddRespLevels, authUserAddRespUfValid]

open Iris.ProofMode in
theorem authUserAddRespRoC_valid (l : Loc) (c : AuthUserAddRespC) : authUserAddRespRoC (GF := GF) l c ⊢ ⌜authUserAddRespUfValid c⌝ := by
  unfold authUserAddRespRoC authUserAddRespSubs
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
/-- **`AuthUserAddResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthUserAddRespM : PbModelC GF where
  ty := etcdserverpb.AuthUserAddResponse.ty
  M := AuthUserAddRespC
  ro l m := iprop(∃ c, authUserAddRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := authUserAddRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserAddResponse))
  dec l m := iprop(∃ c, authUserAddRespOwnC l c ∗ ⌜id c = m⌝)
  C := AuthUserAddRespC
  roC := authUserAddRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := authUserAddRespLevels
  size := authUserAddRespSize
  tree := authUserAddRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := authUserAddRespRoC_valid l c $$ H
    ipureintro
    exact (authUserAddRespLevels_valid c).2 Hu
  decC := authUserAddRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthUserAddResponse`'s encoder**: `authUserAddRespEnc`, its `enc_ok` the round trip (a theorem: no axiom). -/
def pbAuthUserAddRespC : PbTypeC GF where
  data := pbAuthUserAddRespM
  encd := { enc := authUserAddRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨authUserAddRespDecodeC_enc c ((authUserAddRespLevels_valid c).1 hu) hs, authUserAddRespEnc_length c⟩ }

/-- **`AuthUserAddResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthUserAddRespO : PbOwned (pbAuthUserAddRespC (GF := GF)) where
  ownC := authUserAddRespOwnC
  ownCFresh := authUserAddRespOwnFresh
  anyC := authUserAddRespAny

@[simp] theorem pbEncC_pbAuthUserAddRespC (c : AuthUserAddRespC) : pbEncC (pbAuthUserAddRespC (GF := GF)) c = authUserAddRespEnc c := rfl
@[simp] theorem pbAuthUserAddRespC_ty : (pbAuthUserAddRespC (GF := GF)).data.ty = etcdserverpb.AuthUserAddResponse.ty := rfl
@[simp] theorem pbAuthUserAddRespC_roC : (pbAuthUserAddRespC (GF := GF)).data.roC = authUserAddRespRoC := rfl
@[simp] theorem pbAuthUserAddRespC_size : (pbAuthUserAddRespC (GF := GF)).data.size = authUserAddRespSize := rfl
@[simp] theorem pbAuthUserAddRespC_decC (l : Loc) (c : AuthUserAddRespC) :
    (pbAuthUserAddRespC (GF := GF)).data.decC l c = authUserAddRespOwnC l c := rfl
@[simp] theorem pbAuthUserAddRespC_blank (l : Loc) :
    (pbAuthUserAddRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthUserAddResponse)) := rfl
theorem pbAuthUserAddRespC_ufValid (c : AuthUserAddRespC) :
    (pbAuthUserAddRespC (GF := GF)).data.ufValid c ↔ authUserAddRespUfValid c := authUserAddRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `AuthUserAddResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem authUserAddRespOwnC_intro (l : Loc) (v : etcdserverpb.AuthUserAddResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire authUserAddRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      authUserAddRespOwnC (GF := GF) l ⟨oh, uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold authUserAddRespOwnC authUserAddRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
