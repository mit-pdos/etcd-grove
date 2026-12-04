/-
**`etcdserverpb.AuthRoleGrantPermissionResponse` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03;
by the S4.1 recipe, from `PbPutResponse.lean` with its `PrevKv` removed): a nested instance with one
sub-message, `Header` (`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), in
the frozen message and in the owned one alike; the decoder and `Clone` freeze it before handing the
message out. The carrier, witness, owned and decoded objects are `PutResponse`'s with one sub-message
(`PbPutResponse.lean`'s header); `optHdr`, `hdrFz`, `optHdrFz`, `optHdrDec` are that file's.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGrantPermissionResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthRoleGrantPermissionResponse :=
  ⟨etcdserverpb.AuthRoleGrantPermissionResponse.ty⟩

theorem pbSchemaOf_authRoleGrantPermissionResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.AuthRoleGrantPermissionResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.AuthRoleGrantPermissionResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def authRoleGrantPermissionRespCells (l : Loc) (c : AuthRoleGrantPermissionRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthRoleGrantPermissionResponse, go!"Header"] ↦□ ph ∗ optHdrFz ph c.header)

/-- **The level's pointer fields frozen, with its frozen sub-messages.** -/
def authRoleGrantPermissionRespSubs (l : Loc) (c : AuthRoleGrantPermissionRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthRoleGrantPermissionResponse, go!"Header"] ↦□ ph ∗ optHdr ph c.header)

instance authRoleGrantPermissionRespCells_persistent (l : Loc) (c : AuthRoleGrantPermissionRespC) : Persistent (authRoleGrantPermissionRespCells (GF := GF) l c) := by
  unfold authRoleGrantPermissionRespCells; infer_instance

instance authRoleGrantPermissionRespSubs_persistent (l : Loc) (c : AuthRoleGrantPermissionRespC) : Persistent (authRoleGrantPermissionRespSubs (GF := GF) l c) := by
  unfold authRoleGrantPermissionRespSubs; infer_instance

instance authRoleGrantPermissionRespCells_timeless (l : Loc) (c : AuthRoleGrantPermissionRespC) : Timeless (authRoleGrantPermissionRespCells (GF := GF) l c) := by
  unfold authRoleGrantPermissionRespCells; infer_instance

open Iris.ProofMode in
theorem authRoleGrantPermissionRespCells_agree (l : Loc) (c1 c2 : AuthRoleGrantPermissionRespC) :
    authRoleGrantPermissionRespCells (GF := GF) l c1 ⊢ authRoleGrantPermissionRespCells l c2 -∗
      ⌜c1.header = c2.header⌝ := by
  unfold authRoleGrantPermissionRespCells
  iintro ⟨%ph, H1, Hh⟩ ⟨%ph', H1', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact a1

end defs

open Iris.ProofMode in
instance pbLevelCells_authRoleGrantPermissionResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthRoleGrantPermissionResponse where
  cells l uf n := iprop(∃ c : AuthRoleGrantPermissionRespC, authRoleGrantPermissionRespCells l c ∗ ⌜c.uf = uf ∧ authRoleGrantPermissionRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authRoleGrantPermissionRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold authRoleGrantPermissionRespSize
    rw [Ha, h1.1, h2.1]

theorem pbCells_authRoleGrantPermissionResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthRoleGrantPermissionResponse l uf n =
      iprop(∃ c : AuthRoleGrantPermissionRespC, authRoleGrantPermissionRespCells l c ∗ ⌜c.uf = uf ∧ authRoleGrantPermissionRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthRoleGrantPermissionResponse` holding exactly `c`.** -/
def authRoleGrantPermissionRespRoC (l : Loc) (c : AuthRoleGrantPermissionRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authRoleGrantPermissionRespSubs l c ∗ pbMsg etcdserverpb.AuthRoleGrantPermissionResponse l c.uf ∗
    ⌜ufWire authRoleGrantPermissionRespSchema c.uf⌝)

instance authRoleGrantPermissionRespRoC_persistent (l : Loc) (c : AuthRoleGrantPermissionRespC) : Persistent (authRoleGrantPermissionRespRoC (GF := GF) l c) := by
  unfold authRoleGrantPermissionRespRoC; infer_instance

/-- The present sub-messages' size caches fresh, for good. -/
def authRoleGrantPermissionRespSubFresh (ph : Loc) (c : AuthRoleGrantPermissionRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance authRoleGrantPermissionRespSubFresh_persistent (ph : Loc) (c : AuthRoleGrantPermissionRespC) :
    Persistent (authRoleGrantPermissionRespSubFresh (GF := GF) ph c) := by
  unfold authRoleGrantPermissionRespSubFresh
  rcases c with ⟨_ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbAuthRoleGrantPermissionRespC`'s
`PbCodecOk` witness). -/
def authRoleGrantPermissionRespFresh (l : Loc) (c : AuthRoleGrantPermissionRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.AuthRoleGrantPermissionResponse l c.uf (authRoleGrantPermissionRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.AuthRoleGrantPermissionResponse, go!"Header"] ↦□ ph ∗ authRoleGrantPermissionRespSubFresh ph c)

instance authRoleGrantPermissionRespFresh_persistent (l : Loc) (c : AuthRoleGrantPermissionRespC) : Persistent (authRoleGrantPermissionRespFresh (GF := GF) l c) := by
  unfold authRoleGrantPermissionRespFresh; infer_instance

open Iris.ProofMode in
theorem authRoleGrantPermissionRespRoC_cells (l : Loc) (c : AuthRoleGrantPermissionRespC) :
    authRoleGrantPermissionRespRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthRoleGrantPermissionResponse l c.uf (authRoleGrantPermissionRespSize c) := by
  rw [pbCells_authRoleGrantPermissionResp]
  unfold authRoleGrantPermissionRespRoC authRoleGrantPermissionRespSubs
  iintro ⟨-, ⟨%ph, #H1, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold authRoleGrantPermissionRespCells
    iexists ph
    iframe H1
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*AuthRoleGrantPermissionResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def authRoleGrantPermissionRespOwnP (l : Loc) (c : AuthRoleGrantPermissionRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleGrantPermissionResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.sizeCache' = sc ∧ ufWire authRoleGrantPermissionRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*AuthRoleGrantPermissionResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def authRoleGrantPermissionRespOwnC (l : Loc) (c : AuthRoleGrantPermissionRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), authRoleGrantPermissionRespOwnP l c sc ph)

/-- An owned `*AuthRoleGrantPermissionResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def authRoleGrantPermissionRespOwnFresh (l : Loc) (c : AuthRoleGrantPermissionRespC) : IProp GF :=
  iprop(∃ ph : Loc, authRoleGrantPermissionRespOwnP l c (cacheStore (authRoleGrantPermissionRespSize c)) ph ∗ authRoleGrantPermissionRespSubFresh ph c)

/-- Any owned `*AuthRoleGrantPermissionResponse`. -/
def authRoleGrantPermissionRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthRoleGrantPermissionResponse, l ↦ v)

/-- **A `*AuthRoleGrantPermissionResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages too. -/
def authRoleGrantPermissionRespDecSt (l : Loc) (c : AuthRoleGrantPermissionRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleGrantPermissionResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem authRoleGrantPermissionRespDecSt_freeze (l : Loc) (c : AuthRoleGrantPermissionRespC) (hu : authRoleGrantPermissionRespUfValid c) (E : CoPset) :
    authRoleGrantPermissionRespDecSt (GF := GF) l c ⊢ |={E}=> authRoleGrantPermissionRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold authRoleGrantPermissionRespDecSt authRoleGrantPermissionRespOwnC authRoleGrantPermissionRespOwnP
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
theorem authRoleGrantPermissionRespDecSt_any (l : Loc) (c : AuthRoleGrantPermissionRespC) : authRoleGrantPermissionRespDecSt (GF := GF) l c ⊢ authRoleGrantPermissionRespAny l := by
  unfold authRoleGrantPermissionRespDecSt authRoleGrantPermissionRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a present sub-message of `src` merged into `c`'s
(allocated empty if nil), `src`'s unknown fields appended. -/
def authRoleGrantPermissionRespMergeC (c src : AuthRoleGrantPermissionRespC) : AuthRoleGrantPermissionRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.uf ++ src.uf⟩

theorem authRoleGrantPermissionRespMergeC_empty (src : AuthRoleGrantPermissionRespC) : authRoleGrantPermissionRespMergeC authRoleGrantPermissionRespEmpty src = src := by
  rcases src with ⟨_ | h, u⟩ <;>
    simp [authRoleGrantPermissionRespMergeC, authRoleGrantPermissionRespEmpty, hdrMergeC_empty]

/-- **The store of a `AuthRoleGrantPermissionResponse`** (`Store.lean`): each present sub-message a pointer to its own
store (`hdrTree`), an absent one nil. The unknown fields are not stored (a program's literal
cannot set them). -/
def authRoleGrantPermissionRespTree (m : AuthRoleGrantPermissionRespC) : VTree :=
  .strct etcdserverpb.AuthRoleGrantPermissionResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty)]
    [optHdrTree m.header]

/-- The levels of a `AuthRoleGrantPermissionResponse`: its own, and each present sub-message's. -/
def authRoleGrantPermissionRespLevels (c : AuthRoleGrantPermissionRespC) : List (FieldSchema × List w8) :=
  (authRoleGrantPermissionRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem authRoleGrantPermissionRespLevels_valid (c : AuthRoleGrantPermissionRespC) :
    (∀ p ∈ authRoleGrantPermissionRespLevels c, ufWire p.1 p.2) ↔ authRoleGrantPermissionRespUfValid c := by
  rcases c with ⟨_ | h, u⟩ <;> simp [authRoleGrantPermissionRespLevels, authRoleGrantPermissionRespUfValid]

open Iris.ProofMode in
theorem authRoleGrantPermissionRespRoC_valid (l : Loc) (c : AuthRoleGrantPermissionRespC) : authRoleGrantPermissionRespRoC (GF := GF) l c ⊢ ⌜authRoleGrantPermissionRespUfValid c⌝ := by
  unfold authRoleGrantPermissionRespRoC authRoleGrantPermissionRespSubs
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
/-- **`AuthRoleGrantPermissionResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthRoleGrantPermissionRespM : PbModelC GF where
  ty := etcdserverpb.AuthRoleGrantPermissionResponse.ty
  M := AuthRoleGrantPermissionRespC
  ro l m := iprop(∃ c, authRoleGrantPermissionRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := authRoleGrantPermissionRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthRoleGrantPermissionResponse))
  dec l m := iprop(∃ c, authRoleGrantPermissionRespOwnC l c ∗ ⌜id c = m⌝)
  C := AuthRoleGrantPermissionRespC
  roC := authRoleGrantPermissionRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := authRoleGrantPermissionRespLevels
  size := authRoleGrantPermissionRespSize
  tree := authRoleGrantPermissionRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := authRoleGrantPermissionRespRoC_valid l c $$ H
    ipureintro
    exact (authRoleGrantPermissionRespLevels_valid c).2 Hu
  decC := authRoleGrantPermissionRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthRoleGrantPermissionResponse`'s encoder**: `authRoleGrantPermissionRespEnc`, its `enc_ok` the round trip (a theorem: no axiom). -/
def pbAuthRoleGrantPermissionRespC : PbTypeC GF where
  data := pbAuthRoleGrantPermissionRespM
  encd := { enc := authRoleGrantPermissionRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨authRoleGrantPermissionRespDecodeC_enc c ((authRoleGrantPermissionRespLevels_valid c).1 hu) hs, authRoleGrantPermissionRespEnc_length c⟩ }

/-- **`AuthRoleGrantPermissionResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthRoleGrantPermissionRespO : PbOwned (pbAuthRoleGrantPermissionRespC (GF := GF)) where
  ownC := authRoleGrantPermissionRespOwnC
  ownCFresh := authRoleGrantPermissionRespOwnFresh
  anyC := authRoleGrantPermissionRespAny

@[simp] theorem pbEncC_pbAuthRoleGrantPermissionRespC (c : AuthRoleGrantPermissionRespC) : pbEncC (pbAuthRoleGrantPermissionRespC (GF := GF)) c = authRoleGrantPermissionRespEnc c := rfl
@[simp] theorem pbAuthRoleGrantPermissionRespC_ty : (pbAuthRoleGrantPermissionRespC (GF := GF)).data.ty = etcdserverpb.AuthRoleGrantPermissionResponse.ty := rfl
@[simp] theorem pbAuthRoleGrantPermissionRespC_roC : (pbAuthRoleGrantPermissionRespC (GF := GF)).data.roC = authRoleGrantPermissionRespRoC := rfl
@[simp] theorem pbAuthRoleGrantPermissionRespC_size : (pbAuthRoleGrantPermissionRespC (GF := GF)).data.size = authRoleGrantPermissionRespSize := rfl
@[simp] theorem pbAuthRoleGrantPermissionRespC_decC (l : Loc) (c : AuthRoleGrantPermissionRespC) :
    (pbAuthRoleGrantPermissionRespC (GF := GF)).data.decC l c = authRoleGrantPermissionRespOwnC l c := rfl
@[simp] theorem pbAuthRoleGrantPermissionRespC_blank (l : Loc) :
    (pbAuthRoleGrantPermissionRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthRoleGrantPermissionResponse)) := rfl
theorem pbAuthRoleGrantPermissionRespC_ufValid (c : AuthRoleGrantPermissionRespC) :
    (pbAuthRoleGrantPermissionRespC (GF := GF)).data.ufValid c ↔ authRoleGrantPermissionRespUfValid c := authRoleGrantPermissionRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `AuthRoleGrantPermissionResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem authRoleGrantPermissionRespOwnC_intro (l : Loc) (v : etcdserverpb.AuthRoleGrantPermissionResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire authRoleGrantPermissionRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      authRoleGrantPermissionRespOwnC (GF := GF) l ⟨oh, uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold authRoleGrantPermissionRespOwnC authRoleGrantPermissionRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
