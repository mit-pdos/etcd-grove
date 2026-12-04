/-
**`etcdserverpb.AuthDisableResponse` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03;
by the S4.1 recipe, from `PbPutResponse.lean` with its `PrevKv` removed): a nested instance with one
sub-message, `Header` (`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), in
the frozen message and in the owned one alike; the decoder and `Clone` freeze it before handing the
message out. The carrier, witness, owned and decoded objects are `PutResponse`'s with one sub-message
(`PbPutResponse.lean`'s header); `optHdr`, `hdrFz`, `optHdrFz`, `optHdrDec` are that file's.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthDisableResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthDisableResponse :=
  ⟨etcdserverpb.AuthDisableResponse.ty⟩

theorem pbSchemaOf_authDisableResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.AuthDisableResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.AuthDisableResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def authDisableRespCells (l : Loc) (c : AuthDisableRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthDisableResponse, go!"Header"] ↦□ ph ∗ optHdrFz ph c.header)

/-- **The level's pointer fields frozen, with its frozen sub-messages.** -/
def authDisableRespSubs (l : Loc) (c : AuthDisableRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthDisableResponse, go!"Header"] ↦□ ph ∗ optHdr ph c.header)

instance authDisableRespCells_persistent (l : Loc) (c : AuthDisableRespC) : Persistent (authDisableRespCells (GF := GF) l c) := by
  unfold authDisableRespCells; infer_instance

instance authDisableRespSubs_persistent (l : Loc) (c : AuthDisableRespC) : Persistent (authDisableRespSubs (GF := GF) l c) := by
  unfold authDisableRespSubs; infer_instance

instance authDisableRespCells_timeless (l : Loc) (c : AuthDisableRespC) : Timeless (authDisableRespCells (GF := GF) l c) := by
  unfold authDisableRespCells; infer_instance

open Iris.ProofMode in
theorem authDisableRespCells_agree (l : Loc) (c1 c2 : AuthDisableRespC) :
    authDisableRespCells (GF := GF) l c1 ⊢ authDisableRespCells l c2 -∗
      ⌜c1.header = c2.header⌝ := by
  unfold authDisableRespCells
  iintro ⟨%ph, H1, Hh⟩ ⟨%ph', H1', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact a1

end defs

open Iris.ProofMode in
instance pbLevelCells_authDisableResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthDisableResponse where
  cells l uf n := iprop(∃ c : AuthDisableRespC, authDisableRespCells l c ∗ ⌜c.uf = uf ∧ authDisableRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authDisableRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold authDisableRespSize
    rw [Ha, h1.1, h2.1]

theorem pbCells_authDisableResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthDisableResponse l uf n =
      iprop(∃ c : AuthDisableRespC, authDisableRespCells l c ∗ ⌜c.uf = uf ∧ authDisableRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthDisableResponse` holding exactly `c`.** -/
def authDisableRespRoC (l : Loc) (c : AuthDisableRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authDisableRespSubs l c ∗ pbMsg etcdserverpb.AuthDisableResponse l c.uf ∗
    ⌜ufWire authDisableRespSchema c.uf⌝)

instance authDisableRespRoC_persistent (l : Loc) (c : AuthDisableRespC) : Persistent (authDisableRespRoC (GF := GF) l c) := by
  unfold authDisableRespRoC; infer_instance

/-- The present sub-messages' size caches fresh, for good. -/
def authDisableRespSubFresh (ph : Loc) (c : AuthDisableRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance authDisableRespSubFresh_persistent (ph : Loc) (c : AuthDisableRespC) :
    Persistent (authDisableRespSubFresh (GF := GF) ph c) := by
  unfold authDisableRespSubFresh
  rcases c with ⟨_ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbAuthDisableRespC`'s
`PbCodecOk` witness). -/
def authDisableRespFresh (l : Loc) (c : AuthDisableRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.AuthDisableResponse l c.uf (authDisableRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.AuthDisableResponse, go!"Header"] ↦□ ph ∗ authDisableRespSubFresh ph c)

instance authDisableRespFresh_persistent (l : Loc) (c : AuthDisableRespC) : Persistent (authDisableRespFresh (GF := GF) l c) := by
  unfold authDisableRespFresh; infer_instance

open Iris.ProofMode in
theorem authDisableRespRoC_cells (l : Loc) (c : AuthDisableRespC) :
    authDisableRespRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthDisableResponse l c.uf (authDisableRespSize c) := by
  rw [pbCells_authDisableResp]
  unfold authDisableRespRoC authDisableRespSubs
  iintro ⟨-, ⟨%ph, #H1, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold authDisableRespCells
    iexists ph
    iframe H1
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*AuthDisableResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def authDisableRespOwnP (l : Loc) (c : AuthDisableRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthDisableResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.sizeCache' = sc ∧ ufWire authDisableRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*AuthDisableResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def authDisableRespOwnC (l : Loc) (c : AuthDisableRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), authDisableRespOwnP l c sc ph)

/-- An owned `*AuthDisableResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def authDisableRespOwnFresh (l : Loc) (c : AuthDisableRespC) : IProp GF :=
  iprop(∃ ph : Loc, authDisableRespOwnP l c (cacheStore (authDisableRespSize c)) ph ∗ authDisableRespSubFresh ph c)

/-- Any owned `*AuthDisableResponse`. -/
def authDisableRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthDisableResponse, l ↦ v)

/-- **A `*AuthDisableResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages too. -/
def authDisableRespDecSt (l : Loc) (c : AuthDisableRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthDisableResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem authDisableRespDecSt_freeze (l : Loc) (c : AuthDisableRespC) (hu : authDisableRespUfValid c) (E : CoPset) :
    authDisableRespDecSt (GF := GF) l c ⊢ |={E}=> authDisableRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold authDisableRespDecSt authDisableRespOwnC authDisableRespOwnP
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
theorem authDisableRespDecSt_any (l : Loc) (c : AuthDisableRespC) : authDisableRespDecSt (GF := GF) l c ⊢ authDisableRespAny l := by
  unfold authDisableRespDecSt authDisableRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a present sub-message of `src` merged into `c`'s
(allocated empty if nil), `src`'s unknown fields appended. -/
def authDisableRespMergeC (c src : AuthDisableRespC) : AuthDisableRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.uf ++ src.uf⟩

theorem authDisableRespMergeC_empty (src : AuthDisableRespC) : authDisableRespMergeC authDisableRespEmpty src = src := by
  rcases src with ⟨_ | h, u⟩ <;>
    simp [authDisableRespMergeC, authDisableRespEmpty, hdrMergeC_empty]

/-- **The store of a `AuthDisableResponse`** (`Store.lean`): each present sub-message a pointer to its own
store (`hdrTree`), an absent one nil. The unknown fields are not stored (a program's literal
cannot set them). -/
def authDisableRespTree (m : AuthDisableRespC) : VTree :=
  .strct etcdserverpb.AuthDisableResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty)]
    [optHdrTree m.header]

/-- The levels of a `AuthDisableResponse`: its own, and each present sub-message's. -/
def authDisableRespLevels (c : AuthDisableRespC) : List (FieldSchema × List w8) :=
  (authDisableRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem authDisableRespLevels_valid (c : AuthDisableRespC) :
    (∀ p ∈ authDisableRespLevels c, ufWire p.1 p.2) ↔ authDisableRespUfValid c := by
  rcases c with ⟨_ | h, u⟩ <;> simp [authDisableRespLevels, authDisableRespUfValid]

open Iris.ProofMode in
theorem authDisableRespRoC_valid (l : Loc) (c : AuthDisableRespC) : authDisableRespRoC (GF := GF) l c ⊢ ⌜authDisableRespUfValid c⌝ := by
  unfold authDisableRespRoC authDisableRespSubs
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
/-- **`AuthDisableResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthDisableRespM : PbModelC GF where
  ty := etcdserverpb.AuthDisableResponse.ty
  M := AuthDisableRespC
  ro l m := iprop(∃ c, authDisableRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := authDisableRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthDisableResponse))
  dec l m := iprop(∃ c, authDisableRespOwnC l c ∗ ⌜id c = m⌝)
  C := AuthDisableRespC
  roC := authDisableRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := authDisableRespLevels
  size := authDisableRespSize
  tree := authDisableRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := authDisableRespRoC_valid l c $$ H
    ipureintro
    exact (authDisableRespLevels_valid c).2 Hu
  decC := authDisableRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthDisableResponse`'s encoder**: `authDisableRespEnc`, its `enc_ok` the round trip (a theorem: no axiom). -/
def pbAuthDisableRespC : PbTypeC GF where
  data := pbAuthDisableRespM
  encd := { enc := authDisableRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨authDisableRespDecodeC_enc c ((authDisableRespLevels_valid c).1 hu) hs, authDisableRespEnc_length c⟩ }

/-- **`AuthDisableResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthDisableRespO : PbOwned (pbAuthDisableRespC (GF := GF)) where
  ownC := authDisableRespOwnC
  ownCFresh := authDisableRespOwnFresh
  anyC := authDisableRespAny

@[simp] theorem pbEncC_pbAuthDisableRespC (c : AuthDisableRespC) : pbEncC (pbAuthDisableRespC (GF := GF)) c = authDisableRespEnc c := rfl
@[simp] theorem pbAuthDisableRespC_ty : (pbAuthDisableRespC (GF := GF)).data.ty = etcdserverpb.AuthDisableResponse.ty := rfl
@[simp] theorem pbAuthDisableRespC_roC : (pbAuthDisableRespC (GF := GF)).data.roC = authDisableRespRoC := rfl
@[simp] theorem pbAuthDisableRespC_size : (pbAuthDisableRespC (GF := GF)).data.size = authDisableRespSize := rfl
@[simp] theorem pbAuthDisableRespC_decC (l : Loc) (c : AuthDisableRespC) :
    (pbAuthDisableRespC (GF := GF)).data.decC l c = authDisableRespOwnC l c := rfl
@[simp] theorem pbAuthDisableRespC_blank (l : Loc) :
    (pbAuthDisableRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthDisableResponse)) := rfl
theorem pbAuthDisableRespC_ufValid (c : AuthDisableRespC) :
    (pbAuthDisableRespC (GF := GF)).data.ufValid c ↔ authDisableRespUfValid c := authDisableRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `AuthDisableResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem authDisableRespOwnC_intro (l : Loc) (v : etcdserverpb.AuthDisableResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire authDisableRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      authDisableRespOwnC (GF := GF) l ⟨oh, uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold authDisableRespOwnC authDisableRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
