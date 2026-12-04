/-
**`etcdserverpb.AuthStatusResponse` as a protobuf message type at its wire content** (#37 S4.3 batch H, from `LeaseKeepAliveResponse`'s (batch B),
2026-12-03; by the S4.1 recipe, `PbLeaseGrantResponse.lean` without its string): a nested instance with one
sub-message, `Header` (`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), and the
scalars `Enabled`, `AuthRevision`, plain values.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthStatusResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthStatusResponse :=
  ⟨etcdserverpb.AuthStatusResponse.ty⟩

theorem pbSchemaOf_authStatusResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.AuthStatusResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.AuthStatusResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-- **The level's visible fields frozen, with its sub-message's frozen fields** (the carrier). -/
def authStatusRespCells (l : Loc) (c : AuthStatusRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthStatusResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.AuthStatusResponse, go!"Enabled"] ↦□ c.enabled ∗
    l.[etcdserverpb.AuthStatusResponse, go!"AuthRevision"] ↦□ c.authRevision ∗ optHdrFz ph c.header)

/-- **The level's visible fields frozen, with its frozen sub-message.** -/
def authStatusRespSubs (l : Loc) (c : AuthStatusRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthStatusResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.AuthStatusResponse, go!"Enabled"] ↦□ c.enabled ∗
    l.[etcdserverpb.AuthStatusResponse, go!"AuthRevision"] ↦□ c.authRevision ∗ optHdr ph c.header)

instance authStatusRespCells_persistent (l : Loc) (c : AuthStatusRespC) :
    Persistent (authStatusRespCells (GF := GF) l c) := by
  unfold authStatusRespCells; infer_instance

instance authStatusRespSubs_persistent (l : Loc) (c : AuthStatusRespC) :
    Persistent (authStatusRespSubs (GF := GF) l c) := by
  unfold authStatusRespSubs; infer_instance

instance authStatusRespCells_timeless (l : Loc) (c : AuthStatusRespC) :
    Timeless (authStatusRespCells (GF := GF) l c) := by
  unfold authStatusRespCells; infer_instance

open Iris.ProofMode in
theorem authStatusRespCells_agree (l : Loc) (c1 c2 : AuthStatusRespC) :
    authStatusRespCells (GF := GF) l c1 ⊢ authStatusRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.enabled = c2.enabled ∧ c1.authRevision = c2.authRevision⌝ := by
  unfold authStatusRespCells
  iintro ⟨%ph, H1, H2, H3, Hh⟩ ⟨%ph', H1', H2', H3', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ H2 H2'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact ⟨a1, e2, e3⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_authStatusResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthStatusResponse where
  cells l uf n := iprop(∃ c : AuthStatusRespC, authStatusRespCells l c ∗ ⌜c.uf = uf ∧ authStatusRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authStatusRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold authStatusRespSize
    rw [Ha.1, Ha.2.1, Ha.2.2, h1.1, h2.1]

theorem pbCells_authStatusResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthStatusResponse l uf n =
      iprop(∃ c : AuthStatusRespC, authStatusRespCells l c ∗ ⌜c.uf = uf ∧ authStatusRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthStatusResponse` holding exactly `c`.** -/
def authStatusRespRoC (l : Loc) (c : AuthStatusRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authStatusRespSubs l c ∗ pbMsg etcdserverpb.AuthStatusResponse l c.uf ∗
    ⌜ufWire authStatusRespSchema c.uf⌝)

instance authStatusRespRoC_persistent (l : Loc) (c : AuthStatusRespC) :
    Persistent (authStatusRespRoC (GF := GF) l c) := by
  unfold authStatusRespRoC; infer_instance

/-- The present sub-message's size cache fresh, for good. -/
def authStatusRespSubFresh (ph : Loc) (c : AuthStatusRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance authStatusRespSubFresh_persistent (ph : Loc) (c : AuthStatusRespC) :
    Persistent (authStatusRespSubFresh (GF := GF) ph c) := by
  unfold authStatusRespSubFresh
  rcases c with ⟨_ | _, _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-message fresh, for good** (`pbAuthStatusRespC`'s
`PbCodecOk` witness). -/
def authStatusRespFresh (l : Loc) (c : AuthStatusRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.AuthStatusResponse l c.uf (authStatusRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.AuthStatusResponse, go!"Header"] ↦□ ph ∗ authStatusRespSubFresh ph c)

instance authStatusRespFresh_persistent (l : Loc) (c : AuthStatusRespC) :
    Persistent (authStatusRespFresh (GF := GF) l c) := by
  unfold authStatusRespFresh; infer_instance

open Iris.ProofMode in
theorem authStatusRespRoC_cells (l : Loc) (c : AuthStatusRespC) :
    authStatusRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.AuthStatusResponse l c.uf (authStatusRespSize c) := by
  rw [pbCells_authStatusResp]
  unfold authStatusRespRoC authStatusRespSubs
  iintro ⟨-, ⟨%ph, #H1, #H2, #H3, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold authStatusRespCells
    iexists ph
    iframe H1 H2 H3
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*AuthStatusResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def authStatusRespOwnP (l : Loc) (c : AuthStatusRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthStatusResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.Enabled' = c.enabled ∧ v.AuthRevision' = c.authRevision ∧ v.sizeCache' = sc ∧
      ufWire authStatusRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*AuthStatusResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def authStatusRespOwnC (l : Loc) (c : AuthStatusRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), authStatusRespOwnP l c sc ph)

/-- An owned `*AuthStatusResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def authStatusRespOwnFresh (l : Loc) (c : AuthStatusRespC) : IProp GF :=
  iprop(∃ ph : Loc, authStatusRespOwnP l c (cacheStore (authStatusRespSize c)) ph ∗ authStatusRespSubFresh ph c)

/-- Any owned `*AuthStatusResponse`. -/
def authStatusRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthStatusResponse, l ↦ v)

/-- **A `*AuthStatusResponse` at `l` holding `c` while it is decoded or merged into**, its sub-message too. -/
def authStatusRespDecSt (l : Loc) (c : AuthStatusRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthStatusResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗ ⌜v.Enabled' = c.enabled ∧ v.AuthRevision' = c.authRevision⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-message frozen**: the owned object. -/
theorem authStatusRespDecSt_freeze (l : Loc) (c : AuthStatusRespC) (hu : authStatusRespUfValid c) (E : CoPset) :
    authStatusRespDecSt (GF := GF) l c ⊢ |={E}=> authStatusRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold authStatusRespDecSt authStatusRespOwnC authStatusRespOwnP
  iintro ⟨%v, Hl, Hh, %Hd, HUs, -⟩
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
  · ipureintro; exact ⟨rfl, Hd.1, Hd.2, rfl, hu0⟩
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem authStatusRespDecSt_any (l : Loc) (c : AuthStatusRespC) :
    authStatusRespDecSt (GF := GF) l c ⊢ authStatusRespAny l := by
  unfold authStatusRespDecSt authStatusRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if
nil), a non-zero scalar overwrites, `src`'s unknown fields appended. -/
def authStatusRespMergeC (c src : AuthStatusRespC) : AuthStatusRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   src.enabled || c.enabled,
   if src.authRevision = 0 then c.authRevision else src.authRevision,
   c.uf ++ src.uf⟩

theorem authStatusRespMergeC_empty (src : AuthStatusRespC) :
    authStatusRespMergeC authStatusRespEmpty src = src := by
  rcases src with ⟨_ | h, x, y, u⟩ <;>
    by_cases hy : y = 0 <;>
    simp only [authStatusRespMergeC, authStatusRespEmpty, hdrMergeC_empty, hy, ite_true, ite_false,
      List.nil_append, Option.getD_none, Bool.or_false] <;>
    (try subst hy) <;> rfl

/-- **The store of a `AuthStatusResponse`** (`Store.lean`): the present `Header` a pointer to its store,
`Enabled`, `AuthRevision`. The unknown fields are not stored. -/
def authStatusRespTree (m : AuthStatusRespC) : VTree :=
  .strct etcdserverpb.AuthStatusResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty), (go!"Enabled", go.bool),
     (go!"AuthRevision", go.uint64)]
    [optHdrTree m.header, .leaf #m.enabled, .leaf #m.authRevision]

/-- The levels of a `AuthStatusResponse`: its own, and its `Header`'s if present. -/
def authStatusRespLevels (c : AuthStatusRespC) : List (FieldSchema × List w8) :=
  (authStatusRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem authStatusRespLevels_valid (c : AuthStatusRespC) :
    (∀ p ∈ authStatusRespLevels c, ufWire p.1 p.2) ↔ authStatusRespUfValid c := by
  rcases c with ⟨_ | h, x, y, u⟩ <;> simp [authStatusRespLevels, authStatusRespUfValid]

open Iris.ProofMode in
theorem authStatusRespRoC_valid (l : Loc) (c : AuthStatusRespC) :
    authStatusRespRoC (GF := GF) l c ⊢ ⌜authStatusRespUfValid c⌝ := by
  unfold authStatusRespRoC authStatusRespSubs
  iintro ⟨-, ⟨%ph, -, -, -, Hh⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hu, H1⟩

open Iris.ProofMode in
/-- **`AuthStatusResponse` at its wire content: the data** (no axiom). Its model is its content; it
every content marshals. -/
def pbAuthStatusRespM : PbModelC GF where
  ty := etcdserverpb.AuthStatusResponse.ty
  M := AuthStatusRespC
  ro l m := iprop(∃ c, authStatusRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := authStatusRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthStatusResponse))
  dec l m := iprop(∃ c, authStatusRespOwnC l c ∗ ⌜id c = m⌝)
  C := AuthStatusRespC
  roC := authStatusRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := authStatusRespLevels
  size := authStatusRespSize
  tree := authStatusRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := authStatusRespRoC_valid l c $$ H
    ipureintro
    exact (authStatusRespLevels_valid c).2 Hu
  decC := authStatusRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthStatusResponse`'s encoder**: `authStatusRespEnc`, its `enc_ok` the round trip (a theorem: no
axiom). -/
def pbAuthStatusRespC : PbTypeC GF where
  data := pbAuthStatusRespM
  encd := { enc := authStatusRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨authStatusRespDecodeC_enc c ((authStatusRespLevels_valid c).1 hu) hs,
                authStatusRespEnc_length c⟩ }

/-- **`AuthStatusResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthStatusRespO : PbOwned (pbAuthStatusRespC (GF := GF)) where
  ownC := authStatusRespOwnC
  ownCFresh := authStatusRespOwnFresh
  anyC := authStatusRespAny

@[simp] theorem pbEncC_pbAuthStatusRespC (c : AuthStatusRespC) :
    pbEncC (pbAuthStatusRespC (GF := GF)) c = authStatusRespEnc c := rfl
@[simp] theorem pbAuthStatusRespC_ty :
    (pbAuthStatusRespC (GF := GF)).data.ty = etcdserverpb.AuthStatusResponse.ty := rfl
@[simp] theorem pbAuthStatusRespC_roC : (pbAuthStatusRespC (GF := GF)).data.roC = authStatusRespRoC := rfl
@[simp] theorem pbAuthStatusRespC_size : (pbAuthStatusRespC (GF := GF)).data.size = authStatusRespSize := rfl
@[simp] theorem pbAuthStatusRespC_decC (l : Loc) (c : AuthStatusRespC) :
    (pbAuthStatusRespC (GF := GF)).data.decC l c = authStatusRespOwnC l c := rfl
@[simp] theorem pbAuthStatusRespC_blank (l : Loc) :
    (pbAuthStatusRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthStatusResponse)) := rfl
theorem pbAuthStatusRespC_ufValid (c : AuthStatusRespC) :
    (pbAuthStatusRespC (GF := GF)).data.ufValid c ↔ authStatusRespUfValid c := authStatusRespLevels_valid c
open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `AuthStatusResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem authStatusRespOwnC_intro (l : Loc) (v : etcdserverpb.AuthStatusResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire authStatusRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      authStatusRespOwnC (GF := GF) l ⟨oh, v.Enabled', v.AuthRevision', uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold authStatusRespOwnC authStatusRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
