/-
**`membershippb.ClusterMemberAttrSetRequest` as a protobuf message type at its wire content** (#37 IRR step 1,
2026-12-04; `etcdserverpb.PbAuthRoleGrantPermissionRequest.lean` with its string a `uint64` and its sub-message the
`membershippb.Attributes`): a nested instance with one sub-message, `MemberAttributes` (`PbAttributes.lean`), always
**frozen** (`attrsRoC`, or nil), and the `uint64` `Member_ID`, a plain value. A content **marshals** iff its present
sub-message's strings are valid UTF-8 (`clusterMemberAttrSetReqStrOk`, as `MemberAddResponse`'s `member`).

The sub-message's own pieces (`optAttributes`, `attrsFz`, `optAttributesFz`, `optAttributesDec`, `attrsDecSt_freeze`,
`optAttributesTree`, `pbSchemaOf_attrs`) are `PbAttributes.lean`'s.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbClusterMemberAttrSetRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse
public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbAttributes

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType membershippb.ClusterMemberAttrSetRequest :=
  ⟨membershippb.ClusterMemberAttrSetRequest.ty⟩

theorem pbSchemaOf_clusterMemberAttrSetReq [GooseExts] [GoGlobalContext] :
    pbSchemaOf membershippb.ClusterMemberAttrSetRequest.ty = [] := by
  unfold pbSchemaOf membershippb.ClusterMemberAttrSetRequest.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

namespace EtcdPb

open models_lab.pbcodec (utf8Valid)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ### The carrier -/

/-- **The level's visible fields frozen, with its sub-message's frozen fields** (the carrier). -/
def clusterMemberAttrSetReqCells (l : Loc) (c : ClusterMemberAttrSetReqC) : IProp GF :=
  iprop(∃ po : Loc,
    l.[membershippb.ClusterMemberAttrSetRequest, go!"Member_ID"] ↦□ c.memberID ∗
    l.[membershippb.ClusterMemberAttrSetRequest, go!"MemberAttributes"] ↦□ po ∗ optAttributesFz po c.memberAttributes)

/-- **The level's visible fields frozen, with its frozen sub-message.** -/
def clusterMemberAttrSetReqSubs (l : Loc) (c : ClusterMemberAttrSetReqC) : IProp GF :=
  iprop(∃ po : Loc,
    l.[membershippb.ClusterMemberAttrSetRequest, go!"Member_ID"] ↦□ c.memberID ∗
    l.[membershippb.ClusterMemberAttrSetRequest, go!"MemberAttributes"] ↦□ po ∗ optAttributes po c.memberAttributes)

instance clusterMemberAttrSetReqCells_persistent (l : Loc) (c : ClusterMemberAttrSetReqC) :
    Persistent (clusterMemberAttrSetReqCells (GF := GF) l c) := by
  unfold clusterMemberAttrSetReqCells; infer_instance

instance clusterMemberAttrSetReqSubs_persistent (l : Loc) (c : ClusterMemberAttrSetReqC) :
    Persistent (clusterMemberAttrSetReqSubs (GF := GF) l c) := by
  unfold clusterMemberAttrSetReqSubs; infer_instance

instance clusterMemberAttrSetReqCells_timeless (l : Loc) (c : ClusterMemberAttrSetReqC) :
    Timeless (clusterMemberAttrSetReqCells (GF := GF) l c) := by
  unfold clusterMemberAttrSetReqCells; infer_instance

open Iris.ProofMode in
theorem clusterMemberAttrSetReqCells_agree (l : Loc) (c1 c2 : ClusterMemberAttrSetReqC) :
    clusterMemberAttrSetReqCells (GF := GF) l c1 ⊢ clusterMemberAttrSetReqCells l c2 -∗
      ⌜c1.memberID = c2.memberID ∧ c1.memberAttributes = c2.memberAttributes⌝ := by
  unfold clusterMemberAttrSetReqCells
  iintro ⟨%po, H1, H3, Hh⟩ ⟨%po', H1', H3', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  subst e3
  ihave %a1 := optAttributesFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact ⟨e1, a1⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_clusterMemberAttrSetReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF membershippb.ClusterMemberAttrSetRequest where
  cells l uf n := iprop(∃ c : ClusterMemberAttrSetReqC, clusterMemberAttrSetReqCells l c ∗ ⌜c.uf = uf ∧ clusterMemberAttrSetReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := clusterMemberAttrSetReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold clusterMemberAttrSetReqSize
    rw [Ha.1, Ha.2, h1.1, h2.1]

theorem pbCells_clusterMemberAttrSetReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) membershippb.ClusterMemberAttrSetRequest l uf n =
      iprop(∃ c : ClusterMemberAttrSetReqC, clusterMemberAttrSetReqCells l c ∗ ⌜c.uf = uf ∧ clusterMemberAttrSetReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*ClusterMemberAttrSetRequest` holding exactly `c`.** -/
def clusterMemberAttrSetReqRoC (l : Loc) (c : ClusterMemberAttrSetReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ clusterMemberAttrSetReqSubs l c ∗ pbMsg membershippb.ClusterMemberAttrSetRequest l c.uf ∗
    ⌜ufWire clusterMemberAttrSetReqSchema c.uf⌝)

instance clusterMemberAttrSetReqRoC_persistent (l : Loc) (c : ClusterMemberAttrSetReqC) :
    Persistent (clusterMemberAttrSetReqRoC (GF := GF) l c) := by
  unfold clusterMemberAttrSetReqRoC; infer_instance

/-- The present sub-message's size cache fresh, for good. -/
def clusterMemberAttrSetReqSubFresh (po : Loc) (c : ClusterMemberAttrSetReqC) : IProp GF :=
  match c.memberAttributes with | none => iprop(True) | some o => attrsFresh po o

instance clusterMemberAttrSetReqSubFresh_persistent (po : Loc) (c : ClusterMemberAttrSetReqC) :
    Persistent (clusterMemberAttrSetReqSubFresh (GF := GF) po c) := by
  unfold clusterMemberAttrSetReqSubFresh
  rcases c with ⟨_, _ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-message fresh, for good** (`pbClusterMemberAttrSetReqC`'s
`PbCodecOk` witness). -/
def clusterMemberAttrSetReqFresh (l : Loc) (c : ClusterMemberAttrSetReqC) : IProp GF :=
  iprop(pbFresh membershippb.ClusterMemberAttrSetRequest l c.uf (clusterMemberAttrSetReqSize c) ∗
    ∃ po : Loc, l.[membershippb.ClusterMemberAttrSetRequest, go!"MemberAttributes"] ↦□ po ∗ clusterMemberAttrSetReqSubFresh po c)

instance clusterMemberAttrSetReqFresh_persistent (l : Loc) (c : ClusterMemberAttrSetReqC) :
    Persistent (clusterMemberAttrSetReqFresh (GF := GF) l c) := by
  unfold clusterMemberAttrSetReqFresh; infer_instance

open Iris.ProofMode in
theorem clusterMemberAttrSetReqRoC_cells (l : Loc) (c : ClusterMemberAttrSetReqC) :
    clusterMemberAttrSetReqRoC (GF := GF) l c ⊢
      pbCells membershippb.ClusterMemberAttrSetRequest l c.uf (clusterMemberAttrSetReqSize c) := by
  rw [pbCells_clusterMemberAttrSetReq]
  unfold clusterMemberAttrSetReqRoC clusterMemberAttrSetReqSubs
  iintro ⟨-, ⟨%po, #H1, #H3, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold clusterMemberAttrSetReqCells
    iexists po
    iframe H1 H3
    iapply optAttributes_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*ClusterMemberAttrSetRequest` holding `c`**, its cache `sc`, its frozen sub-message at `po`. -/
def clusterMemberAttrSetReqOwnP (l : Loc) (c : ClusterMemberAttrSetReqC) (sc : w32) (po : Loc) : IProp GF :=
  iprop(∃ v : membershippb.ClusterMemberAttrSetRequest, l ↦ v ∗
    ⌜v.Member_ID' = c.memberID ∧ v.MemberAttributes' = po ∧
      v.sizeCache' = sc ∧ ufWire clusterMemberAttrSetReqSchema c.uf⌝ ∗
    optAttributes po c.memberAttributes ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*ClusterMemberAttrSetRequest` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def clusterMemberAttrSetReqOwnC (l : Loc) (c : ClusterMemberAttrSetReqC) : IProp GF :=
  iprop(∃ (sc : w32) (po : Loc), clusterMemberAttrSetReqOwnP l c sc po)

/-- An owned `*ClusterMemberAttrSetRequest` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def clusterMemberAttrSetReqOwnFresh (l : Loc) (c : ClusterMemberAttrSetReqC) : IProp GF :=
  iprop(∃ po : Loc, clusterMemberAttrSetReqOwnP l c (cacheStore (clusterMemberAttrSetReqSize c)) po ∗ clusterMemberAttrSetReqSubFresh po c)

/-- Any owned `*ClusterMemberAttrSetRequest`. -/
def clusterMemberAttrSetReqAny (l : Loc) : IProp GF := iprop(∃ v : membershippb.ClusterMemberAttrSetRequest, l ↦ v)

/-- **A `*ClusterMemberAttrSetRequest` at `l` holding `c` while it is decoded or merged into**, its sub-message too. -/
def clusterMemberAttrSetReqDecSt (l : Loc) (c : ClusterMemberAttrSetReqC) : IProp GF :=
  iprop(∃ v : membershippb.ClusterMemberAttrSetRequest,
    l ↦ v ∗ optAttributesDec v.MemberAttributes' c.memberAttributes ∗
    ⌜v.Member_ID' = c.memberID⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-message frozen**: the owned object. -/
theorem clusterMemberAttrSetReqDecSt_freeze (l : Loc) (c : ClusterMemberAttrSetReqC) (hu : clusterMemberAttrSetReqUfValid c) (E : CoPset) :
    clusterMemberAttrSetReqDecSt (GF := GF) l c ⊢ |={E}=> clusterMemberAttrSetReqOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold clusterMemberAttrSetReqDecSt clusterMemberAttrSetReqOwnC clusterMemberAttrSetReqOwnP
  iintro ⟨%v, Hl, Hh, %Hd, HUs, -⟩
  ihave Hh' : |={E}=> optAttributes (GF := GF) v.MemberAttributes' c.memberAttributes $$ [Hh]
  · cases hh : c.memberAttributes with
    | none => simp only [optAttributesDec, optAttributes]; iintro; iexact Hh
    | some o =>
      simp only [optAttributesDec, optAttributes]
      iapply (attrsDecSt_freeze _ o (hu1 o hh) E)
      iexact Hh
  imod Hh' with Hh
  imodintro
  iexists v.sizeCache', v.MemberAttributes', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨Hd, rfl, rfl, hu0⟩
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem clusterMemberAttrSetReqDecSt_any (l : Loc) (c : ClusterMemberAttrSetReqC) :
    clusterMemberAttrSetReqDecSt (GF := GF) l c ⊢ clusterMemberAttrSetReqAny l := by
  unfold clusterMemberAttrSetReqDecSt clusterMemberAttrSetReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a non-zero `uint64` overwrites, `src`'s `MemberAttributes` merged
into `c`'s (allocated empty if nil), `src`'s unknown fields appended. -/
def clusterMemberAttrSetReqMergeC (c src : ClusterMemberAttrSetReqC) : ClusterMemberAttrSetReqC :=
  ⟨if src.memberID = 0 then c.memberID else src.memberID,
   match src.memberAttributes with
    | none => c.memberAttributes | some so => some (attrsMergeC (c.memberAttributes.getD attrsEmpty) so),
   c.uf ++ src.uf⟩

theorem clusterMemberAttrSetReqMergeC_empty (src : ClusterMemberAttrSetReqC) :
    clusterMemberAttrSetReqMergeC clusterMemberAttrSetReqEmpty src = src := by
  rcases src with ⟨n, _ | o, u⟩ <;>
    simp only [clusterMemberAttrSetReqMergeC, clusterMemberAttrSetReqEmpty, attrsMergeC_empty, alarmMem_ite_z64,
      List.nil_append, Option.getD_none]

/-- **The store of a `ClusterMemberAttrSetRequest`** (`Store.lean`): `Member_ID`, the present `MemberAttributes` a
pointer to its store. The unknown fields are not stored. -/
def clusterMemberAttrSetReqTree (m : ClusterMemberAttrSetReqC) : VTree :=
  .strct membershippb.ClusterMemberAttrSetRequest.ty
    [(go!"Member_ID", go.uint64), (go!"MemberAttributes", go.GoType.PointerType membershippb.Attributes.ty)]
    [.leaf #m.memberID, optAttributesTree m.memberAttributes]

/-- The levels of a `ClusterMemberAttrSetRequest`: its own, and its `MemberAttributes`'s if present. -/
def clusterMemberAttrSetReqLevels (c : ClusterMemberAttrSetReqC) : List (FieldSchema × List w8) :=
  (clusterMemberAttrSetReqSchema, c.uf) ::
    (match c.memberAttributes with | none => [] | some o => [(attrsSchema, o.uf)])

theorem clusterMemberAttrSetReqLevels_valid (c : ClusterMemberAttrSetReqC) :
    (∀ p ∈ clusterMemberAttrSetReqLevels c, ufWire p.1 p.2) ↔ clusterMemberAttrSetReqUfValid c := by
  rcases c with ⟨n, _ | o, u⟩ <;> simp [clusterMemberAttrSetReqLevels, clusterMemberAttrSetReqUfValid]

open Iris.ProofMode in
theorem clusterMemberAttrSetReqRoC_valid (l : Loc) (c : ClusterMemberAttrSetReqC) :
    clusterMemberAttrSetReqRoC (GF := GF) l c ⊢ ⌜clusterMemberAttrSetReqUfValid c⌝ := by
  unfold clusterMemberAttrSetReqRoC clusterMemberAttrSetReqSubs
  iintro ⟨-, ⟨%po, -, -, Hh⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ o, c.memberAttributes = some o → ufWire attrsSchema o.uf⌝ $$ [Hh]
  · cases hh : c.memberAttributes with
    | none => ipureintro; intro o e; cases e
    | some o =>
      simp only [optAttributes]; unfold attrsRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro o' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hu, H1⟩

open Iris.ProofMode in
/-- **`ClusterMemberAttrSetRequest` at its wire content: the data** (no axiom). Its model is its content; it marshals
iff its sub-message's strings are valid UTF-8. -/
def pbClusterMemberAttrSetReqM : PbModelC GF where
  ty := membershippb.ClusterMemberAttrSetRequest.ty
  M := ClusterMemberAttrSetReqC
  ro l m := iprop(∃ c, clusterMemberAttrSetReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := clusterMemberAttrSetReqStrOk m
  wire m bs := clusterMemberAttrSetReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val membershippb.ClusterMemberAttrSetRequest))
  dec l m := iprop(∃ c, clusterMemberAttrSetReqOwnC l c ∗ ⌜id c = m⌝)
  C := ClusterMemberAttrSetReqC
  roC := clusterMemberAttrSetReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := clusterMemberAttrSetReqLevels
  size := clusterMemberAttrSetReqSize
  tree := clusterMemberAttrSetReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := clusterMemberAttrSetReqRoC_valid l c $$ H
    ipureintro
    exact (clusterMemberAttrSetReqLevels_valid c).2 Hu
  decC := clusterMemberAttrSetReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`ClusterMemberAttrSetRequest`'s encoder**: `clusterMemberAttrSetReqEnc`, its `enc_ok` the round trip (a theorem: no
axiom), for a content that marshals. -/
def pbClusterMemberAttrSetReqC : PbTypeC GF where
  data := pbClusterMemberAttrSetReqM
  encd := { enc := clusterMemberAttrSetReqEnc
            enc_ok := fun c hm hu hs =>
              ⟨clusterMemberAttrSetReqDecodeC_enc c ((clusterMemberAttrSetReqLevels_valid c).1 hu) hm hs,
                clusterMemberAttrSetReqEnc_length c⟩ }

/-- **`ClusterMemberAttrSetRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbClusterMemberAttrSetReqO : PbOwned (pbClusterMemberAttrSetReqC (GF := GF)) where
  ownC := clusterMemberAttrSetReqOwnC
  ownCFresh := clusterMemberAttrSetReqOwnFresh
  anyC := clusterMemberAttrSetReqAny

@[simp] theorem pbEncC_pbClusterMemberAttrSetReqC (c : ClusterMemberAttrSetReqC) :
    pbEncC (pbClusterMemberAttrSetReqC (GF := GF)) c = clusterMemberAttrSetReqEnc c := rfl
@[simp] theorem pbClusterMemberAttrSetReqC_ty :
    (pbClusterMemberAttrSetReqC (GF := GF)).data.ty = membershippb.ClusterMemberAttrSetRequest.ty := rfl
@[simp] theorem pbClusterMemberAttrSetReqC_roC : (pbClusterMemberAttrSetReqC (GF := GF)).data.roC = clusterMemberAttrSetReqRoC := rfl
@[simp] theorem pbClusterMemberAttrSetReqC_size : (pbClusterMemberAttrSetReqC (GF := GF)).data.size = clusterMemberAttrSetReqSize := rfl
@[simp] theorem pbClusterMemberAttrSetReqC_decC (l : Loc) (c : ClusterMemberAttrSetReqC) :
    (pbClusterMemberAttrSetReqC (GF := GF)).data.decC l c = clusterMemberAttrSetReqOwnC l c := rfl
@[simp] theorem pbClusterMemberAttrSetReqC_blank (l : Loc) :
    (pbClusterMemberAttrSetReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val membershippb.ClusterMemberAttrSetRequest)) := rfl
theorem pbClusterMemberAttrSetReqC_ufValid (c : ClusterMemberAttrSetReqC) :
    (pbClusterMemberAttrSetReqC (GF := GF)).data.ufValid c ↔ clusterMemberAttrSetReqUfValid c := clusterMemberAttrSetReqLevels_valid c
theorem pbClusterMemberAttrSetReqC_marshals (c : ClusterMemberAttrSetReqC) :
    (pbClusterMemberAttrSetReqC (GF := GF)).data.marshals ((pbClusterMemberAttrSetReqC (GF := GF)).data.modelOf c) ↔
      clusterMemberAttrSetReqStrOk c := .rfl

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `ClusterMemberAttrSetRequest`** (`ownC`'s intro law, as
`leaseGrantRespOwnC_intro`): its `MemberAttributes` frozen first. -/
theorem clusterMemberAttrSetReqOwnC_intro (l : Loc) (v : membershippb.ClusterMemberAttrSetRequest) (oo : Option AttrsC)
    (du : DFrac) (uf : List w8) (hu : ufWire clusterMemberAttrSetReqSchema uf) :
    l ↦ v ∗ optAttributes v.MemberAttributes' oo ∗ v.unknownFields' ↦*{du} uf ⊢
      clusterMemberAttrSetReqOwnC (GF := GF) l ⟨v.Member_ID', oo, uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold clusterMemberAttrSetReqOwnC clusterMemberAttrSetReqOwnP
  iexists v.sizeCache', v.MemberAttributes', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
