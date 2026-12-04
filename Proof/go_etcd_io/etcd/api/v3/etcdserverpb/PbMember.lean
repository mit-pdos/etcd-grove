/-
**`etcdserverpb.Member` as a protobuf message type at its wire content** (#37 S4.3 batch H,
2026-12-04, pb37-h-s43m; `PbMemberUpdateRequest.lean` with a string `Name` (as `AuthRoleAddRequest`'s), a second
string slice `ClientURLs` and a `bool` `IsLearner` (as `AuthStatusResponse`'s `Enabled`)): its frozen, owned and decoded objects, its `PbModelC` data (its model its content), encoder and
`PbTypeC` instance `pbMemberC`, and its owned predicates `pbMemberO` (`PbOwned`). Nothing is registered (there is no registry
since #37 S5); `PbCodecOk pbMemberC` and `PbOwnedOk pbMemberC pbMemberO` are proved
(`PbMemberCodecOk.lean`). A content **marshals** iff its strings are valid UTF-8 (`memberStrValid`: `Name` and
every element of `PeerURLs` and `ClientURLs`). Frozen, owned and decoded objects as QuePaxa's `DecideRequest`'s,
the scalars and the string beside the slices.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberWire
public import Proof.go_etcd_io.raft.v3.InvPbCore
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeader

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.Member :=
  ⟨etcdserverpb.Member.ty⟩

theorem pbSchemaOf_member [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.Member.ty = [] := by
  unfold pbSchemaOf etcdserverpb.Member.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-- **A `*Member`'s visible fields at `dq`**: the scalars and the string `c`'s, the `PeerURLs` slice `s1`, the
`ClientURLs` slice `s2`. -/
def memberFields (l : Loc) (dq : DFrac) (s1 s2 : GoSlice) (c : MemberC) : IProp GF :=
  iprop(l.[etcdserverpb.Member, go!"ID"] ↦{dq} c.id ∗
    l.[etcdserverpb.Member, go!"Name"] ↦{dq} c.name ∗
    l.[etcdserverpb.Member, go!"PeerURLs"] ↦{dq} s1 ∗
    l.[etcdserverpb.Member, go!"ClientURLs"] ↦{dq} s2 ∗
    l.[etcdserverpb.Member, go!"IsLearner"] ↦{dq} c.isLearner)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def memberCells (l : Loc) (c : MemberC) : IProp GF :=
  iprop(∃ s1 s2 : GoSlice, memberFields l DFrac.discard s1 s2 c ∗ s1 ↦*□ c.peerURLs ∗ s2 ↦*□ c.clientURLs)

instance memberFields_persistent (l : Loc) (s1 s2 : GoSlice) (c : MemberC) :
    Persistent (memberFields (GF := GF) l DFrac.discard s1 s2 c) := by
  unfold memberFields; infer_instance

instance memberCells_persistent (l : Loc) (c : MemberC) : Persistent (memberCells (GF := GF) l c) := by
  unfold memberCells; infer_instance

instance memberCells_timeless (l : Loc) (c : MemberC) : Timeless (memberCells (GF := GF) l c) := by
  unfold memberCells memberFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem memberCells_agree (l : Loc) (c1 c2 : MemberC) :
    memberCells (GF := GF) l c1 ⊢ memberCells l c2 -∗
      ⌜c1.id = c2.id ∧ c1.name = c2.name ∧ c1.peerURLs = c2.peerURLs ∧ c1.clientURLs = c2.clientURLs ∧
        c1.isLearner = c2.isLearner⌝ := by
  unfold memberCells memberFields
  iintro ⟨%s1, %s2, ⟨HF1, HF2, HF3, HF4, HF5⟩, HB1, HB2⟩ ⟨%s1', %s2', ⟨HF1', HF2', HF3', HF4', HF5'⟩, HB1', HB2'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HF3 HF3'
  ihave %h4 := typedPointsto_agree_wand _ _ _ _ _ $$ HF4 HF4'
  ihave %h5 := typedPointsto_agree_wand _ _ _ _ _ $$ HF5 HF5'
  subst h3 h4
  ihave %e1 := ownSlice_agree _ _ _ _ _ $$ HB1 HB1'
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ HB2 HB2'
  ipureintro; exact ⟨h1, h2, e1, e2, h5⟩

theorem memberSize_congr (c1 c2 : MemberC)
    (h : c1.id = c2.id ∧ c1.name = c2.name ∧ c1.peerURLs = c2.peerURLs ∧ c1.clientURLs = c2.clientURLs ∧
      c1.isLearner = c2.isLearner) (hu : c1.uf = c2.uf) :
    memberSize c1 = memberSize c2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold memberSize
  rw [h1, h2, h3, h4, h5, hu]

end defs

open Iris.ProofMode in
/-- **`Member`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_member [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.Member where
  cells l uf n := iprop(∃ c : MemberC, memberCells l c ∗ ⌜c.uf = uf ∧ memberSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := memberCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact memberSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_member [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.Member l uf n =
      iprop(∃ c : MemberC, memberCells l c ∗ ⌜c.uf = uf ∧ memberSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*Member` holding exactly `c`** (see the file header). -/
def memberRoC (l : Loc) (c : MemberC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ memberCells l c ∗ pbMsg etcdserverpb.Member l c.uf ∗
    ⌜ufWire memberSchema c.uf⌝)

instance memberRoC_persistent (l : Loc) (c : MemberC) : Persistent (memberRoC (GF := GF) l c) := by
  unfold memberRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbMemberC`'s `PbCodecOk` witness). -/
def memberFresh (l : Loc) (c : MemberC) : IProp GF :=
  pbFresh etcdserverpb.Member l c.uf (memberSize c)

instance memberFresh_persistent (l : Loc) (c : MemberC) : Persistent (memberFresh (GF := GF) l c) := by
  unfold memberFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `Member`'s visible fields are its carrier at its size. -/
theorem memberRoC_cells (l : Loc) (c : MemberC) :
    memberRoC (GF := GF) l c ⊢ pbCells etcdserverpb.Member l c.uf (memberSize c) := by
  rw [pbCells_member]
  unfold memberRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the elements and the unknown fields' bytes at some fractions, the unknown
fields valid. -/
def memberOwnV (v : etcdserverpb.Member) (c : MemberC) : IProp GF :=
  iprop((∃ d, v.PeerURLs' ↦*{d} c.peerURLs) ∗ (∃ d, v.ClientURLs' ↦*{d} c.clientURLs) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.ID' = c.id ∧ v.Name' = c.name ∧ v.IsLearner' = c.isLearner ∧ ufWire memberSchema c.uf⌝)

/-- **An owned `*Member` holding `c`, its size cache `sc`.** -/
def memberOwnAt (l : Loc) (c : MemberC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.Member, l ↦ v ∗ memberOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*Member` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def memberOwnC (l : Loc) (c : MemberC) : IProp GF := iprop(∃ sc, memberOwnAt l c sc)

/-- Any owned `*Member` (`PbOwned`'s `anyC`). -/
def memberAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.Member, l ↦ v)

/-- **The store of a `Member`** (`Store.lean`): the elements a fresh slice, `nil` if none. The unknown
fields are not stored (a program's literal cannot set them). -/
def memberTree (m : MemberC) : VTree :=
  .strct etcdserverpb.Member.ty
    [(go!"ID", go.uint64), (go!"Name", go.string), (go!"PeerURLs", go.GoType.SliceType go.string),
     (go!"ClientURLs", go.GoType.SliceType go.string), (go!"IsLearner", go.bool)]
    [.leaf #m.id, .leaf #m.name, bytesTree go.string m.peerURLs, bytesTree go.string m.clientURLs,
     .leaf #m.isLearner]

open Iris.ProofMode in
/-- **`Member` at its wire content: the data** (no axiom). Its model is its content. -/
def pbMemberM : PbModelC GF where
  ty := etcdserverpb.Member.ty
  M := MemberC
  ro l m := iprop(∃ c, memberRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := memberStrValid m
  wire m bs := memberDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.Member))
  dec l m := iprop(∃ c, memberOwnC l c ∗ ⌜id c = m⌝)
  C := MemberC
  roC := memberRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(memberSchema, c.uf)]
  size := memberSize
  tree := memberTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold memberRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := memberOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`Member`'s encoder**: `memberEnc`, whose `enc_ok` is the round trip with `memberEnc_length` (a
theorem: no axiom). -/
def pbMemberC : PbTypeC GF where
  data := pbMemberM
  encd := { enc := memberEnc
            enc_ok := fun c hm hu hs => by
              have hl := memberEnc_length c
              have hs' : memberSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show memberDecodeC (memberEnc c) = some c
              exact memberDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`Member`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbMemberO : PbOwned (pbMemberC (GF := GF)) where
  ownC := memberOwnC
  ownCFresh l c := memberOwnAt l c (cacheStore (memberSize c))
  anyC := memberAny

@[simp] theorem pbEncC_pbMemberC (c : MemberC) : pbEncC (pbMemberC (GF := GF)) c = memberEnc c := rfl
@[simp] theorem pbMemberC_ty : (pbMemberC (GF := GF)).data.ty = etcdserverpb.Member.ty := rfl
@[simp] theorem pbMemberC_roC : (pbMemberC (GF := GF)).data.roC = memberRoC := rfl
@[simp] theorem pbMemberC_size : (pbMemberC (GF := GF)).data.size = memberSize := rfl
@[simp] theorem pbMemberC_decC (l : Loc) (c : MemberC) :
    (pbMemberC (GF := GF)).data.decC l c = memberOwnC l c := rfl
@[simp] theorem pbMemberC_blank (l : Loc) :
    (pbMemberC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.Member)) := rfl
theorem pbMemberC_marshals (c : MemberC) :
    (pbMemberC (GF := GF)).data.marshals ((pbMemberC (GF := GF)).data.modelOf c) ↔
      memberStrValid c := .rfl
theorem pbMemberC_ufValid (c : MemberC) :
    (pbMemberC (GF := GF)).data.ufValid c ↔ ufWire memberSchema c.uf := by
  simp [PbModelC.ufValid, pbMemberC, pbMemberM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `Member`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its elements' and unknown fields' slices (a literal's unknown fields are nil: `ownSlice_nil`), any
size cache; the unknown fields valid (`[]` always is). -/
theorem memberOwnC_intro (l : Loc) (v : etcdserverpb.Member) (d1 d2 du : DFrac)
    (peerURLs clientURLs : List (List w8)) (uf : List w8) (hu : ufWire memberSchema uf) :
    l ↦ v ∗ v.PeerURLs' ↦*{d1} peerURLs ∗ v.ClientURLs' ↦*{d2} clientURLs ∗ v.unknownFields' ↦*{du} uf ⊢
      memberOwnC (GF := GF) l ⟨v.ID', v.Name', peerURLs, clientURLs, v.IsLearner', uf⟩ := by
  iintro ⟨Hl, HB1, HB2, Hu⟩
  unfold memberOwnC memberOwnAt memberOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [HB1 HB2 Hu]
  · isplitl [HB1]
    · iexists d1; iexact HB1
    isplitl [HB2]
    · iexists d2; iexact HB2
    isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, rfl, rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem memberOwnC_any (l : Loc) (c : MemberC) : memberOwnC (GF := GF) l c ⊢ memberAny l := by
  unfold memberOwnC memberOwnAt memberAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem memberOwnC_uf (l : Loc) (c : MemberC) :
    memberOwnC (GF := GF) l c ⊢ ⌜ufWire memberSchema c.uf⌝ := by
  unfold memberOwnC memberOwnAt memberOwnV
  iintro ⟨%sc, %v, -, ⟨-, -, -, %H⟩, -⟩
  ipureintro; exact H.2.2.2

open Iris.ProofMode in
theorem memberOwnAt_ownC (l : Loc) (c : MemberC) (sc : w32) :
    memberOwnAt (GF := GF) l c sc ⊢ memberOwnC l c := by
  unfold memberOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*Member` at `l` holding `c` while it is decoded**, owned whole (the elements and the unknown
fields with their capacities, so that they can be appended to). -/
def memberDecSt (l : Loc) (c : MemberC) : IProp GF :=
  iprop(∃ v : etcdserverpb.Member,
    l ↦ v ∗ ⌜v.ID' = c.id ∧ v.Name' = c.name ∧ v.IsLearner' = c.isLearner⌝ ∗
    v.PeerURLs' ↦* c.peerURLs ∗ ownSliceCap GoString v.PeerURLs' (DFrac.own 1) ∗
    v.ClientURLs' ↦* c.clientURLs ∗ ownSliceCap GoString v.ClientURLs' (DFrac.own 1) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem memberDecSt_own (l : Loc) (c : MemberC) (hu : ufWire memberSchema c.uf) :
    memberDecSt (GF := GF) l c ⊢ memberOwnC l c := by
  unfold memberDecSt memberOwnC memberOwnAt memberOwnV
  iintro ⟨%v, Hl, %Hs, HB1, -, HB2, -, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [HB1]
    · iexists (DFrac.own 1); iexact HB1
    isplitl [HB2]
    · iexists (DFrac.own 1); iexact HB2
    isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs.1, Hs.2.1, Hs.2.2, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem memberDecSt_any (l : Loc) (c : MemberC) : memberDecSt (GF := GF) l c ⊢ memberAny l := by
  unfold memberDecSt memberAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-! ### A `Member` element (as `PbLeaseLeasesResponse.lean`'s `leaseStatusFz`: the elements of the Cluster responses' repeated `Member` fields) -/

/-- **A `Member`'s frozen fields and unknown fields** (its frozen object without the hidden-field
invariant: timeless, what the parent's carrier holds). -/
def memberFz (p : Loc) (k : MemberC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ memberCells p k ∗
    ∃ us : GoSlice, p.[etcdserverpb.Member, go!"unknownFields"] ↦□ us ∗ us ↦*□ k.uf)

open Iris.ProofMode in
theorem memberRoC_fz (p : Loc) (k : MemberC) : memberRoC (GF := GF) p k ⊢ memberFz p k := by
  unfold memberRoC memberFz pbMsg
  iintro ⟨%Hp, #Hc, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩
  isplitr
  · ipureintro; exact Hp
  isplitr
  · iexact Hc
  iexists us
  isplitr
  · iexact HU
  iexact HUs

open Iris.ProofMode in
/-- **A decoded `Member`, frozen** (its unknown fields valid). -/
theorem memberDecSt_freeze (l : Loc) (c : MemberC) (hu : ufWire memberSchema c.uf) (E : CoPset) :
    memberDecSt (GF := GF) l c ⊢ |={E}=> memberRoC l c := by
  unfold memberDecSt memberRoC memberCells memberFields
  iintro ⟨%v, Hl, %Hv, HB1, -, HB2, -, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, a1, a2, peers, clients, a5, us, sc⟩
  simp only at Hv ⊢
  obtain ⟨h1, h2, h5⟩ := Hv
  subst h1 h2 h5
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ID with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Name with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ PeerURLs with #H3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ClientURLs with #H4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ IsLearner with #H5
  imod ownSlice_persist _ _ _ $$ HB1 with #HB1
  imod ownSlice_persist _ _ _ $$ HB2 with #HB2
  imod pbMsg_alloc etcdserverpb.Member l st sc us c.uf E
    (by show ufWire (pbSchemaOf etcdserverpb.Member.ty) c.uf
        rw [pbSchemaOf_member]; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists peers, clients
    iframe H1 H2 H3 H4 H5 HB1 HB2
  isplitr
  · iexact Hpb
  ipureintro; exact hu

/-! ### Lists of `Member`s (as `LeaseLeasesResponse`'s lists of `LeaseStatus`es) -/

instance memberFz_persistent (p : Loc) (k : MemberC) : Persistent (memberFz (GF := GF) p k) := by
  unfold memberFz; infer_instance

instance memberFz_timeless (p : Loc) (k : MemberC) : Timeless (memberFz (GF := GF) p k) := by
  unfold memberFz memberCells memberFields; infer_instance

open Iris.ProofMode in
theorem memberFz_agree (p : Loc) (k1 k2 : MemberC) : memberFz (GF := GF) p k1 ⊢ memberFz p k2 -∗ ⌜k1 = k2⌝ := by
  unfold memberFz
  iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
  ihave %Ha := memberCells_agree _ k1 k2 $$ H1 H2
  ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
  subst hu
  ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
  ipureintro
  obtain ⟨a1, a2, a3, a4, a5⟩ := Ha
  rcases k1 with ⟨_, _, _, _, _, _⟩
  rcases k2 with ⟨_, _, _, _, _, _⟩
  simp_all

open Iris.ProofMode in
/-- Two frozen element lists at the same pointers agree. -/
theorem membersFz_agree (ps : List Loc) : ∀ ks1 ks2 : List MemberC,
    ([∗list] p;k ∈ ps;ks1, memberFz (GF := GF) p k) ⊢ ([∗list] p;k ∈ ps;ks2, memberFz p k) -∗ ⌜ks1 = ks2⌝ := by
  induction ps with
  | nil =>
    intro ks1 ks2
    iintro H1 H2
    ihave %h1 := BigSepL2.bigSepL2_nil_inv_left $$ H1
    ihave %h2 := BigSepL2.bigSepL2_nil_inv_left $$ H2
    ipureintro; rw [h1, h2]
  | cons p ps ih =>
    intro ks1 ks2
    iintro H1 H2
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H1 with ⟨%k1, %ks1', %e1, H1, H1s⟩
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H2 with ⟨%k2, %ks2', %e2, H2, H2s⟩
    ihave %a := memberFz_agree p k1 k2 $$ H1 H2
    ihave %b := ih ks1' ks2' $$ H1s H2s
    ipureintro; subst e1 e2 a b; rfl

open Iris.ProofMode in
/-- Frozen elements give their frozen fields. -/
theorem membersRoC_fz (ps : List Loc) (ks : List MemberC) :
    ([∗list] p;k ∈ ps;ks, memberRoC (GF := GF) p k) ⊢ [∗list] p;k ∈ ps;ks, memberFz p k := by
  apply BigSepL2.bigSepL2_mono
  intro _ p k _ _
  exact memberRoC_fz p k

open Iris.ProofMode in
/-- Frozen elements' unknown fields are valid. -/
theorem membersRoC_valid (ps : List Loc) : ∀ ks : List MemberC,
    ([∗list] p;k ∈ ps;ks, memberRoC (GF := GF) p k) ⊢ ⌜∀ k ∈ ks, ufWire memberSchema k.uf⌝ := by
  induction ps with
  | nil =>
    intro ks
    iintro H
    ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H
    ipureintro; subst h; intro k hk; cases hk
  | cons p ps ih =>
    intro ks
    iintro H
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%k, %ks', %e, H1, Hs⟩
    ihave %a := ih ks' $$ Hs
    iunfold memberRoC at H1
    icases H1 with ⟨-, -, -, %Hu⟩
    ipureintro; subst e
    intro k' hk'
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact Hu
    · exact a k' hk'

open Iris.ProofMode in
/-- **Decoded elements frozen** (an update, as `memberDecSt_freeze`). -/
theorem membersDec_freeze (ps : List Loc) (E : CoPset) : ∀ ks : List MemberC, (∀ k ∈ ks, ufWire memberSchema k.uf) →
    ([∗list] p;k ∈ ps;ks, memberDecSt (GF := GF) p k) ⊢ |={E}=> [∗list] p;k ∈ ps;ks, memberRoC p k := by
  induction ps with
  | nil =>
    intro ks _
    iintro H
    ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H
    subst h
    imodintro
    iapply BigSepL2.bigSepL2_nil.2; itrivial
  | cons p ps ih =>
    intro ks hu
    iintro H
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%k, %ks', %e, H1, Hs⟩
    subst e
    imod (memberDecSt_freeze p k (hu k (List.mem_cons_self ..)) E) $$ H1 with H1
    imod (ih ks' (fun k' hk' => hu k' (List.mem_cons_of_mem _ hk'))) $$ Hs with Hs
    imodintro
    iapply BigSepL2.bigSepL2_cons.2
    iframe

open Iris.ProofMode in
/-- The collected witnesses, one element more. -/
theorem memberFresh_acc_step (ps : List Loc) (ks : List MemberC) (j : Nat) (p : Loc) (k : MemberC) (P : Prop)
    (hp : ps[j]? = some p) (hk : ks[j]? = some k) (hP : P → memberSize k < 2 ^ 63) :
    (⌜P⌝ -∗ [∗list] q;e ∈ ps.take j;ks.take j, memberFresh (GF := GF) q e) -∗
      (⌜P⌝ -∗ memberFresh p k) -∗
      (⌜P⌝ -∗ [∗list] q;e ∈ ps.take (j + 1);ks.take (j + 1), memberFresh q e) := by
  iintro Hacc Hel %h
  ihave A := Hacc $$ %h
  ihave B := Hel $$ %h
  rw [List.take_add_one, List.take_add_one, hp, hk]
  simp only [Option.toList_some]
  iapply BigSepL2.bigSepL2_snoc.2
  iframe

/-! ### An optional `Member` (`MemberAddResponse`'s `member`, as `PbPutResponse.lean`'s `optKv`) -/

/-- A frozen `Member` at `p`, or nil. -/
def optMember (p : Loc) : Option MemberC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some m => memberRoC p m

instance optMember_persistent (p : Loc) (o : Option MemberC) : Persistent (optMember (GF := GF) p o) := by
  cases o <;> unfold optMember <;> infer_instance

def optMemberFz (p : Loc) : Option MemberC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some m => memberFz p m

instance optMemberFz_persistent (p : Loc) (o : Option MemberC) : Persistent (optMemberFz (GF := GF) p o) := by
  cases o <;> unfold optMemberFz <;> try unfold memberFz
  all_goals infer_instance

instance optMemberFz_timeless (p : Loc) (o : Option MemberC) : Timeless (optMemberFz (GF := GF) p o) := by
  cases o <;> unfold optMemberFz <;> try unfold memberFz memberCells memberFields
  all_goals infer_instance

open Iris.ProofMode in
theorem optMember_fz (p : Loc) (o : Option MemberC) : optMember (GF := GF) p o ⊢ optMemberFz p o := by
  cases o <;> simp only [optMember, optMemberFz]
  · iintro H; iexact H
  · iintro H; iapply memberRoC_fz; iexact H

open Iris.ProofMode in
theorem optMemberFz_agree (p : Loc) (o1 o2 : Option MemberC) :
    optMemberFz (GF := GF) p o1 ⊢ optMemberFz p o2 -∗ ⌜o1 = o2⌝ := by
  cases o1 <;> cases o2 <;> unfold optMemberFz
  · iintro _ _; ipureintro; rfl
  · unfold memberFz; iintro %h ⟨%h', -⟩; exact absurd h h'
  · unfold memberFz; iintro ⟨%h', -⟩ %h; exact absurd h h'
  · rename_i c1 c2
    iintro H1 H2
    ihave %h := memberFz_agree p c1 c2 $$ H1 H2
    ipureintro; rw [h]

/-- A `Member` being decoded at `p`, or nil. -/
def optMemberDec (p : Loc) : Option MemberC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some m => memberDecSt p m

/-- The store of an optional `Member` (`Store.lean`). -/
def optMemberTree : Option MemberC → VTree
  | none => .leaf #(null : Loc)
  | some m => .ptr etcdserverpb.Member.ty (memberTree m)

end defs2

end EtcdPb
end EtcdGrove
end Perennial
