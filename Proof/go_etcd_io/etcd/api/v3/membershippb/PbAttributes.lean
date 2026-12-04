/-
**`membershippb.Attributes` as a protobuf message type at its wire content** (#37 IRR step 1, 2026-12-04;
`etcdserverpb.Member`'s files (`PbMember.lean`) without `ID`, the second string slice and `IsLearner`): its frozen,
owned and decoded objects, its `PbModelC` data (its model its content), encoder and `PbTypeC` instance `pbAttrsC`,
and its owned predicates `pbAttrsO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbAttrsC` and `PbOwnedOk pbAttrsC pbAttrsO` are proved (`PbAttributesCodecOk.lean`). A content
**marshals** iff its strings are valid UTF-8 (`attrsStrValid`: `Name` and every element of `ClientUrls`). Frozen,
owned and decoded objects as `Member`'s, the string beside the slice; its frozen fields `attrsFz` and the optional
field's predicates (`optAttributes*`) for `ClusterMemberAttrSetRequest`'s `member_attributes`.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbAttributesWire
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

instance [GooseExts] [GoGlobalContext] : PbGoType membershippb.Attributes :=
  ⟨membershippb.Attributes.ty⟩

theorem pbSchemaOf_attrs [GooseExts] [GoGlobalContext] :
    pbSchemaOf membershippb.Attributes.ty = [] := by
  unfold pbSchemaOf membershippb.Attributes.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-- **A `*Attributes`'s visible fields at `dq`**: the string `c`'s, the `ClientUrls` slice `s1`. -/
def attrsFields (l : Loc) (dq : DFrac) (s1 : GoSlice) (c : AttrsC) : IProp GF :=
  iprop(l.[membershippb.Attributes, go!"Name"] ↦{dq} c.name ∗
    l.[membershippb.Attributes, go!"ClientUrls"] ↦{dq} s1)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def attrsCells (l : Loc) (c : AttrsC) : IProp GF :=
  iprop(∃ s1 : GoSlice, attrsFields l DFrac.discard s1 c ∗ s1 ↦*□ c.clientUrls)

instance attrsFields_persistent (l : Loc) (s1 : GoSlice) (c : AttrsC) :
    Persistent (attrsFields (GF := GF) l DFrac.discard s1 c) := by
  unfold attrsFields; infer_instance

instance attrsCells_persistent (l : Loc) (c : AttrsC) : Persistent (attrsCells (GF := GF) l c) := by
  unfold attrsCells; infer_instance

instance attrsCells_timeless (l : Loc) (c : AttrsC) : Timeless (attrsCells (GF := GF) l c) := by
  unfold attrsCells attrsFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem attrsCells_agree (l : Loc) (c1 c2 : AttrsC) :
    attrsCells (GF := GF) l c1 ⊢ attrsCells l c2 -∗
      ⌜c1.name = c2.name ∧ c1.clientUrls = c2.clientUrls⌝ := by
  unfold attrsCells attrsFields
  iintro ⟨%s1, ⟨HF2, HF3⟩, HB1⟩ ⟨%s1', ⟨HF2', HF3'⟩, HB1'⟩
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HF3 HF3'
  subst h3
  ihave %e1 := ownSlice_agree _ _ _ _ _ $$ HB1 HB1'
  ipureintro; exact ⟨h2, e1⟩

theorem attrsSize_congr (c1 c2 : AttrsC)
    (h : c1.name = c2.name ∧ c1.clientUrls = c2.clientUrls) (hu : c1.uf = c2.uf) :
    attrsSize c1 = attrsSize c2 := by
  obtain ⟨h2, h3⟩ := h
  unfold attrsSize
  rw [h2, h3, hu]

end defs

open Iris.ProofMode in
/-- **`Attributes`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_attrs [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF membershippb.Attributes where
  cells l uf n := iprop(∃ c : AttrsC, attrsCells l c ∗ ⌜c.uf = uf ∧ attrsSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := attrsCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact attrsSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_attrs [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) membershippb.Attributes l uf n =
      iprop(∃ c : AttrsC, attrsCells l c ∗ ⌜c.uf = uf ∧ attrsSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*Attributes` holding exactly `c`** (see the file header). -/
def attrsRoC (l : Loc) (c : AttrsC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ attrsCells l c ∗ pbMsg membershippb.Attributes l c.uf ∗
    ⌜ufWire attrsSchema c.uf⌝)

instance attrsRoC_persistent (l : Loc) (c : AttrsC) : Persistent (attrsRoC (GF := GF) l c) := by
  unfold attrsRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbAttrsC`'s `PbCodecOk` witness). -/
def attrsFresh (l : Loc) (c : AttrsC) : IProp GF :=
  pbFresh membershippb.Attributes l c.uf (attrsSize c)

instance attrsFresh_persistent (l : Loc) (c : AttrsC) : Persistent (attrsFresh (GF := GF) l c) := by
  unfold attrsFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `Attributes`'s visible fields are its carrier at its size. -/
theorem attrsRoC_cells (l : Loc) (c : AttrsC) :
    attrsRoC (GF := GF) l c ⊢ pbCells membershippb.Attributes l c.uf (attrsSize c) := by
  rw [pbCells_attrs]
  unfold attrsRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the elements and the unknown fields' bytes at some fractions, the unknown
fields valid. -/
def attrsOwnV (v : membershippb.Attributes) (c : AttrsC) : IProp GF :=
  iprop((∃ d, v.ClientUrls' ↦*{d} c.clientUrls) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Name' = c.name ∧ ufWire attrsSchema c.uf⌝)

/-- **An owned `*Attributes` holding `c`, its size cache `sc`.** -/
def attrsOwnAt (l : Loc) (c : AttrsC) (sc : w32) : IProp GF :=
  iprop(∃ v : membershippb.Attributes, l ↦ v ∗ attrsOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*Attributes` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def attrsOwnC (l : Loc) (c : AttrsC) : IProp GF := iprop(∃ sc, attrsOwnAt l c sc)

/-- Any owned `*Attributes` (`PbOwned`'s `anyC`). -/
def attrsAny (l : Loc) : IProp GF := iprop(∃ v : membershippb.Attributes, l ↦ v)

/-- **The store of a `Attributes`** (`Store.lean`): the elements a fresh slice, `nil` if none. The unknown
fields are not stored (a program's literal cannot set them). -/
def attrsTree (m : AttrsC) : VTree :=
  .strct membershippb.Attributes.ty
    [(go!"Name", go.string), (go!"ClientUrls", go.GoType.SliceType go.string)]
    [.leaf #m.name, bytesTree go.string m.clientUrls]

open Iris.ProofMode in
/-- **`Attributes` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAttrsM : PbModelC GF where
  ty := membershippb.Attributes.ty
  M := AttrsC
  ro l m := iprop(∃ c, attrsRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := attrsStrValid m
  wire m bs := attrsDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val membershippb.Attributes))
  dec l m := iprop(∃ c, attrsOwnC l c ∗ ⌜id c = m⌝)
  C := AttrsC
  roC := attrsRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(attrsSchema, c.uf)]
  size := attrsSize
  tree := attrsTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold attrsRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := attrsOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`Attributes`'s encoder**: `attrsEnc`, whose `enc_ok` is the round trip with `attrsEnc_length` (a
theorem: no axiom). -/
def pbAttrsC : PbTypeC GF where
  data := pbAttrsM
  encd := { enc := attrsEnc
            enc_ok := fun c hm hu hs => by
              have hl := attrsEnc_length c
              have hs' : attrsSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show attrsDecodeC (attrsEnc c) = some c
              exact attrsDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`Attributes`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAttrsO : PbOwned (pbAttrsC (GF := GF)) where
  ownC := attrsOwnC
  ownCFresh l c := attrsOwnAt l c (cacheStore (attrsSize c))
  anyC := attrsAny

@[simp] theorem pbEncC_pbAttrsC (c : AttrsC) : pbEncC (pbAttrsC (GF := GF)) c = attrsEnc c := rfl
@[simp] theorem pbAttrsC_ty : (pbAttrsC (GF := GF)).data.ty = membershippb.Attributes.ty := rfl
@[simp] theorem pbAttrsC_roC : (pbAttrsC (GF := GF)).data.roC = attrsRoC := rfl
@[simp] theorem pbAttrsC_size : (pbAttrsC (GF := GF)).data.size = attrsSize := rfl
@[simp] theorem pbAttrsC_decC (l : Loc) (c : AttrsC) :
    (pbAttrsC (GF := GF)).data.decC l c = attrsOwnC l c := rfl
@[simp] theorem pbAttrsC_blank (l : Loc) :
    (pbAttrsC (GF := GF)).data.blank l = iprop(l ↦ (zero_val membershippb.Attributes)) := rfl
theorem pbAttrsC_marshals (c : AttrsC) :
    (pbAttrsC (GF := GF)).data.marshals ((pbAttrsC (GF := GF)).data.modelOf c) ↔
      attrsStrValid c := .rfl
theorem pbAttrsC_ufValid (c : AttrsC) :
    (pbAttrsC (GF := GF)).data.ufValid c ↔ ufWire attrsSchema c.uf := by
  simp [PbModelC.ufValid, pbAttrsC, pbAttrsM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `Attributes`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its elements' and unknown fields' slices (a literal's unknown fields are nil: `ownSlice_nil`), any
size cache; the unknown fields valid (`[]` always is). -/
theorem attrsOwnC_intro (l : Loc) (v : membershippb.Attributes) (d1 du : DFrac)
    (clientUrls : List (List w8)) (uf : List w8) (hu : ufWire attrsSchema uf) :
    l ↦ v ∗ v.ClientUrls' ↦*{d1} clientUrls ∗ v.unknownFields' ↦*{du} uf ⊢
      attrsOwnC (GF := GF) l ⟨v.Name', clientUrls, uf⟩ := by
  iintro ⟨Hl, HB1, Hu⟩
  unfold attrsOwnC attrsOwnAt attrsOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [HB1 Hu]
  · isplitl [HB1]
    · iexists d1; iexact HB1
    isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem attrsOwnC_any (l : Loc) (c : AttrsC) : attrsOwnC (GF := GF) l c ⊢ attrsAny l := by
  unfold attrsOwnC attrsOwnAt attrsAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem attrsOwnC_uf (l : Loc) (c : AttrsC) :
    attrsOwnC (GF := GF) l c ⊢ ⌜ufWire attrsSchema c.uf⌝ := by
  unfold attrsOwnC attrsOwnAt attrsOwnV
  iintro ⟨%sc, %v, -, ⟨-, -, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem attrsOwnAt_ownC (l : Loc) (c : AttrsC) (sc : w32) :
    attrsOwnAt (GF := GF) l c sc ⊢ attrsOwnC l c := by
  unfold attrsOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*Attributes` at `l` holding `c` while it is decoded**, owned whole (the elements and the unknown
fields with their capacities, so that they can be appended to). -/
def attrsDecSt (l : Loc) (c : AttrsC) : IProp GF :=
  iprop(∃ v : membershippb.Attributes,
    l ↦ v ∗ ⌜v.Name' = c.name⌝ ∗
    v.ClientUrls' ↦* c.clientUrls ∗ ownSliceCap GoString v.ClientUrls' (DFrac.own 1) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem attrsDecSt_own (l : Loc) (c : AttrsC) (hu : ufWire attrsSchema c.uf) :
    attrsDecSt (GF := GF) l c ⊢ attrsOwnC l c := by
  unfold attrsDecSt attrsOwnC attrsOwnAt attrsOwnV
  iintro ⟨%v, Hl, %Hs, HB1, -, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [HB1]
    · iexists (DFrac.own 1); iexact HB1
    isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem attrsDecSt_any (l : Loc) (c : AttrsC) : attrsDecSt (GF := GF) l c ⊢ attrsAny l := by
  unfold attrsDecSt attrsAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-! ### A `Attributes` element (as `PbLeaseLeasesResponse.lean`'s `leaseStatusFz`: what `ClusterMemberAttrSetRequest`'s carrier holds) -/

/-- **A `Attributes`'s frozen fields and unknown fields** (its frozen object without the hidden-field
invariant: timeless, what the parent's carrier holds). -/
def attrsFz (p : Loc) (k : AttrsC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ attrsCells p k ∗
    ∃ us : GoSlice, p.[membershippb.Attributes, go!"unknownFields"] ↦□ us ∗ us ↦*□ k.uf)

open Iris.ProofMode in
theorem attrsRoC_fz (p : Loc) (k : AttrsC) : attrsRoC (GF := GF) p k ⊢ attrsFz p k := by
  unfold attrsRoC attrsFz pbMsg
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
/-- **A decoded `Attributes`, frozen** (its unknown fields valid). -/
theorem attrsDecSt_freeze (l : Loc) (c : AttrsC) (hu : ufWire attrsSchema c.uf) (E : CoPset) :
    attrsDecSt (GF := GF) l c ⊢ |={E}=> attrsRoC l c := by
  unfold attrsDecSt attrsRoC attrsCells attrsFields
  iintro ⟨%v, Hl, %Hv, HB1, -, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, a2, clients, us, sc⟩
  simp only at Hv ⊢
  subst Hv
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Name with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ClientUrls with #H3
  imod ownSlice_persist _ _ _ $$ HB1 with #HB1
  imod pbMsg_alloc membershippb.Attributes l st sc us c.uf E
    (by show ufWire (pbSchemaOf membershippb.Attributes.ty) c.uf
        rw [pbSchemaOf_attrs]; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists clients
    iframe H2 H3 HB1
  isplitr
  · iexact Hpb
  ipureintro; exact hu

/-! ### Lists of `Attributes`s (as `LeaseLeasesResponse`'s lists of `LeaseStatus`es) -/

instance attrsFz_persistent (p : Loc) (k : AttrsC) : Persistent (attrsFz (GF := GF) p k) := by
  unfold attrsFz; infer_instance

instance attrsFz_timeless (p : Loc) (k : AttrsC) : Timeless (attrsFz (GF := GF) p k) := by
  unfold attrsFz attrsCells attrsFields; infer_instance

open Iris.ProofMode in
theorem attrsFz_agree (p : Loc) (k1 k2 : AttrsC) : attrsFz (GF := GF) p k1 ⊢ attrsFz p k2 -∗ ⌜k1 = k2⌝ := by
  unfold attrsFz
  iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
  ihave %Ha := attrsCells_agree _ k1 k2 $$ H1 H2
  ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
  subst hu
  ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
  ipureintro
  obtain ⟨a2, a3⟩ := Ha
  rcases k1 with ⟨_, _, _⟩
  rcases k2 with ⟨_, _, _⟩
  simp_all

open Iris.ProofMode in
/-- Two frozen element lists at the same pointers agree. -/
theorem attrssFz_agree (ps : List Loc) : ∀ ks1 ks2 : List AttrsC,
    ([∗list] p;k ∈ ps;ks1, attrsFz (GF := GF) p k) ⊢ ([∗list] p;k ∈ ps;ks2, attrsFz p k) -∗ ⌜ks1 = ks2⌝ := by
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
    ihave %a := attrsFz_agree p k1 k2 $$ H1 H2
    ihave %b := ih ks1' ks2' $$ H1s H2s
    ipureintro; subst e1 e2 a b; rfl

open Iris.ProofMode in
/-- Frozen elements give their frozen fields. -/
theorem attrssRoC_fz (ps : List Loc) (ks : List AttrsC) :
    ([∗list] p;k ∈ ps;ks, attrsRoC (GF := GF) p k) ⊢ [∗list] p;k ∈ ps;ks, attrsFz p k := by
  apply BigSepL2.bigSepL2_mono
  intro _ p k _ _
  exact attrsRoC_fz p k

open Iris.ProofMode in
/-- Frozen elements' unknown fields are valid. -/
theorem attrssRoC_valid (ps : List Loc) : ∀ ks : List AttrsC,
    ([∗list] p;k ∈ ps;ks, attrsRoC (GF := GF) p k) ⊢ ⌜∀ k ∈ ks, ufWire attrsSchema k.uf⌝ := by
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
    iunfold attrsRoC at H1
    icases H1 with ⟨-, -, -, %Hu⟩
    ipureintro; subst e
    intro k' hk'
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact Hu
    · exact a k' hk'

open Iris.ProofMode in
/-- **Decoded elements frozen** (an update, as `attrsDecSt_freeze`). -/
theorem attrssDec_freeze (ps : List Loc) (E : CoPset) : ∀ ks : List AttrsC, (∀ k ∈ ks, ufWire attrsSchema k.uf) →
    ([∗list] p;k ∈ ps;ks, attrsDecSt (GF := GF) p k) ⊢ |={E}=> [∗list] p;k ∈ ps;ks, attrsRoC p k := by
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
    imod (attrsDecSt_freeze p k (hu k (List.mem_cons_self ..)) E) $$ H1 with H1
    imod (ih ks' (fun k' hk' => hu k' (List.mem_cons_of_mem _ hk'))) $$ Hs with Hs
    imodintro
    iapply BigSepL2.bigSepL2_cons.2
    iframe

open Iris.ProofMode in
/-- The collected witnesses, one element more. -/
theorem attrsFresh_acc_step (ps : List Loc) (ks : List AttrsC) (j : Nat) (p : Loc) (k : AttrsC) (P : Prop)
    (hp : ps[j]? = some p) (hk : ks[j]? = some k) (hP : P → attrsSize k < 2 ^ 63) :
    (⌜P⌝ -∗ [∗list] q;e ∈ ps.take j;ks.take j, attrsFresh (GF := GF) q e) -∗
      (⌜P⌝ -∗ attrsFresh p k) -∗
      (⌜P⌝ -∗ [∗list] q;e ∈ ps.take (j + 1);ks.take (j + 1), attrsFresh q e) := by
  iintro Hacc Hel %h
  ihave A := Hacc $$ %h
  ihave B := Hel $$ %h
  rw [List.take_add_one, List.take_add_one, hp, hk]
  simp only [Option.toList_some]
  iapply BigSepL2.bigSepL2_snoc.2
  iframe

/-! ### An optional `Attributes` (`ClusterMemberAttrSetRequest`'s `member_attributes`, as `PbPutResponse.lean`'s `optKv`) -/

/-- A frozen `Attributes` at `p`, or nil. -/
def optAttributes (p : Loc) : Option AttrsC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some m => attrsRoC p m

instance optAttributes_persistent (p : Loc) (o : Option AttrsC) : Persistent (optAttributes (GF := GF) p o) := by
  cases o <;> unfold optAttributes <;> infer_instance

def optAttributesFz (p : Loc) : Option AttrsC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some m => attrsFz p m

instance optAttributesFz_persistent (p : Loc) (o : Option AttrsC) : Persistent (optAttributesFz (GF := GF) p o) := by
  cases o <;> unfold optAttributesFz <;> try unfold attrsFz
  all_goals infer_instance

instance optAttributesFz_timeless (p : Loc) (o : Option AttrsC) : Timeless (optAttributesFz (GF := GF) p o) := by
  cases o <;> unfold optAttributesFz <;> try unfold attrsFz attrsCells attrsFields
  all_goals infer_instance

open Iris.ProofMode in
theorem optAttributes_fz (p : Loc) (o : Option AttrsC) : optAttributes (GF := GF) p o ⊢ optAttributesFz p o := by
  cases o <;> simp only [optAttributes, optAttributesFz]
  · iintro H; iexact H
  · iintro H; iapply attrsRoC_fz; iexact H

open Iris.ProofMode in
theorem optAttributesFz_agree (p : Loc) (o1 o2 : Option AttrsC) :
    optAttributesFz (GF := GF) p o1 ⊢ optAttributesFz p o2 -∗ ⌜o1 = o2⌝ := by
  cases o1 <;> cases o2 <;> unfold optAttributesFz
  · iintro _ _; ipureintro; rfl
  · unfold attrsFz; iintro %h ⟨%h', -⟩; exact absurd h h'
  · unfold attrsFz; iintro ⟨%h', -⟩ %h; exact absurd h h'
  · rename_i c1 c2
    iintro H1 H2
    ihave %h := attrsFz_agree p c1 c2 $$ H1 H2
    ipureintro; rw [h]

/-- A `Attributes` being decoded at `p`, or nil. -/
def optAttributesDec (p : Loc) : Option AttrsC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some m => attrsDecSt p m

/-- The store of an optional `Attributes` (`Store.lean`). -/
def optAttributesTree : Option AttrsC → VTree
  | none => .leaf #(null : Loc)
  | some m => .ptr membershippb.Attributes.ty (attrsTree m)

end defs2

end EtcdPb
end EtcdGrove
end Perennial
