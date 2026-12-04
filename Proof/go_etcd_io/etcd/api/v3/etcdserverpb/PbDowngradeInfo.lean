/-
**`etcdserverpb.DowngradeInfo` as a protobuf message type at its wire content** (#37 S4.3 batch I, 2026-12-04;
`DowngradeRequest`'s files with its enum the `bool` `enabled`; a content **marshals** iff its string is valid
UTF-8, `downgradeInfoStrOk`): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbDowngradeInfoC`, and its owned predicates `pbDowngradeInfoO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbDowngradeInfoC` and `PbOwnedOk pbDowngradeInfoC pbDowngradeInfoO` are proved (`PbDowngradeInfoCodecOk.lean`).

- **Frozen** (`downgradeInfoRoC l c`): the visible fields `↦□` (`downgradeInfoCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `downgradeInfoSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`downgradeInfoOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any frenableds, its size cache `sc`; a client's literal is one (`downgradeInfoOwnC_intro`).
- **Decoded** (`downgradeInfoDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `downgradeInfoDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeInfoWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeader

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.DowngradeInfo :=
  ⟨etcdserverpb.DowngradeInfo.ty⟩

theorem pbSchemaOf_downgradeInfo [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.DowngradeInfo.ty = [] := by
  unfold pbSchemaOf etcdserverpb.DowngradeInfo.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-- **A `*DowngradeInfo`'s visible fields at `dq`**. -/
def downgradeInfoFields (l : Loc) (dq : DFrac) (c : DowngradeInfoC) : IProp GF :=
  iprop(l.[etcdserverpb.DowngradeInfo, go!"Enabled"] ↦{dq} c.enabled ∗
    l.[etcdserverpb.DowngradeInfo, go!"TargetVersion"] ↦{dq} c.targetVersion)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def downgradeInfoCells (l : Loc) (c : DowngradeInfoC) : IProp GF :=
  downgradeInfoFields l DFrac.discard c

instance downgradeInfoFields_persistent (l : Loc) (c : DowngradeInfoC) :
    Persistent (downgradeInfoFields (GF := GF) l DFrac.discard  c) := by
  unfold downgradeInfoFields; infer_instance

instance downgradeInfoCells_persistent (l : Loc) (c : DowngradeInfoC) : Persistent (downgradeInfoCells (GF := GF) l c) := by
  unfold downgradeInfoCells; infer_instance

instance downgradeInfoCells_timeless (l : Loc) (c : DowngradeInfoC) : Timeless (downgradeInfoCells (GF := GF) l c) := by
  unfold downgradeInfoCells downgradeInfoFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem downgradeInfoCells_agree (l : Loc) (c1 c2 : DowngradeInfoC) :
    downgradeInfoCells (GF := GF) l c1 ⊢ downgradeInfoCells l c2 -∗ ⌜c1.enabled = c2.enabled ∧ c1.targetVersion = c2.targetVersion⌝ := by
  unfold downgradeInfoCells downgradeInfoFields
  iintro ⟨HF1, HF2⟩ ⟨HF1', HF2'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ipureintro; exact ⟨h1, h2⟩

theorem downgradeInfoSize_congr (c1 c2 : DowngradeInfoC) (h : c1.enabled = c2.enabled ∧ c1.targetVersion = c2.targetVersion)
    (hu : c1.uf = c2.uf) :
    downgradeInfoSize c1 = downgradeInfoSize c2 := by
  unfold downgradeInfoSize
  rw [h.1, h.2, hu]

end defs

open Iris.ProofMode in
/-- **`DowngradeInfo`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_downgradeInfo [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.DowngradeInfo where
  cells l uf n := iprop(∃ c : DowngradeInfoC, downgradeInfoCells l c ∗ ⌜c.uf = uf ∧ downgradeInfoSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := downgradeInfoCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact downgradeInfoSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_downgradeInfo [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.DowngradeInfo l uf n =
      iprop(∃ c : DowngradeInfoC, downgradeInfoCells l c ∗ ⌜c.uf = uf ∧ downgradeInfoSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*DowngradeInfo` holding exactly `c`** (see the file header). -/
def downgradeInfoRoC (l : Loc) (c : DowngradeInfoC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ downgradeInfoCells l c ∗ pbMsg etcdserverpb.DowngradeInfo l c.uf ∗ ⌜ufWire downgradeInfoSchema c.uf⌝)

instance downgradeInfoRoC_persistent (l : Loc) (c : DowngradeInfoC) : Persistent (downgradeInfoRoC (GF := GF) l c) := by
  unfold downgradeInfoRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbDowngradeInfoC`'s `PbCodecOk` witness). -/
def downgradeInfoFresh (l : Loc) (c : DowngradeInfoC) : IProp GF :=
  pbFresh etcdserverpb.DowngradeInfo l c.uf (downgradeInfoSize c)

instance downgradeInfoFresh_persistent (l : Loc) (c : DowngradeInfoC) : Persistent (downgradeInfoFresh (GF := GF) l c) := by
  unfold downgradeInfoFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `DowngradeInfo`'s visible fields are its carrier at its size. -/
theorem downgradeInfoRoC_cells (l : Loc) (c : DowngradeInfoC) :
    downgradeInfoRoC (GF := GF) l c ⊢ pbCells etcdserverpb.DowngradeInfo l c.uf (downgradeInfoSize c) := by
  rw [pbCells_downgradeInfo]
  unfold downgradeInfoRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some frenableds, the unknown fields valid. -/
def downgradeInfoOwnV (v : etcdserverpb.DowngradeInfo) (c : DowngradeInfoC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Enabled' = c.enabled ∧ v.TargetVersion' = c.targetVersion ∧ ufWire downgradeInfoSchema c.uf⌝)

/-- **An owned `*DowngradeInfo` holding `c`, its size cache `sc`.** -/
def downgradeInfoOwnAt (l : Loc) (c : DowngradeInfoC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.DowngradeInfo, l ↦ v ∗ downgradeInfoOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*DowngradeInfo` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def downgradeInfoOwnC (l : Loc) (c : DowngradeInfoC) : IProp GF := iprop(∃ sc, downgradeInfoOwnAt l c sc)

/-- Any owned `*DowngradeInfo` (`PbOwned`'s `anyC`). -/
def downgradeInfoAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.DowngradeInfo, l ↦ v)

/-- **The store of a `DowngradeInfo`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def downgradeInfoTree (m : DowngradeInfoC) : VTree :=
  .strct etcdserverpb.DowngradeInfo.ty
    [(go!"Enabled", go.bool), (go!"TargetVersion", go.string)]
    [.leaf #m.enabled, .leaf #m.targetVersion]

open Iris.ProofMode in
/-- **`DowngradeInfo` at its wire content: the data** (no axiom). Its model is its content. -/
def pbDowngradeInfoM : PbModelC GF where
  ty := etcdserverpb.DowngradeInfo.ty
  M := DowngradeInfoC
  ro l m := iprop(∃ c, downgradeInfoRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := downgradeInfoStrOk m
  wire m bs := downgradeInfoDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.DowngradeInfo))
  dec l m := iprop(∃ c, downgradeInfoOwnC l c ∗ ⌜id c = m⌝)
  C := DowngradeInfoC
  roC := downgradeInfoRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(downgradeInfoSchema, c.uf)]
  size := downgradeInfoSize
  tree := downgradeInfoTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold downgradeInfoRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := downgradeInfoOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`DowngradeInfo`'s encoder**: `downgradeInfoEnc`, whose `enc_ok` is the round trip with `downgradeInfoEnc_length` (a
theorem: no axiom). -/
def pbDowngradeInfoC : PbTypeC GF where
  data := pbDowngradeInfoM
  encd := { enc := downgradeInfoEnc
            enc_ok := fun c hm hu hs => by
              have hl := downgradeInfoEnc_length c
              have hs' : downgradeInfoSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show downgradeInfoDecodeC (downgradeInfoEnc c) = some c
              exact downgradeInfoDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`DowngradeInfo`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbDowngradeInfoO : PbOwned (pbDowngradeInfoC (GF := GF)) where
  ownC := downgradeInfoOwnC
  ownCFresh l c := downgradeInfoOwnAt l c (cacheStore (downgradeInfoSize c))
  anyC := downgradeInfoAny

@[simp] theorem pbEncC_pbDowngradeInfoC (c : DowngradeInfoC) : pbEncC (pbDowngradeInfoC (GF := GF)) c = downgradeInfoEnc c := rfl
@[simp] theorem pbDowngradeInfoC_ty : (pbDowngradeInfoC (GF := GF)).data.ty = etcdserverpb.DowngradeInfo.ty := rfl
@[simp] theorem pbDowngradeInfoC_roC : (pbDowngradeInfoC (GF := GF)).data.roC = downgradeInfoRoC := rfl
@[simp] theorem pbDowngradeInfoC_size : (pbDowngradeInfoC (GF := GF)).data.size = downgradeInfoSize := rfl
@[simp] theorem pbDowngradeInfoC_decC (l : Loc) (c : DowngradeInfoC) :
    (pbDowngradeInfoC (GF := GF)).data.decC l c = downgradeInfoOwnC l c := rfl
@[simp] theorem pbDowngradeInfoC_blank (l : Loc) :
    (pbDowngradeInfoC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.DowngradeInfo)) := rfl
theorem pbDowngradeInfoC_marshals (c : DowngradeInfoC) :
    (pbDowngradeInfoC (GF := GF)).data.marshals ((pbDowngradeInfoC (GF := GF)).data.modelOf c) ↔
      downgradeInfoStrOk c := .rfl
theorem pbDowngradeInfoC_ufValid (c : DowngradeInfoC) :
    (pbDowngradeInfoC (GF := GF)).data.ufValid c ↔ ufWire downgradeInfoSchema c.uf := by
  simp [PbModelC.ufValid, pbDowngradeInfoC, pbDowngradeInfoM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `DowngradeInfo`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem downgradeInfoOwnC_intro (l : Loc) (v : etcdserverpb.DowngradeInfo) (du : DFrac)
    (uf : List w8) (hu : ufWire downgradeInfoSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      downgradeInfoOwnC (GF := GF) l
        ⟨v.Enabled', v.TargetVersion', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold downgradeInfoOwnC downgradeInfoOwnAt downgradeInfoOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem downgradeInfoOwnC_any (l : Loc) (c : DowngradeInfoC) : downgradeInfoOwnC (GF := GF) l c ⊢ downgradeInfoAny l := by
  unfold downgradeInfoOwnC downgradeInfoOwnAt downgradeInfoAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem downgradeInfoOwnC_uf (l : Loc) (c : DowngradeInfoC) :
    downgradeInfoOwnC (GF := GF) l c ⊢ ⌜ufWire downgradeInfoSchema c.uf⌝ := by
  unfold downgradeInfoOwnC downgradeInfoOwnAt downgradeInfoOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2.2

open Iris.ProofMode in
theorem downgradeInfoOwnAt_ownC (l : Loc) (c : DowngradeInfoC) (sc : w32) :
    downgradeInfoOwnAt (GF := GF) l c sc ⊢ downgradeInfoOwnC l c := by
  unfold downgradeInfoOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*DowngradeInfo` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def downgradeInfoDecSt (l : Loc) (c : DowngradeInfoC) : IProp GF :=
  iprop(∃ v : etcdserverpb.DowngradeInfo,
    l ↦ v ∗ ⌜v.Enabled' = c.enabled ∧ v.TargetVersion' = c.targetVersion⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem downgradeInfoDecSt_own (l : Loc) (c : DowngradeInfoC) (hu : ufWire downgradeInfoSchema c.uf) :
    downgradeInfoDecSt (GF := GF) l c ⊢ downgradeInfoOwnC l c := by
  unfold downgradeInfoDecSt downgradeInfoOwnC downgradeInfoOwnAt downgradeInfoOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs.1, Hs.2, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem downgradeInfoDecSt_any (l : Loc) (c : DowngradeInfoC) : downgradeInfoDecSt (GF := GF) l c ⊢ downgradeInfoAny l := by
  unfold downgradeInfoDecSt downgradeInfoAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-! ### A `DowngradeInfo` sub-message (`StatusResponse`'s `downgradeInfo`, as `PbMember.lean`'s `Member`) -/

/-- **A `DowngradeInfo`'s frozen fields and unknown fields** (its frozen object without the hidden-field
invariant: timeless, what the parent's carrier holds). -/
def downgradeInfoFz (p : Loc) (k : DowngradeInfoC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ downgradeInfoCells p k ∗
    ∃ us : GoSlice, p.[etcdserverpb.DowngradeInfo, go!"unknownFields"] ↦□ us ∗ us ↦*□ k.uf)

open Iris.ProofMode in
theorem downgradeInfoRoC_fz (p : Loc) (k : DowngradeInfoC) :
    downgradeInfoRoC (GF := GF) p k ⊢ downgradeInfoFz p k := by
  unfold downgradeInfoRoC downgradeInfoFz pbMsg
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
/-- **A decoded `DowngradeInfo`, frozen** (its unknown fields valid). -/
theorem downgradeInfoDecSt_freeze (l : Loc) (c : DowngradeInfoC) (hu : ufWire downgradeInfoSchema c.uf)
    (E : CoPset) :
    downgradeInfoDecSt (GF := GF) l c ⊢ |={E}=> downgradeInfoRoC l c := by
  unfold downgradeInfoDecSt downgradeInfoRoC downgradeInfoCells downgradeInfoFields
  iintro ⟨%v, Hl, %Hv, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, a1, a2, us, sc⟩
  simp only at Hv ⊢
  obtain ⟨h1, h2⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Enabled with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ TargetVersion with #H2
  imod pbMsg_alloc etcdserverpb.DowngradeInfo l st sc us c.uf E
    (by show ufWire (pbSchemaOf etcdserverpb.DowngradeInfo.ty) c.uf
        rw [pbSchemaOf_downgradeInfo]; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iframe H1 H2
  isplitr
  · iexact Hpb
  ipureintro; exact hu

instance downgradeInfoFz_persistent (p : Loc) (k : DowngradeInfoC) :
    Persistent (downgradeInfoFz (GF := GF) p k) := by
  unfold downgradeInfoFz; infer_instance

instance downgradeInfoFz_timeless (p : Loc) (k : DowngradeInfoC) : Timeless (downgradeInfoFz (GF := GF) p k) := by
  unfold downgradeInfoFz downgradeInfoCells downgradeInfoFields; infer_instance

open Iris.ProofMode in
theorem downgradeInfoFz_agree (p : Loc) (k1 k2 : DowngradeInfoC) :
    downgradeInfoFz (GF := GF) p k1 ⊢ downgradeInfoFz p k2 -∗ ⌜k1 = k2⌝ := by
  unfold downgradeInfoFz
  iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
  ihave %Ha := downgradeInfoCells_agree _ k1 k2 $$ H1 H2
  ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
  subst hu
  ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
  ipureintro
  obtain ⟨a1, a2⟩ := Ha
  rcases k1 with ⟨_, _, _⟩
  rcases k2 with ⟨_, _, _⟩
  simp_all

/-- A frozen `DowngradeInfo` at `p`, or nil. -/
def optDowngradeInfo (p : Loc) : Option DowngradeInfoC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some m => downgradeInfoRoC p m

instance optDowngradeInfo_persistent (p : Loc) (o : Option DowngradeInfoC) :
    Persistent (optDowngradeInfo (GF := GF) p o) := by
  cases o <;> unfold optDowngradeInfo <;> infer_instance

def optDowngradeInfoFz (p : Loc) : Option DowngradeInfoC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some m => downgradeInfoFz p m

instance optDowngradeInfoFz_persistent (p : Loc) (o : Option DowngradeInfoC) :
    Persistent (optDowngradeInfoFz (GF := GF) p o) := by
  cases o <;> unfold optDowngradeInfoFz <;> try unfold downgradeInfoFz
  all_goals infer_instance

instance optDowngradeInfoFz_timeless (p : Loc) (o : Option DowngradeInfoC) :
    Timeless (optDowngradeInfoFz (GF := GF) p o) := by
  cases o <;> unfold optDowngradeInfoFz <;> try unfold downgradeInfoFz downgradeInfoCells downgradeInfoFields
  all_goals infer_instance

open Iris.ProofMode in
theorem optDowngradeInfo_fz (p : Loc) (o : Option DowngradeInfoC) :
    optDowngradeInfo (GF := GF) p o ⊢ optDowngradeInfoFz p o := by
  cases o <;> simp only [optDowngradeInfo, optDowngradeInfoFz]
  · iintro H; iexact H
  · iintro H; iapply downgradeInfoRoC_fz; iexact H

open Iris.ProofMode in
theorem optDowngradeInfoFz_agree (p : Loc) (o1 o2 : Option DowngradeInfoC) :
    optDowngradeInfoFz (GF := GF) p o1 ⊢ optDowngradeInfoFz p o2 -∗ ⌜o1 = o2⌝ := by
  cases o1 <;> cases o2 <;> unfold optDowngradeInfoFz
  · iintro _ _; ipureintro; rfl
  · unfold downgradeInfoFz; iintro %h ⟨%h', -⟩; exact absurd h h'
  · unfold downgradeInfoFz; iintro ⟨%h', -⟩ %h; exact absurd h h'
  · rename_i c1 c2
    iintro H1 H2
    ihave %h := downgradeInfoFz_agree p c1 c2 $$ H1 H2
    ipureintro; rw [h]

/-- A `DowngradeInfo` being decoded at `p`, or nil. -/
def optDowngradeInfoDec (p : Loc) : Option DowngradeInfoC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some m => downgradeInfoDecSt p m

/-- The store of an optional `DowngradeInfo` (`Store.lean`). -/
def optDowngradeInfoTree : Option DowngradeInfoC → VTree
  | none => .leaf #(null : Loc)
  | some m => .ptr etcdserverpb.DowngradeInfo.ty (downgradeInfoTree m)

end defs2

end EtcdPb
end EtcdGrove
end Perennial
