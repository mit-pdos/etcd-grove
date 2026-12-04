/-
**`etcdserverpb.AuthRoleRevokePermissionRequest` as a protobuf message type at its wire content** (#37 S4.3 batch H, 2026-12-04; by the
S4.1 recipe: `authpb.Permission`'s files (`PbPermission.lean`) with its enum a proto3 `string`, whose content
**marshals** iff valid UTF-8, as `AuthRoleAddRequest`'s): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbAuthRoleRevokePermissionReqC`, and its owned predicates `pbAuthRoleRevokePermissionReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbAuthRoleRevokePermissionReqC` and `PbOwnedOk pbAuthRoleRevokePermissionReqC pbAuthRoleRevokePermissionReqO` are proved (`PbAuthRoleRevokePermissionRequestCodecOk.lean`).

- **Frozen** (`authRoleRevokePermissionReqRoC l c`): the visible fields `↦□` (`authRoleRevokePermissionReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `authRoleRevokePermissionReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`authRoleRevokePermissionReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`authRoleRevokePermissionReqOwnC_intro`).
- **Decoded** (`authRoleRevokePermissionReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `authRoleRevokePermissionReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleRevokePermissionRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthRoleRevokePermissionRequest :=
  ⟨etcdserverpb.AuthRoleRevokePermissionRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*AuthRoleRevokePermissionRequest`'s visible fields at `dq`**, the bytes fields' slices. -/
def authRoleRevokePermissionReqFields (l : Loc) (dq : DFrac) (s2 s3 : GoSlice) (c : AuthRoleRevokePermissionReqC) : IProp GF :=
  iprop(l.[etcdserverpb.AuthRoleRevokePermissionRequest, go!"Role"] ↦{dq} c.role ∗
    l.[etcdserverpb.AuthRoleRevokePermissionRequest, go!"Key"] ↦{dq} s2 ∗
    l.[etcdserverpb.AuthRoleRevokePermissionRequest, go!"RangeEnd"] ↦{dq} s3)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def authRoleRevokePermissionReqCells (l : Loc) (c : AuthRoleRevokePermissionReqC) : IProp GF :=
  iprop(∃ s2 s3 : GoSlice, authRoleRevokePermissionReqFields l DFrac.discard s2 s3 c ∗ s2 ↦*□ c.key ∗ s3 ↦*□ c.rangeEnd)

instance authRoleRevokePermissionReqFields_persistent (l : Loc) (s2 s3 : GoSlice) (c : AuthRoleRevokePermissionReqC) :
    Persistent (authRoleRevokePermissionReqFields (GF := GF) l DFrac.discard s2 s3 c) := by
  unfold authRoleRevokePermissionReqFields; infer_instance

instance authRoleRevokePermissionReqCells_persistent (l : Loc) (c : AuthRoleRevokePermissionReqC) : Persistent (authRoleRevokePermissionReqCells (GF := GF) l c) := by
  unfold authRoleRevokePermissionReqCells; infer_instance

instance authRoleRevokePermissionReqCells_timeless (l : Loc) (c : AuthRoleRevokePermissionReqC) : Timeless (authRoleRevokePermissionReqCells (GF := GF) l c) := by
  unfold authRoleRevokePermissionReqCells authRoleRevokePermissionReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem authRoleRevokePermissionReqCells_agree (l : Loc) (c1 c2 : AuthRoleRevokePermissionReqC) :
    authRoleRevokePermissionReqCells (GF := GF) l c1 ⊢ authRoleRevokePermissionReqCells l c2 -∗ ⌜c1.role = c2.role ∧ c1.key = c2.key ∧ c1.rangeEnd = c2.rangeEnd⌝ := by
  unfold authRoleRevokePermissionReqCells authRoleRevokePermissionReqFields
  iintro ⟨%s2, %s3, ⟨HF1, HF2, HF3⟩, HB2, HB3⟩ ⟨%s2', %s3', ⟨HF1', HF2', HF3'⟩, HB2', HB3'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HF3 HF3'
  subst h2 h3
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ HB2 HB2'
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HB3 HB3'
  ipureintro; exact ⟨h1, e2, e3⟩

theorem authRoleRevokePermissionReqSize_congr (c1 c2 : AuthRoleRevokePermissionReqC) (h : c1.role = c2.role ∧ c1.key = c2.key ∧ c1.rangeEnd = c2.rangeEnd) (hu : c1.uf = c2.uf) :
    authRoleRevokePermissionReqSize c1 = authRoleRevokePermissionReqSize c2 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold authRoleRevokePermissionReqSize
  rw [h1, h2, h3, hu]

end defs

open Iris.ProofMode in
/-- **`AuthRoleRevokePermissionRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_authRoleRevokePermissionReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthRoleRevokePermissionRequest where
  cells l uf n := iprop(∃ c : AuthRoleRevokePermissionReqC, authRoleRevokePermissionReqCells l c ∗ ⌜c.uf = uf ∧ authRoleRevokePermissionReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authRoleRevokePermissionReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact authRoleRevokePermissionReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_authRoleRevokePermissionReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthRoleRevokePermissionRequest l uf n =
      iprop(∃ c : AuthRoleRevokePermissionReqC, authRoleRevokePermissionReqCells l c ∗ ⌜c.uf = uf ∧ authRoleRevokePermissionReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthRoleRevokePermissionRequest` holding exactly `c`** (see the file header). -/
def authRoleRevokePermissionReqRoC (l : Loc) (c : AuthRoleRevokePermissionReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authRoleRevokePermissionReqCells l c ∗ pbMsg etcdserverpb.AuthRoleRevokePermissionRequest l c.uf ∗ ⌜ufWire authRoleRevokePermissionReqSchema c.uf⌝)

instance authRoleRevokePermissionReqRoC_persistent (l : Loc) (c : AuthRoleRevokePermissionReqC) : Persistent (authRoleRevokePermissionReqRoC (GF := GF) l c) := by
  unfold authRoleRevokePermissionReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbAuthRoleRevokePermissionReqC`'s `PbCodecOk` witness). -/
def authRoleRevokePermissionReqFresh (l : Loc) (c : AuthRoleRevokePermissionReqC) : IProp GF :=
  pbFresh etcdserverpb.AuthRoleRevokePermissionRequest l c.uf (authRoleRevokePermissionReqSize c)

instance authRoleRevokePermissionReqFresh_persistent (l : Loc) (c : AuthRoleRevokePermissionReqC) : Persistent (authRoleRevokePermissionReqFresh (GF := GF) l c) := by
  unfold authRoleRevokePermissionReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `AuthRoleRevokePermissionRequest`'s visible fields are its carrier at its size. -/
theorem authRoleRevokePermissionReqRoC_cells (l : Loc) (c : AuthRoleRevokePermissionReqC) :
    authRoleRevokePermissionReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthRoleRevokePermissionRequest l c.uf (authRoleRevokePermissionReqSize c) := by
  rw [pbCells_authRoleRevokePermissionReq]
  unfold authRoleRevokePermissionReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def authRoleRevokePermissionReqOwnV (v : etcdserverpb.AuthRoleRevokePermissionRequest) (c : AuthRoleRevokePermissionReqC) : IProp GF :=
  iprop((∃ d, v.Key' ↦*{d} c.key) ∗ (∃ d, v.RangeEnd' ↦*{d} c.rangeEnd) ∗ (∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Role' = c.role ∧ ufWire authRoleRevokePermissionReqSchema c.uf⌝)

/-- **An owned `*AuthRoleRevokePermissionRequest` holding `c`, its size cache `sc`.** -/
def authRoleRevokePermissionReqOwnAt (l : Loc) (c : AuthRoleRevokePermissionReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleRevokePermissionRequest, l ↦ v ∗ authRoleRevokePermissionReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*AuthRoleRevokePermissionRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def authRoleRevokePermissionReqOwnC (l : Loc) (c : AuthRoleRevokePermissionReqC) : IProp GF := iprop(∃ sc, authRoleRevokePermissionReqOwnAt l c sc)

/-- Any owned `*AuthRoleRevokePermissionRequest` (`PbOwned`'s `anyC`). -/
def authRoleRevokePermissionReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthRoleRevokePermissionRequest, l ↦ v)

/-- **The store of a `AuthRoleRevokePermissionRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def authRoleRevokePermissionReqTree (m : AuthRoleRevokePermissionReqC) : VTree :=
  .strct etcdserverpb.AuthRoleRevokePermissionRequest.ty
    [(go!"Role", go.string), (go!"Key", go.GoType.SliceType go.byte), (go!"RangeEnd", go.GoType.SliceType go.byte)]
    [.leaf #m.role, bytesTree go.byte m.key, bytesTree go.byte m.rangeEnd]

open Iris.ProofMode in
/-- **`AuthRoleRevokePermissionRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthRoleRevokePermissionReqM : PbModelC GF where
  ty := etcdserverpb.AuthRoleRevokePermissionRequest.ty
  M := AuthRoleRevokePermissionReqC
  ro l m := iprop(∃ c, authRoleRevokePermissionReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := models_lab.pbcodec.utf8Valid m.role = true
  wire m bs := authRoleRevokePermissionReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthRoleRevokePermissionRequest))
  dec l m := iprop(∃ c, authRoleRevokePermissionReqOwnC l c ∗ ⌜id c = m⌝)
  C := AuthRoleRevokePermissionReqC
  roC := authRoleRevokePermissionReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(authRoleRevokePermissionReqSchema, c.uf)]
  size := authRoleRevokePermissionReqSize
  tree := authRoleRevokePermissionReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold authRoleRevokePermissionReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := authRoleRevokePermissionReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthRoleRevokePermissionRequest`'s encoder**: `authRoleRevokePermissionReqEnc`, whose `enc_ok` is the round trip with `authRoleRevokePermissionReqEnc_length` (a
theorem: no axiom). -/
def pbAuthRoleRevokePermissionReqC : PbTypeC GF where
  data := pbAuthRoleRevokePermissionReqM
  encd := { enc := authRoleRevokePermissionReqEnc
            enc_ok := fun c hm hu hs => by
              have hl := authRoleRevokePermissionReqEnc_length c
              have hs' : authRoleRevokePermissionReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show authRoleRevokePermissionReqDecodeC (authRoleRevokePermissionReqEnc c) = some c
              exact authRoleRevokePermissionReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`AuthRoleRevokePermissionRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthRoleRevokePermissionReqO : PbOwned (pbAuthRoleRevokePermissionReqC (GF := GF)) where
  ownC := authRoleRevokePermissionReqOwnC
  ownCFresh l c := authRoleRevokePermissionReqOwnAt l c (cacheStore (authRoleRevokePermissionReqSize c))
  anyC := authRoleRevokePermissionReqAny

@[simp] theorem pbEncC_pbAuthRoleRevokePermissionReqC (c : AuthRoleRevokePermissionReqC) : pbEncC (pbAuthRoleRevokePermissionReqC (GF := GF)) c = authRoleRevokePermissionReqEnc c := rfl
@[simp] theorem pbAuthRoleRevokePermissionReqC_ty : (pbAuthRoleRevokePermissionReqC (GF := GF)).data.ty = etcdserverpb.AuthRoleRevokePermissionRequest.ty := rfl
@[simp] theorem pbAuthRoleRevokePermissionReqC_roC : (pbAuthRoleRevokePermissionReqC (GF := GF)).data.roC = authRoleRevokePermissionReqRoC := rfl
@[simp] theorem pbAuthRoleRevokePermissionReqC_size : (pbAuthRoleRevokePermissionReqC (GF := GF)).data.size = authRoleRevokePermissionReqSize := rfl
@[simp] theorem pbAuthRoleRevokePermissionReqC_decC (l : Loc) (c : AuthRoleRevokePermissionReqC) :
    (pbAuthRoleRevokePermissionReqC (GF := GF)).data.decC l c = authRoleRevokePermissionReqOwnC l c := rfl
@[simp] theorem pbAuthRoleRevokePermissionReqC_blank (l : Loc) :
    (pbAuthRoleRevokePermissionReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthRoleRevokePermissionRequest)) := rfl
theorem pbAuthRoleRevokePermissionReqC_marshals (c : AuthRoleRevokePermissionReqC) :
    (pbAuthRoleRevokePermissionReqC (GF := GF)).data.marshals ((pbAuthRoleRevokePermissionReqC (GF := GF)).data.modelOf c) ↔
      models_lab.pbcodec.utf8Valid c.role = true := .rfl
theorem pbAuthRoleRevokePermissionReqC_ufValid (c : AuthRoleRevokePermissionReqC) :
    (pbAuthRoleRevokePermissionReqC (GF := GF)).data.ufValid c ↔ ufWire authRoleRevokePermissionReqSchema c.uf := by
  simp [PbModelC.ufValid, pbAuthRoleRevokePermissionReqC, pbAuthRoleRevokePermissionReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `AuthRoleRevokePermissionRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem authRoleRevokePermissionReqOwnC_intro (l : Loc) (v : etcdserverpb.AuthRoleRevokePermissionRequest) (d2 : DFrac) (d3 : DFrac) (du : DFrac)
    (b2 : List w8) (b3 : List w8) (uf : List w8) (hu : ufWire authRoleRevokePermissionReqSchema uf) :
    l ↦ v ∗ v.Key' ↦*{d2} b2 ∗ v.RangeEnd' ↦*{d3} b3 ∗ v.unknownFields' ↦*{du} uf ⊢
      authRoleRevokePermissionReqOwnC (GF := GF) l
        ⟨v.Role', b2, b3, uf⟩ := by
  iintro ⟨Hl, HB2, HB3, Hu⟩
  unfold authRoleRevokePermissionReqOwnC authRoleRevokePermissionReqOwnAt authRoleRevokePermissionReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [HB2 HB3 Hu]
  · isplitl [HB2]
    · iexists d2; iexact HB2
    isplitl [HB3]
    · iexists d3; iexact HB3
    isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem authRoleRevokePermissionReqOwnC_any (l : Loc) (c : AuthRoleRevokePermissionReqC) : authRoleRevokePermissionReqOwnC (GF := GF) l c ⊢ authRoleRevokePermissionReqAny l := by
  unfold authRoleRevokePermissionReqOwnC authRoleRevokePermissionReqOwnAt authRoleRevokePermissionReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem authRoleRevokePermissionReqOwnC_uf (l : Loc) (c : AuthRoleRevokePermissionReqC) :
    authRoleRevokePermissionReqOwnC (GF := GF) l c ⊢ ⌜ufWire authRoleRevokePermissionReqSchema c.uf⌝ := by
  unfold authRoleRevokePermissionReqOwnC authRoleRevokePermissionReqOwnAt authRoleRevokePermissionReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, -, -, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem authRoleRevokePermissionReqOwnAt_ownC (l : Loc) (c : AuthRoleRevokePermissionReqC) (sc : w32) :
    authRoleRevokePermissionReqOwnAt (GF := GF) l c sc ⊢ authRoleRevokePermissionReqOwnC l c := by
  unfold authRoleRevokePermissionReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*AuthRoleRevokePermissionRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def authRoleRevokePermissionReqDecSt (l : Loc) (c : AuthRoleRevokePermissionReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleRevokePermissionRequest,
    l ↦ v ∗ v.Key' ↦* c.key ∗ v.RangeEnd' ↦* c.rangeEnd ∗ ⌜v.Role' = c.role⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem authRoleRevokePermissionReqDecSt_own (l : Loc) (c : AuthRoleRevokePermissionReqC) (hu : ufWire authRoleRevokePermissionReqSchema c.uf) :
    authRoleRevokePermissionReqDecSt (GF := GF) l c ⊢ authRoleRevokePermissionReqOwnC l c := by
  unfold authRoleRevokePermissionReqDecSt authRoleRevokePermissionReqOwnC authRoleRevokePermissionReqOwnAt authRoleRevokePermissionReqOwnV
  iintro ⟨%v, Hl, HB2, HB3, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [HB2]
    · iexists (DFrac.own 1); iexact HB2
    isplitl [HB3]
    · iexists (DFrac.own 1); iexact HB3
    isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem authRoleRevokePermissionReqDecSt_any (l : Loc) (c : AuthRoleRevokePermissionReqC) : authRoleRevokePermissionReqDecSt (GF := GF) l c ⊢ authRoleRevokePermissionReqAny l := by
  unfold authRoleRevokePermissionReqDecSt authRoleRevokePermissionReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
