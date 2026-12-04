/-
**`etcdserverpb.AuthRoleDeleteRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe: `LeaseStatus`'s files with its `int64` a proto3 `string`, whose content **marshals** iff valid
UTF-8, as `LeaseGrantResponse`'s; batch D): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbAuthRoleDeleteReqC`, and its owned predicates `pbAuthRoleDeleteReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbAuthRoleDeleteReqC` and `PbOwnedOk pbAuthRoleDeleteReqC pbAuthRoleDeleteReqO` are proved (`PbAuthRoleDeleteRequestCodecOk.lean`).

- **Frozen** (`authRoleDeleteReqRoC l c`): the visible fields `↦□` (`authRoleDeleteReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `authRoleDeleteReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`authRoleDeleteReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`authRoleDeleteReqOwnC_intro`).
- **Decoded** (`authRoleDeleteReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `authRoleDeleteReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleDeleteRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthRoleDeleteRequest :=
  ⟨etcdserverpb.AuthRoleDeleteRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*AuthRoleDeleteRequest`'s visible fields at `dq`**. -/
def authRoleDeleteReqFields (l : Loc) (dq : DFrac) (c : AuthRoleDeleteReqC) : IProp GF :=
  iprop(l.[etcdserverpb.AuthRoleDeleteRequest, go!"Role"] ↦{dq} c.role)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def authRoleDeleteReqCells (l : Loc) (c : AuthRoleDeleteReqC) : IProp GF :=
  authRoleDeleteReqFields l DFrac.discard c

instance authRoleDeleteReqFields_persistent (l : Loc) (c : AuthRoleDeleteReqC) :
    Persistent (authRoleDeleteReqFields (GF := GF) l DFrac.discard  c) := by
  unfold authRoleDeleteReqFields; infer_instance

instance authRoleDeleteReqCells_persistent (l : Loc) (c : AuthRoleDeleteReqC) : Persistent (authRoleDeleteReqCells (GF := GF) l c) := by
  unfold authRoleDeleteReqCells; infer_instance

instance authRoleDeleteReqCells_timeless (l : Loc) (c : AuthRoleDeleteReqC) : Timeless (authRoleDeleteReqCells (GF := GF) l c) := by
  unfold authRoleDeleteReqCells authRoleDeleteReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem authRoleDeleteReqCells_agree (l : Loc) (c1 c2 : AuthRoleDeleteReqC) :
    authRoleDeleteReqCells (GF := GF) l c1 ⊢ authRoleDeleteReqCells l c2 -∗ ⌜c1.role = c2.role⌝ := by
  unfold authRoleDeleteReqCells authRoleDeleteReqFields
  iintro HF1 HF1'
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ipureintro; exact h1

theorem authRoleDeleteReqSize_congr (c1 c2 : AuthRoleDeleteReqC) (h : c1.role = c2.role) (hu : c1.uf = c2.uf) :
    authRoleDeleteReqSize c1 = authRoleDeleteReqSize c2 := by
  have h1 := h
  unfold authRoleDeleteReqSize
  rw [h1, hu]

end defs

open Iris.ProofMode in
/-- **`AuthRoleDeleteRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_authRoleDeleteReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthRoleDeleteRequest where
  cells l uf n := iprop(∃ c : AuthRoleDeleteReqC, authRoleDeleteReqCells l c ∗ ⌜c.uf = uf ∧ authRoleDeleteReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authRoleDeleteReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact authRoleDeleteReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_authRoleDeleteReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthRoleDeleteRequest l uf n =
      iprop(∃ c : AuthRoleDeleteReqC, authRoleDeleteReqCells l c ∗ ⌜c.uf = uf ∧ authRoleDeleteReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthRoleDeleteRequest` holding exactly `c`** (see the file header). -/
def authRoleDeleteReqRoC (l : Loc) (c : AuthRoleDeleteReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authRoleDeleteReqCells l c ∗ pbMsg etcdserverpb.AuthRoleDeleteRequest l c.uf ∗ ⌜ufWire authRoleDeleteReqSchema c.uf⌝)

instance authRoleDeleteReqRoC_persistent (l : Loc) (c : AuthRoleDeleteReqC) : Persistent (authRoleDeleteReqRoC (GF := GF) l c) := by
  unfold authRoleDeleteReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbAuthRoleDeleteReqC`'s `PbCodecOk` witness). -/
def authRoleDeleteReqFresh (l : Loc) (c : AuthRoleDeleteReqC) : IProp GF :=
  pbFresh etcdserverpb.AuthRoleDeleteRequest l c.uf (authRoleDeleteReqSize c)

instance authRoleDeleteReqFresh_persistent (l : Loc) (c : AuthRoleDeleteReqC) : Persistent (authRoleDeleteReqFresh (GF := GF) l c) := by
  unfold authRoleDeleteReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `AuthRoleDeleteRequest`'s visible fields are its carrier at its size. -/
theorem authRoleDeleteReqRoC_cells (l : Loc) (c : AuthRoleDeleteReqC) :
    authRoleDeleteReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthRoleDeleteRequest l c.uf (authRoleDeleteReqSize c) := by
  rw [pbCells_authRoleDeleteReq]
  unfold authRoleDeleteReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def authRoleDeleteReqOwnV (v : etcdserverpb.AuthRoleDeleteRequest) (c : AuthRoleDeleteReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Role' = c.role ∧ ufWire authRoleDeleteReqSchema c.uf⌝)

/-- **An owned `*AuthRoleDeleteRequest` holding `c`, its size cache `sc`.** -/
def authRoleDeleteReqOwnAt (l : Loc) (c : AuthRoleDeleteReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleDeleteRequest, l ↦ v ∗ authRoleDeleteReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*AuthRoleDeleteRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def authRoleDeleteReqOwnC (l : Loc) (c : AuthRoleDeleteReqC) : IProp GF := iprop(∃ sc, authRoleDeleteReqOwnAt l c sc)

/-- Any owned `*AuthRoleDeleteRequest` (`PbOwned`'s `anyC`). -/
def authRoleDeleteReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthRoleDeleteRequest, l ↦ v)

/-- **The store of a `AuthRoleDeleteRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def authRoleDeleteReqTree (m : AuthRoleDeleteReqC) : VTree :=
  .strct etcdserverpb.AuthRoleDeleteRequest.ty
    [(go!"Role", go.string)]
    [.leaf #m.role]

open Iris.ProofMode in
/-- **`AuthRoleDeleteRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthRoleDeleteReqM : PbModelC GF where
  ty := etcdserverpb.AuthRoleDeleteRequest.ty
  M := AuthRoleDeleteReqC
  ro l m := iprop(∃ c, authRoleDeleteReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := models_lab.pbcodec.utf8Valid m.role = true
  wire m bs := authRoleDeleteReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthRoleDeleteRequest))
  dec l m := iprop(∃ c, authRoleDeleteReqOwnC l c ∗ ⌜id c = m⌝)
  C := AuthRoleDeleteReqC
  roC := authRoleDeleteReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(authRoleDeleteReqSchema, c.uf)]
  size := authRoleDeleteReqSize
  tree := authRoleDeleteReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold authRoleDeleteReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := authRoleDeleteReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthRoleDeleteRequest`'s encoder**: `authRoleDeleteReqEnc`, whose `enc_ok` is the round trip with `authRoleDeleteReqEnc_length` (a
theorem: no axiom). -/
def pbAuthRoleDeleteReqC : PbTypeC GF where
  data := pbAuthRoleDeleteReqM
  encd := { enc := authRoleDeleteReqEnc
            enc_ok := fun c hm hu hs => by
              have hl := authRoleDeleteReqEnc_length c
              have hs' : authRoleDeleteReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show authRoleDeleteReqDecodeC (authRoleDeleteReqEnc c) = some c
              exact authRoleDeleteReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`AuthRoleDeleteRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthRoleDeleteReqO : PbOwned (pbAuthRoleDeleteReqC (GF := GF)) where
  ownC := authRoleDeleteReqOwnC
  ownCFresh l c := authRoleDeleteReqOwnAt l c (cacheStore (authRoleDeleteReqSize c))
  anyC := authRoleDeleteReqAny

@[simp] theorem pbEncC_pbAuthRoleDeleteReqC (c : AuthRoleDeleteReqC) : pbEncC (pbAuthRoleDeleteReqC (GF := GF)) c = authRoleDeleteReqEnc c := rfl
@[simp] theorem pbAuthRoleDeleteReqC_ty : (pbAuthRoleDeleteReqC (GF := GF)).data.ty = etcdserverpb.AuthRoleDeleteRequest.ty := rfl
@[simp] theorem pbAuthRoleDeleteReqC_roC : (pbAuthRoleDeleteReqC (GF := GF)).data.roC = authRoleDeleteReqRoC := rfl
@[simp] theorem pbAuthRoleDeleteReqC_size : (pbAuthRoleDeleteReqC (GF := GF)).data.size = authRoleDeleteReqSize := rfl
@[simp] theorem pbAuthRoleDeleteReqC_decC (l : Loc) (c : AuthRoleDeleteReqC) :
    (pbAuthRoleDeleteReqC (GF := GF)).data.decC l c = authRoleDeleteReqOwnC l c := rfl
@[simp] theorem pbAuthRoleDeleteReqC_blank (l : Loc) :
    (pbAuthRoleDeleteReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthRoleDeleteRequest)) := rfl
theorem pbAuthRoleDeleteReqC_marshals (c : AuthRoleDeleteReqC) :
    (pbAuthRoleDeleteReqC (GF := GF)).data.marshals ((pbAuthRoleDeleteReqC (GF := GF)).data.modelOf c) ↔
      models_lab.pbcodec.utf8Valid c.role = true := .rfl
theorem pbAuthRoleDeleteReqC_ufValid (c : AuthRoleDeleteReqC) :
    (pbAuthRoleDeleteReqC (GF := GF)).data.ufValid c ↔ ufWire authRoleDeleteReqSchema c.uf := by
  simp [PbModelC.ufValid, pbAuthRoleDeleteReqC, pbAuthRoleDeleteReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `AuthRoleDeleteRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem authRoleDeleteReqOwnC_intro (l : Loc) (v : etcdserverpb.AuthRoleDeleteRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire authRoleDeleteReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      authRoleDeleteReqOwnC (GF := GF) l
        ⟨v.Role', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold authRoleDeleteReqOwnC authRoleDeleteReqOwnAt authRoleDeleteReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem authRoleDeleteReqOwnC_any (l : Loc) (c : AuthRoleDeleteReqC) : authRoleDeleteReqOwnC (GF := GF) l c ⊢ authRoleDeleteReqAny l := by
  unfold authRoleDeleteReqOwnC authRoleDeleteReqOwnAt authRoleDeleteReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem authRoleDeleteReqOwnC_uf (l : Loc) (c : AuthRoleDeleteReqC) :
    authRoleDeleteReqOwnC (GF := GF) l c ⊢ ⌜ufWire authRoleDeleteReqSchema c.uf⌝ := by
  unfold authRoleDeleteReqOwnC authRoleDeleteReqOwnAt authRoleDeleteReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem authRoleDeleteReqOwnAt_ownC (l : Loc) (c : AuthRoleDeleteReqC) (sc : w32) :
    authRoleDeleteReqOwnAt (GF := GF) l c sc ⊢ authRoleDeleteReqOwnC l c := by
  unfold authRoleDeleteReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*AuthRoleDeleteRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def authRoleDeleteReqDecSt (l : Loc) (c : AuthRoleDeleteReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleDeleteRequest,
    l ↦ v ∗ ⌜v.Role' = c.role⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem authRoleDeleteReqDecSt_own (l : Loc) (c : AuthRoleDeleteReqC) (hu : ufWire authRoleDeleteReqSchema c.uf) :
    authRoleDeleteReqDecSt (GF := GF) l c ⊢ authRoleDeleteReqOwnC l c := by
  unfold authRoleDeleteReqDecSt authRoleDeleteReqOwnC authRoleDeleteReqOwnAt authRoleDeleteReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem authRoleDeleteReqDecSt_any (l : Loc) (c : AuthRoleDeleteReqC) : authRoleDeleteReqDecSt (GF := GF) l c ⊢ authRoleDeleteReqAny l := by
  unfold authRoleDeleteReqDecSt authRoleDeleteReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
