/-
**`etcdserverpb.AuthUserRevokeRoleRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe: `AuthRoleAddRequest`'s files with a second proto3 `string`; a content **marshals** iff both are
valid UTF-8, `authUserRevokeRoleReqStrOk`; batch D): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbAuthUserRevokeRoleReqC`, and its owned predicates `pbAuthUserRevokeRoleReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbAuthUserRevokeRoleReqC` and `PbOwnedOk pbAuthUserRevokeRoleReqC pbAuthUserRevokeRoleReqO` are proved (`PbAuthUserRevokeRoleRequestCodecOk.lean`).

- **Frozen** (`authUserRevokeRoleReqRoC l c`): the visible fields `↦□` (`authUserRevokeRoleReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `authUserRevokeRoleReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`authUserRevokeRoleReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`authUserRevokeRoleReqOwnC_intro`).
- **Decoded** (`authUserRevokeRoleReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `authUserRevokeRoleReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserRevokeRoleRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthUserRevokeRoleRequest :=
  ⟨etcdserverpb.AuthUserRevokeRoleRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*AuthUserRevokeRoleRequest`'s visible fields at `dq`**. -/
def authUserRevokeRoleReqFields (l : Loc) (dq : DFrac) (c : AuthUserRevokeRoleReqC) : IProp GF :=
  iprop(l.[etcdserverpb.AuthUserRevokeRoleRequest, go!"Name"] ↦{dq} c.name ∗
    l.[etcdserverpb.AuthUserRevokeRoleRequest, go!"Role"] ↦{dq} c.role)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def authUserRevokeRoleReqCells (l : Loc) (c : AuthUserRevokeRoleReqC) : IProp GF :=
  authUserRevokeRoleReqFields l DFrac.discard c

instance authUserRevokeRoleReqFields_persistent (l : Loc) (c : AuthUserRevokeRoleReqC) :
    Persistent (authUserRevokeRoleReqFields (GF := GF) l DFrac.discard  c) := by
  unfold authUserRevokeRoleReqFields; infer_instance

instance authUserRevokeRoleReqCells_persistent (l : Loc) (c : AuthUserRevokeRoleReqC) : Persistent (authUserRevokeRoleReqCells (GF := GF) l c) := by
  unfold authUserRevokeRoleReqCells; infer_instance

instance authUserRevokeRoleReqCells_timeless (l : Loc) (c : AuthUserRevokeRoleReqC) : Timeless (authUserRevokeRoleReqCells (GF := GF) l c) := by
  unfold authUserRevokeRoleReqCells authUserRevokeRoleReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem authUserRevokeRoleReqCells_agree (l : Loc) (c1 c2 : AuthUserRevokeRoleReqC) :
    authUserRevokeRoleReqCells (GF := GF) l c1 ⊢ authUserRevokeRoleReqCells l c2 -∗ ⌜c1.name = c2.name ∧ c1.role = c2.role⌝ := by
  unfold authUserRevokeRoleReqCells authUserRevokeRoleReqFields
  iintro ⟨HF1, HF2⟩ ⟨HF1', HF2'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ipureintro; exact ⟨h1, h2⟩

theorem authUserRevokeRoleReqSize_congr (c1 c2 : AuthUserRevokeRoleReqC) (h : c1.name = c2.name ∧ c1.role = c2.role)
    (hu : c1.uf = c2.uf) :
    authUserRevokeRoleReqSize c1 = authUserRevokeRoleReqSize c2 := by
  unfold authUserRevokeRoleReqSize
  rw [h.1, h.2, hu]

end defs

open Iris.ProofMode in
/-- **`AuthUserRevokeRoleRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_authUserRevokeRoleReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthUserRevokeRoleRequest where
  cells l uf n := iprop(∃ c : AuthUserRevokeRoleReqC, authUserRevokeRoleReqCells l c ∗ ⌜c.uf = uf ∧ authUserRevokeRoleReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authUserRevokeRoleReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact authUserRevokeRoleReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_authUserRevokeRoleReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthUserRevokeRoleRequest l uf n =
      iprop(∃ c : AuthUserRevokeRoleReqC, authUserRevokeRoleReqCells l c ∗ ⌜c.uf = uf ∧ authUserRevokeRoleReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthUserRevokeRoleRequest` holding exactly `c`** (see the file header). -/
def authUserRevokeRoleReqRoC (l : Loc) (c : AuthUserRevokeRoleReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authUserRevokeRoleReqCells l c ∗ pbMsg etcdserverpb.AuthUserRevokeRoleRequest l c.uf ∗ ⌜ufWire authUserRevokeRoleReqSchema c.uf⌝)

instance authUserRevokeRoleReqRoC_persistent (l : Loc) (c : AuthUserRevokeRoleReqC) : Persistent (authUserRevokeRoleReqRoC (GF := GF) l c) := by
  unfold authUserRevokeRoleReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbAuthUserRevokeRoleReqC`'s `PbCodecOk` witness). -/
def authUserRevokeRoleReqFresh (l : Loc) (c : AuthUserRevokeRoleReqC) : IProp GF :=
  pbFresh etcdserverpb.AuthUserRevokeRoleRequest l c.uf (authUserRevokeRoleReqSize c)

instance authUserRevokeRoleReqFresh_persistent (l : Loc) (c : AuthUserRevokeRoleReqC) : Persistent (authUserRevokeRoleReqFresh (GF := GF) l c) := by
  unfold authUserRevokeRoleReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `AuthUserRevokeRoleRequest`'s visible fields are its carrier at its size. -/
theorem authUserRevokeRoleReqRoC_cells (l : Loc) (c : AuthUserRevokeRoleReqC) :
    authUserRevokeRoleReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthUserRevokeRoleRequest l c.uf (authUserRevokeRoleReqSize c) := by
  rw [pbCells_authUserRevokeRoleReq]
  unfold authUserRevokeRoleReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def authUserRevokeRoleReqOwnV (v : etcdserverpb.AuthUserRevokeRoleRequest) (c : AuthUserRevokeRoleReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Name' = c.name ∧ v.Role' = c.role ∧ ufWire authUserRevokeRoleReqSchema c.uf⌝)

/-- **An owned `*AuthUserRevokeRoleRequest` holding `c`, its size cache `sc`.** -/
def authUserRevokeRoleReqOwnAt (l : Loc) (c : AuthUserRevokeRoleReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserRevokeRoleRequest, l ↦ v ∗ authUserRevokeRoleReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*AuthUserRevokeRoleRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def authUserRevokeRoleReqOwnC (l : Loc) (c : AuthUserRevokeRoleReqC) : IProp GF := iprop(∃ sc, authUserRevokeRoleReqOwnAt l c sc)

/-- Any owned `*AuthUserRevokeRoleRequest` (`PbOwned`'s `anyC`). -/
def authUserRevokeRoleReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthUserRevokeRoleRequest, l ↦ v)

/-- **The store of a `AuthUserRevokeRoleRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def authUserRevokeRoleReqTree (m : AuthUserRevokeRoleReqC) : VTree :=
  .strct etcdserverpb.AuthUserRevokeRoleRequest.ty
    [(go!"Name", go.string), (go!"Role", go.string)]
    [.leaf #m.name, .leaf #m.role]

open Iris.ProofMode in
/-- **`AuthUserRevokeRoleRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthUserRevokeRoleReqM : PbModelC GF where
  ty := etcdserverpb.AuthUserRevokeRoleRequest.ty
  M := AuthUserRevokeRoleReqC
  ro l m := iprop(∃ c, authUserRevokeRoleReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := authUserRevokeRoleReqStrOk m
  wire m bs := authUserRevokeRoleReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserRevokeRoleRequest))
  dec l m := iprop(∃ c, authUserRevokeRoleReqOwnC l c ∗ ⌜id c = m⌝)
  C := AuthUserRevokeRoleReqC
  roC := authUserRevokeRoleReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(authUserRevokeRoleReqSchema, c.uf)]
  size := authUserRevokeRoleReqSize
  tree := authUserRevokeRoleReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold authUserRevokeRoleReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := authUserRevokeRoleReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthUserRevokeRoleRequest`'s encoder**: `authUserRevokeRoleReqEnc`, whose `enc_ok` is the round trip with `authUserRevokeRoleReqEnc_length` (a
theorem: no axiom). -/
def pbAuthUserRevokeRoleReqC : PbTypeC GF where
  data := pbAuthUserRevokeRoleReqM
  encd := { enc := authUserRevokeRoleReqEnc
            enc_ok := fun c hm hu hs => by
              have hl := authUserRevokeRoleReqEnc_length c
              have hs' : authUserRevokeRoleReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show authUserRevokeRoleReqDecodeC (authUserRevokeRoleReqEnc c) = some c
              exact authUserRevokeRoleReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`AuthUserRevokeRoleRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthUserRevokeRoleReqO : PbOwned (pbAuthUserRevokeRoleReqC (GF := GF)) where
  ownC := authUserRevokeRoleReqOwnC
  ownCFresh l c := authUserRevokeRoleReqOwnAt l c (cacheStore (authUserRevokeRoleReqSize c))
  anyC := authUserRevokeRoleReqAny

@[simp] theorem pbEncC_pbAuthUserRevokeRoleReqC (c : AuthUserRevokeRoleReqC) : pbEncC (pbAuthUserRevokeRoleReqC (GF := GF)) c = authUserRevokeRoleReqEnc c := rfl
@[simp] theorem pbAuthUserRevokeRoleReqC_ty : (pbAuthUserRevokeRoleReqC (GF := GF)).data.ty = etcdserverpb.AuthUserRevokeRoleRequest.ty := rfl
@[simp] theorem pbAuthUserRevokeRoleReqC_roC : (pbAuthUserRevokeRoleReqC (GF := GF)).data.roC = authUserRevokeRoleReqRoC := rfl
@[simp] theorem pbAuthUserRevokeRoleReqC_size : (pbAuthUserRevokeRoleReqC (GF := GF)).data.size = authUserRevokeRoleReqSize := rfl
@[simp] theorem pbAuthUserRevokeRoleReqC_decC (l : Loc) (c : AuthUserRevokeRoleReqC) :
    (pbAuthUserRevokeRoleReqC (GF := GF)).data.decC l c = authUserRevokeRoleReqOwnC l c := rfl
@[simp] theorem pbAuthUserRevokeRoleReqC_blank (l : Loc) :
    (pbAuthUserRevokeRoleReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthUserRevokeRoleRequest)) := rfl
theorem pbAuthUserRevokeRoleReqC_marshals (c : AuthUserRevokeRoleReqC) :
    (pbAuthUserRevokeRoleReqC (GF := GF)).data.marshals ((pbAuthUserRevokeRoleReqC (GF := GF)).data.modelOf c) ↔
      authUserRevokeRoleReqStrOk c := .rfl
theorem pbAuthUserRevokeRoleReqC_ufValid (c : AuthUserRevokeRoleReqC) :
    (pbAuthUserRevokeRoleReqC (GF := GF)).data.ufValid c ↔ ufWire authUserRevokeRoleReqSchema c.uf := by
  simp [PbModelC.ufValid, pbAuthUserRevokeRoleReqC, pbAuthUserRevokeRoleReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `AuthUserRevokeRoleRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem authUserRevokeRoleReqOwnC_intro (l : Loc) (v : etcdserverpb.AuthUserRevokeRoleRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire authUserRevokeRoleReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      authUserRevokeRoleReqOwnC (GF := GF) l
        ⟨v.Name', v.Role', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold authUserRevokeRoleReqOwnC authUserRevokeRoleReqOwnAt authUserRevokeRoleReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem authUserRevokeRoleReqOwnC_any (l : Loc) (c : AuthUserRevokeRoleReqC) : authUserRevokeRoleReqOwnC (GF := GF) l c ⊢ authUserRevokeRoleReqAny l := by
  unfold authUserRevokeRoleReqOwnC authUserRevokeRoleReqOwnAt authUserRevokeRoleReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem authUserRevokeRoleReqOwnC_uf (l : Loc) (c : AuthUserRevokeRoleReqC) :
    authUserRevokeRoleReqOwnC (GF := GF) l c ⊢ ⌜ufWire authUserRevokeRoleReqSchema c.uf⌝ := by
  unfold authUserRevokeRoleReqOwnC authUserRevokeRoleReqOwnAt authUserRevokeRoleReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2.2

open Iris.ProofMode in
theorem authUserRevokeRoleReqOwnAt_ownC (l : Loc) (c : AuthUserRevokeRoleReqC) (sc : w32) :
    authUserRevokeRoleReqOwnAt (GF := GF) l c sc ⊢ authUserRevokeRoleReqOwnC l c := by
  unfold authUserRevokeRoleReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*AuthUserRevokeRoleRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def authUserRevokeRoleReqDecSt (l : Loc) (c : AuthUserRevokeRoleReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserRevokeRoleRequest,
    l ↦ v ∗ ⌜v.Name' = c.name ∧ v.Role' = c.role⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem authUserRevokeRoleReqDecSt_own (l : Loc) (c : AuthUserRevokeRoleReqC) (hu : ufWire authUserRevokeRoleReqSchema c.uf) :
    authUserRevokeRoleReqDecSt (GF := GF) l c ⊢ authUserRevokeRoleReqOwnC l c := by
  unfold authUserRevokeRoleReqDecSt authUserRevokeRoleReqOwnC authUserRevokeRoleReqOwnAt authUserRevokeRoleReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs.1, Hs.2, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem authUserRevokeRoleReqDecSt_any (l : Loc) (c : AuthUserRevokeRoleReqC) : authUserRevokeRoleReqDecSt (GF := GF) l c ⊢ authUserRevokeRoleReqAny l := by
  unfold authUserRevokeRoleReqDecSt authUserRevokeRoleReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
