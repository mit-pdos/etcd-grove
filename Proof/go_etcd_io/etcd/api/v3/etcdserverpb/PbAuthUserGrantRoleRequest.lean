/-
**`etcdserverpb.AuthUserGrantRoleRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe: `AuthRoleAddRequest`'s files with a second proto3 `string`; a content **marshals** iff both are
valid UTF-8, `authUserGrantRoleReqStrOk`; batch D): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbAuthUserGrantRoleReqC`, and its owned predicates `pbAuthUserGrantRoleReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbAuthUserGrantRoleReqC` and `PbOwnedOk pbAuthUserGrantRoleReqC pbAuthUserGrantRoleReqO` are proved (`PbAuthUserGrantRoleRequestCodecOk.lean`).

- **Frozen** (`authUserGrantRoleReqRoC l c`): the visible fields `↦□` (`authUserGrantRoleReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `authUserGrantRoleReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`authUserGrantRoleReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`authUserGrantRoleReqOwnC_intro`).
- **Decoded** (`authUserGrantRoleReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `authUserGrantRoleReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGrantRoleRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthUserGrantRoleRequest :=
  ⟨etcdserverpb.AuthUserGrantRoleRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*AuthUserGrantRoleRequest`'s visible fields at `dq`**. -/
def authUserGrantRoleReqFields (l : Loc) (dq : DFrac) (c : AuthUserGrantRoleReqC) : IProp GF :=
  iprop(l.[etcdserverpb.AuthUserGrantRoleRequest, go!"User"] ↦{dq} c.user ∗
    l.[etcdserverpb.AuthUserGrantRoleRequest, go!"Role"] ↦{dq} c.role)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def authUserGrantRoleReqCells (l : Loc) (c : AuthUserGrantRoleReqC) : IProp GF :=
  authUserGrantRoleReqFields l DFrac.discard c

instance authUserGrantRoleReqFields_persistent (l : Loc) (c : AuthUserGrantRoleReqC) :
    Persistent (authUserGrantRoleReqFields (GF := GF) l DFrac.discard  c) := by
  unfold authUserGrantRoleReqFields; infer_instance

instance authUserGrantRoleReqCells_persistent (l : Loc) (c : AuthUserGrantRoleReqC) : Persistent (authUserGrantRoleReqCells (GF := GF) l c) := by
  unfold authUserGrantRoleReqCells; infer_instance

instance authUserGrantRoleReqCells_timeless (l : Loc) (c : AuthUserGrantRoleReqC) : Timeless (authUserGrantRoleReqCells (GF := GF) l c) := by
  unfold authUserGrantRoleReqCells authUserGrantRoleReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem authUserGrantRoleReqCells_agree (l : Loc) (c1 c2 : AuthUserGrantRoleReqC) :
    authUserGrantRoleReqCells (GF := GF) l c1 ⊢ authUserGrantRoleReqCells l c2 -∗ ⌜c1.user = c2.user ∧ c1.role = c2.role⌝ := by
  unfold authUserGrantRoleReqCells authUserGrantRoleReqFields
  iintro ⟨HF1, HF2⟩ ⟨HF1', HF2'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ipureintro; exact ⟨h1, h2⟩

theorem authUserGrantRoleReqSize_congr (c1 c2 : AuthUserGrantRoleReqC) (h : c1.user = c2.user ∧ c1.role = c2.role)
    (hu : c1.uf = c2.uf) :
    authUserGrantRoleReqSize c1 = authUserGrantRoleReqSize c2 := by
  unfold authUserGrantRoleReqSize
  rw [h.1, h.2, hu]

end defs

open Iris.ProofMode in
/-- **`AuthUserGrantRoleRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_authUserGrantRoleReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthUserGrantRoleRequest where
  cells l uf n := iprop(∃ c : AuthUserGrantRoleReqC, authUserGrantRoleReqCells l c ∗ ⌜c.uf = uf ∧ authUserGrantRoleReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authUserGrantRoleReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact authUserGrantRoleReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_authUserGrantRoleReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthUserGrantRoleRequest l uf n =
      iprop(∃ c : AuthUserGrantRoleReqC, authUserGrantRoleReqCells l c ∗ ⌜c.uf = uf ∧ authUserGrantRoleReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthUserGrantRoleRequest` holding exactly `c`** (see the file header). -/
def authUserGrantRoleReqRoC (l : Loc) (c : AuthUserGrantRoleReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authUserGrantRoleReqCells l c ∗ pbMsg etcdserverpb.AuthUserGrantRoleRequest l c.uf ∗ ⌜ufWire authUserGrantRoleReqSchema c.uf⌝)

instance authUserGrantRoleReqRoC_persistent (l : Loc) (c : AuthUserGrantRoleReqC) : Persistent (authUserGrantRoleReqRoC (GF := GF) l c) := by
  unfold authUserGrantRoleReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbAuthUserGrantRoleReqC`'s `PbCodecOk` witness). -/
def authUserGrantRoleReqFresh (l : Loc) (c : AuthUserGrantRoleReqC) : IProp GF :=
  pbFresh etcdserverpb.AuthUserGrantRoleRequest l c.uf (authUserGrantRoleReqSize c)

instance authUserGrantRoleReqFresh_persistent (l : Loc) (c : AuthUserGrantRoleReqC) : Persistent (authUserGrantRoleReqFresh (GF := GF) l c) := by
  unfold authUserGrantRoleReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `AuthUserGrantRoleRequest`'s visible fields are its carrier at its size. -/
theorem authUserGrantRoleReqRoC_cells (l : Loc) (c : AuthUserGrantRoleReqC) :
    authUserGrantRoleReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthUserGrantRoleRequest l c.uf (authUserGrantRoleReqSize c) := by
  rw [pbCells_authUserGrantRoleReq]
  unfold authUserGrantRoleReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def authUserGrantRoleReqOwnV (v : etcdserverpb.AuthUserGrantRoleRequest) (c : AuthUserGrantRoleReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.User' = c.user ∧ v.Role' = c.role ∧ ufWire authUserGrantRoleReqSchema c.uf⌝)

/-- **An owned `*AuthUserGrantRoleRequest` holding `c`, its size cache `sc`.** -/
def authUserGrantRoleReqOwnAt (l : Loc) (c : AuthUserGrantRoleReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserGrantRoleRequest, l ↦ v ∗ authUserGrantRoleReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*AuthUserGrantRoleRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def authUserGrantRoleReqOwnC (l : Loc) (c : AuthUserGrantRoleReqC) : IProp GF := iprop(∃ sc, authUserGrantRoleReqOwnAt l c sc)

/-- Any owned `*AuthUserGrantRoleRequest` (`PbOwned`'s `anyC`). -/
def authUserGrantRoleReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthUserGrantRoleRequest, l ↦ v)

/-- **The store of a `AuthUserGrantRoleRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def authUserGrantRoleReqTree (m : AuthUserGrantRoleReqC) : VTree :=
  .strct etcdserverpb.AuthUserGrantRoleRequest.ty
    [(go!"User", go.string), (go!"Role", go.string)]
    [.leaf #m.user, .leaf #m.role]

open Iris.ProofMode in
/-- **`AuthUserGrantRoleRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthUserGrantRoleReqM : PbModelC GF where
  ty := etcdserverpb.AuthUserGrantRoleRequest.ty
  M := AuthUserGrantRoleReqC
  ro l m := iprop(∃ c, authUserGrantRoleReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := authUserGrantRoleReqStrOk m
  wire m bs := authUserGrantRoleReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserGrantRoleRequest))
  dec l m := iprop(∃ c, authUserGrantRoleReqOwnC l c ∗ ⌜id c = m⌝)
  C := AuthUserGrantRoleReqC
  roC := authUserGrantRoleReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(authUserGrantRoleReqSchema, c.uf)]
  size := authUserGrantRoleReqSize
  tree := authUserGrantRoleReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold authUserGrantRoleReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := authUserGrantRoleReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthUserGrantRoleRequest`'s encoder**: `authUserGrantRoleReqEnc`, whose `enc_ok` is the round trip with `authUserGrantRoleReqEnc_length` (a
theorem: no axiom). -/
def pbAuthUserGrantRoleReqC : PbTypeC GF where
  data := pbAuthUserGrantRoleReqM
  encd := { enc := authUserGrantRoleReqEnc
            enc_ok := fun c hm hu hs => by
              have hl := authUserGrantRoleReqEnc_length c
              have hs' : authUserGrantRoleReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show authUserGrantRoleReqDecodeC (authUserGrantRoleReqEnc c) = some c
              exact authUserGrantRoleReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`AuthUserGrantRoleRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthUserGrantRoleReqO : PbOwned (pbAuthUserGrantRoleReqC (GF := GF)) where
  ownC := authUserGrantRoleReqOwnC
  ownCFresh l c := authUserGrantRoleReqOwnAt l c (cacheStore (authUserGrantRoleReqSize c))
  anyC := authUserGrantRoleReqAny

@[simp] theorem pbEncC_pbAuthUserGrantRoleReqC (c : AuthUserGrantRoleReqC) : pbEncC (pbAuthUserGrantRoleReqC (GF := GF)) c = authUserGrantRoleReqEnc c := rfl
@[simp] theorem pbAuthUserGrantRoleReqC_ty : (pbAuthUserGrantRoleReqC (GF := GF)).data.ty = etcdserverpb.AuthUserGrantRoleRequest.ty := rfl
@[simp] theorem pbAuthUserGrantRoleReqC_roC : (pbAuthUserGrantRoleReqC (GF := GF)).data.roC = authUserGrantRoleReqRoC := rfl
@[simp] theorem pbAuthUserGrantRoleReqC_size : (pbAuthUserGrantRoleReqC (GF := GF)).data.size = authUserGrantRoleReqSize := rfl
@[simp] theorem pbAuthUserGrantRoleReqC_decC (l : Loc) (c : AuthUserGrantRoleReqC) :
    (pbAuthUserGrantRoleReqC (GF := GF)).data.decC l c = authUserGrantRoleReqOwnC l c := rfl
@[simp] theorem pbAuthUserGrantRoleReqC_blank (l : Loc) :
    (pbAuthUserGrantRoleReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthUserGrantRoleRequest)) := rfl
theorem pbAuthUserGrantRoleReqC_marshals (c : AuthUserGrantRoleReqC) :
    (pbAuthUserGrantRoleReqC (GF := GF)).data.marshals ((pbAuthUserGrantRoleReqC (GF := GF)).data.modelOf c) ↔
      authUserGrantRoleReqStrOk c := .rfl
theorem pbAuthUserGrantRoleReqC_ufValid (c : AuthUserGrantRoleReqC) :
    (pbAuthUserGrantRoleReqC (GF := GF)).data.ufValid c ↔ ufWire authUserGrantRoleReqSchema c.uf := by
  simp [PbModelC.ufValid, pbAuthUserGrantRoleReqC, pbAuthUserGrantRoleReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `AuthUserGrantRoleRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem authUserGrantRoleReqOwnC_intro (l : Loc) (v : etcdserverpb.AuthUserGrantRoleRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire authUserGrantRoleReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      authUserGrantRoleReqOwnC (GF := GF) l
        ⟨v.User', v.Role', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold authUserGrantRoleReqOwnC authUserGrantRoleReqOwnAt authUserGrantRoleReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem authUserGrantRoleReqOwnC_any (l : Loc) (c : AuthUserGrantRoleReqC) : authUserGrantRoleReqOwnC (GF := GF) l c ⊢ authUserGrantRoleReqAny l := by
  unfold authUserGrantRoleReqOwnC authUserGrantRoleReqOwnAt authUserGrantRoleReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem authUserGrantRoleReqOwnC_uf (l : Loc) (c : AuthUserGrantRoleReqC) :
    authUserGrantRoleReqOwnC (GF := GF) l c ⊢ ⌜ufWire authUserGrantRoleReqSchema c.uf⌝ := by
  unfold authUserGrantRoleReqOwnC authUserGrantRoleReqOwnAt authUserGrantRoleReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2.2

open Iris.ProofMode in
theorem authUserGrantRoleReqOwnAt_ownC (l : Loc) (c : AuthUserGrantRoleReqC) (sc : w32) :
    authUserGrantRoleReqOwnAt (GF := GF) l c sc ⊢ authUserGrantRoleReqOwnC l c := by
  unfold authUserGrantRoleReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*AuthUserGrantRoleRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def authUserGrantRoleReqDecSt (l : Loc) (c : AuthUserGrantRoleReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserGrantRoleRequest,
    l ↦ v ∗ ⌜v.User' = c.user ∧ v.Role' = c.role⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem authUserGrantRoleReqDecSt_own (l : Loc) (c : AuthUserGrantRoleReqC) (hu : ufWire authUserGrantRoleReqSchema c.uf) :
    authUserGrantRoleReqDecSt (GF := GF) l c ⊢ authUserGrantRoleReqOwnC l c := by
  unfold authUserGrantRoleReqDecSt authUserGrantRoleReqOwnC authUserGrantRoleReqOwnAt authUserGrantRoleReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs.1, Hs.2, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem authUserGrantRoleReqDecSt_any (l : Loc) (c : AuthUserGrantRoleReqC) : authUserGrantRoleReqDecSt (GF := GF) l c ⊢ authUserGrantRoleReqAny l := by
  unfold authUserGrantRoleReqDecSt authUserGrantRoleReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
