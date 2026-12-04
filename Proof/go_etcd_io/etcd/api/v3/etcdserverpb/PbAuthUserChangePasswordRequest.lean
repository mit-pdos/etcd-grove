/-
**`etcdserverpb.AuthUserChangePasswordRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe: `AuthenticateRequest`'s files with a third proto3 `string`; a content **marshals** iff they are
valid UTF-8, `authUserChangePasswordReqStrOk`; batch D): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbAuthUserChangePasswordReqC`, and its owned predicates `pbAuthUserChangePasswordReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbAuthUserChangePasswordReqC` and `PbOwnedOk pbAuthUserChangePasswordReqC pbAuthUserChangePasswordReqO` are proved (`PbAuthUserChangePasswordRequestCodecOk.lean`).

- **Frozen** (`authUserChangePasswordReqRoC l c`): the visible fields `↦□` (`authUserChangePasswordReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `authUserChangePasswordReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`authUserChangePasswordReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`authUserChangePasswordReqOwnC_intro`).
- **Decoded** (`authUserChangePasswordReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `authUserChangePasswordReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserChangePasswordRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthUserChangePasswordRequest :=
  ⟨etcdserverpb.AuthUserChangePasswordRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*AuthUserChangePasswordRequest`'s visible fields at `dq`**. -/
def authUserChangePasswordReqFields (l : Loc) (dq : DFrac) (c : AuthUserChangePasswordReqC) : IProp GF :=
  iprop(l.[etcdserverpb.AuthUserChangePasswordRequest, go!"Name"] ↦{dq} c.name ∗
    l.[etcdserverpb.AuthUserChangePasswordRequest, go!"Password"] ↦{dq} c.password ∗
    l.[etcdserverpb.AuthUserChangePasswordRequest, go!"HashedPassword"] ↦{dq} c.hashedPassword)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def authUserChangePasswordReqCells (l : Loc) (c : AuthUserChangePasswordReqC) : IProp GF :=
  authUserChangePasswordReqFields l DFrac.discard c

instance authUserChangePasswordReqFields_persistent (l : Loc) (c : AuthUserChangePasswordReqC) :
    Persistent (authUserChangePasswordReqFields (GF := GF) l DFrac.discard  c) := by
  unfold authUserChangePasswordReqFields; infer_instance

instance authUserChangePasswordReqCells_persistent (l : Loc) (c : AuthUserChangePasswordReqC) : Persistent (authUserChangePasswordReqCells (GF := GF) l c) := by
  unfold authUserChangePasswordReqCells; infer_instance

instance authUserChangePasswordReqCells_timeless (l : Loc) (c : AuthUserChangePasswordReqC) : Timeless (authUserChangePasswordReqCells (GF := GF) l c) := by
  unfold authUserChangePasswordReqCells authUserChangePasswordReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem authUserChangePasswordReqCells_agree (l : Loc) (c1 c2 : AuthUserChangePasswordReqC) :
    authUserChangePasswordReqCells (GF := GF) l c1 ⊢ authUserChangePasswordReqCells l c2 -∗ ⌜c1.name = c2.name ∧ c1.password = c2.password ∧ c1.hashedPassword = c2.hashedPassword⌝ := by
  unfold authUserChangePasswordReqCells authUserChangePasswordReqFields
  iintro ⟨HF1, HF2, HF3⟩ ⟨HF1', HF2', HF3'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HF3 HF3'
  ipureintro; exact ⟨h1, h2, h3⟩

theorem authUserChangePasswordReqSize_congr (c1 c2 : AuthUserChangePasswordReqC) (h : c1.name = c2.name ∧ c1.password = c2.password ∧ c1.hashedPassword = c2.hashedPassword)
    (hu : c1.uf = c2.uf) :
    authUserChangePasswordReqSize c1 = authUserChangePasswordReqSize c2 := by
  unfold authUserChangePasswordReqSize
  rw [h.1, h.2.1, h.2.2, hu]

end defs

open Iris.ProofMode in
/-- **`AuthUserChangePasswordRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_authUserChangePasswordReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthUserChangePasswordRequest where
  cells l uf n := iprop(∃ c : AuthUserChangePasswordReqC, authUserChangePasswordReqCells l c ∗ ⌜c.uf = uf ∧ authUserChangePasswordReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authUserChangePasswordReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact authUserChangePasswordReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_authUserChangePasswordReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthUserChangePasswordRequest l uf n =
      iprop(∃ c : AuthUserChangePasswordReqC, authUserChangePasswordReqCells l c ∗ ⌜c.uf = uf ∧ authUserChangePasswordReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthUserChangePasswordRequest` holding exactly `c`** (see the file header). -/
def authUserChangePasswordReqRoC (l : Loc) (c : AuthUserChangePasswordReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authUserChangePasswordReqCells l c ∗ pbMsg etcdserverpb.AuthUserChangePasswordRequest l c.uf ∗ ⌜ufWire authUserChangePasswordReqSchema c.uf⌝)

instance authUserChangePasswordReqRoC_persistent (l : Loc) (c : AuthUserChangePasswordReqC) : Persistent (authUserChangePasswordReqRoC (GF := GF) l c) := by
  unfold authUserChangePasswordReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbAuthUserChangePasswordReqC`'s `PbCodecOk` witness). -/
def authUserChangePasswordReqFresh (l : Loc) (c : AuthUserChangePasswordReqC) : IProp GF :=
  pbFresh etcdserverpb.AuthUserChangePasswordRequest l c.uf (authUserChangePasswordReqSize c)

instance authUserChangePasswordReqFresh_persistent (l : Loc) (c : AuthUserChangePasswordReqC) : Persistent (authUserChangePasswordReqFresh (GF := GF) l c) := by
  unfold authUserChangePasswordReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `AuthUserChangePasswordRequest`'s visible fields are its carrier at its size. -/
theorem authUserChangePasswordReqRoC_cells (l : Loc) (c : AuthUserChangePasswordReqC) :
    authUserChangePasswordReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthUserChangePasswordRequest l c.uf (authUserChangePasswordReqSize c) := by
  rw [pbCells_authUserChangePasswordReq]
  unfold authUserChangePasswordReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def authUserChangePasswordReqOwnV (v : etcdserverpb.AuthUserChangePasswordRequest) (c : AuthUserChangePasswordReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Name' = c.name ∧ v.Password' = c.password ∧ v.HashedPassword' = c.hashedPassword ∧ ufWire authUserChangePasswordReqSchema c.uf⌝)

/-- **An owned `*AuthUserChangePasswordRequest` holding `c`, its size cache `sc`.** -/
def authUserChangePasswordReqOwnAt (l : Loc) (c : AuthUserChangePasswordReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserChangePasswordRequest, l ↦ v ∗ authUserChangePasswordReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*AuthUserChangePasswordRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def authUserChangePasswordReqOwnC (l : Loc) (c : AuthUserChangePasswordReqC) : IProp GF := iprop(∃ sc, authUserChangePasswordReqOwnAt l c sc)

/-- Any owned `*AuthUserChangePasswordRequest` (`PbOwned`'s `anyC`). -/
def authUserChangePasswordReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthUserChangePasswordRequest, l ↦ v)

/-- **The store of a `AuthUserChangePasswordRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def authUserChangePasswordReqTree (m : AuthUserChangePasswordReqC) : VTree :=
  .strct etcdserverpb.AuthUserChangePasswordRequest.ty
    [(go!"Name", go.string), (go!"Password", go.string), (go!"HashedPassword", go.string)]
    [.leaf #m.name, .leaf #m.password, .leaf #m.hashedPassword]

open Iris.ProofMode in
/-- **`AuthUserChangePasswordRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthUserChangePasswordReqM : PbModelC GF where
  ty := etcdserverpb.AuthUserChangePasswordRequest.ty
  M := AuthUserChangePasswordReqC
  ro l m := iprop(∃ c, authUserChangePasswordReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := authUserChangePasswordReqStrOk m
  wire m bs := authUserChangePasswordReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserChangePasswordRequest))
  dec l m := iprop(∃ c, authUserChangePasswordReqOwnC l c ∗ ⌜id c = m⌝)
  C := AuthUserChangePasswordReqC
  roC := authUserChangePasswordReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(authUserChangePasswordReqSchema, c.uf)]
  size := authUserChangePasswordReqSize
  tree := authUserChangePasswordReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold authUserChangePasswordReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := authUserChangePasswordReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthUserChangePasswordRequest`'s encoder**: `authUserChangePasswordReqEnc`, whose `enc_ok` is the round trip with `authUserChangePasswordReqEnc_length` (a
theorem: no axiom). -/
def pbAuthUserChangePasswordReqC : PbTypeC GF where
  data := pbAuthUserChangePasswordReqM
  encd := { enc := authUserChangePasswordReqEnc
            enc_ok := fun c hm hu hs => by
              have hl := authUserChangePasswordReqEnc_length c
              have hs' : authUserChangePasswordReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show authUserChangePasswordReqDecodeC (authUserChangePasswordReqEnc c) = some c
              exact authUserChangePasswordReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`AuthUserChangePasswordRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthUserChangePasswordReqO : PbOwned (pbAuthUserChangePasswordReqC (GF := GF)) where
  ownC := authUserChangePasswordReqOwnC
  ownCFresh l c := authUserChangePasswordReqOwnAt l c (cacheStore (authUserChangePasswordReqSize c))
  anyC := authUserChangePasswordReqAny

@[simp] theorem pbEncC_pbAuthUserChangePasswordReqC (c : AuthUserChangePasswordReqC) : pbEncC (pbAuthUserChangePasswordReqC (GF := GF)) c = authUserChangePasswordReqEnc c := rfl
@[simp] theorem pbAuthUserChangePasswordReqC_ty : (pbAuthUserChangePasswordReqC (GF := GF)).data.ty = etcdserverpb.AuthUserChangePasswordRequest.ty := rfl
@[simp] theorem pbAuthUserChangePasswordReqC_roC : (pbAuthUserChangePasswordReqC (GF := GF)).data.roC = authUserChangePasswordReqRoC := rfl
@[simp] theorem pbAuthUserChangePasswordReqC_size : (pbAuthUserChangePasswordReqC (GF := GF)).data.size = authUserChangePasswordReqSize := rfl
@[simp] theorem pbAuthUserChangePasswordReqC_decC (l : Loc) (c : AuthUserChangePasswordReqC) :
    (pbAuthUserChangePasswordReqC (GF := GF)).data.decC l c = authUserChangePasswordReqOwnC l c := rfl
@[simp] theorem pbAuthUserChangePasswordReqC_blank (l : Loc) :
    (pbAuthUserChangePasswordReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthUserChangePasswordRequest)) := rfl
theorem pbAuthUserChangePasswordReqC_marshals (c : AuthUserChangePasswordReqC) :
    (pbAuthUserChangePasswordReqC (GF := GF)).data.marshals ((pbAuthUserChangePasswordReqC (GF := GF)).data.modelOf c) ↔
      authUserChangePasswordReqStrOk c := .rfl
theorem pbAuthUserChangePasswordReqC_ufValid (c : AuthUserChangePasswordReqC) :
    (pbAuthUserChangePasswordReqC (GF := GF)).data.ufValid c ↔ ufWire authUserChangePasswordReqSchema c.uf := by
  simp [PbModelC.ufValid, pbAuthUserChangePasswordReqC, pbAuthUserChangePasswordReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `AuthUserChangePasswordRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem authUserChangePasswordReqOwnC_intro (l : Loc) (v : etcdserverpb.AuthUserChangePasswordRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire authUserChangePasswordReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      authUserChangePasswordReqOwnC (GF := GF) l
        ⟨v.Name', v.Password', v.HashedPassword', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold authUserChangePasswordReqOwnC authUserChangePasswordReqOwnAt authUserChangePasswordReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, rfl, rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem authUserChangePasswordReqOwnC_any (l : Loc) (c : AuthUserChangePasswordReqC) : authUserChangePasswordReqOwnC (GF := GF) l c ⊢ authUserChangePasswordReqAny l := by
  unfold authUserChangePasswordReqOwnC authUserChangePasswordReqOwnAt authUserChangePasswordReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem authUserChangePasswordReqOwnC_uf (l : Loc) (c : AuthUserChangePasswordReqC) :
    authUserChangePasswordReqOwnC (GF := GF) l c ⊢ ⌜ufWire authUserChangePasswordReqSchema c.uf⌝ := by
  unfold authUserChangePasswordReqOwnC authUserChangePasswordReqOwnAt authUserChangePasswordReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2.2.2

open Iris.ProofMode in
theorem authUserChangePasswordReqOwnAt_ownC (l : Loc) (c : AuthUserChangePasswordReqC) (sc : w32) :
    authUserChangePasswordReqOwnAt (GF := GF) l c sc ⊢ authUserChangePasswordReqOwnC l c := by
  unfold authUserChangePasswordReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*AuthUserChangePasswordRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def authUserChangePasswordReqDecSt (l : Loc) (c : AuthUserChangePasswordReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserChangePasswordRequest,
    l ↦ v ∗ ⌜v.Name' = c.name ∧ v.Password' = c.password ∧ v.HashedPassword' = c.hashedPassword⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem authUserChangePasswordReqDecSt_own (l : Loc) (c : AuthUserChangePasswordReqC) (hu : ufWire authUserChangePasswordReqSchema c.uf) :
    authUserChangePasswordReqDecSt (GF := GF) l c ⊢ authUserChangePasswordReqOwnC l c := by
  unfold authUserChangePasswordReqDecSt authUserChangePasswordReqOwnC authUserChangePasswordReqOwnAt authUserChangePasswordReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs.1, Hs.2.1, Hs.2.2, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem authUserChangePasswordReqDecSt_any (l : Loc) (c : AuthUserChangePasswordReqC) : authUserChangePasswordReqDecSt (GF := GF) l c ⊢ authUserChangePasswordReqAny l := by
  unfold authUserChangePasswordReqDecSt authUserChangePasswordReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
