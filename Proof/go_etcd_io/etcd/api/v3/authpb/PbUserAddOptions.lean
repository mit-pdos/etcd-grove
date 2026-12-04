/-
**`authpb.UserAddOptions` as a protobuf message type at its wire content** (#37 S4.3 batch F, 2026-12-03; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without message fields): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbUserAddOptsC`, and its owned predicates `pbUserAddOptsO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbUserAddOptsC` and `PbOwnedOk pbUserAddOptsC pbUserAddOptsO` are proved (`PbUserAddOptionsCodecOk.lean`).

- **Frozen** (`userAddOptsRoC l c`): the visible fields `↦□` (`userAddOptsCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `userAddOptsSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`userAddOptsOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`userAddOptsOwnC_intro`).
- **Decoded** (`userAddOptsDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `userAddOptsDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.authpb.PbUserAddOptionsWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType authpb.UserAddOptions :=
  ⟨authpb.UserAddOptions.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*UserAddOptions`'s visible fields at `dq`**. -/
def userAddOptsFields (l : Loc) (dq : DFrac) (c : UserAddOptsC) : IProp GF :=
  iprop(l.[authpb.UserAddOptions, go!"NoPassword"] ↦{dq} c.noPassword)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def userAddOptsCells (l : Loc) (c : UserAddOptsC) : IProp GF :=
  userAddOptsFields l DFrac.discard c

instance userAddOptsFields_persistent (l : Loc) (c : UserAddOptsC) :
    Persistent (userAddOptsFields (GF := GF) l DFrac.discard  c) := by
  unfold userAddOptsFields; infer_instance

instance userAddOptsCells_persistent (l : Loc) (c : UserAddOptsC) : Persistent (userAddOptsCells (GF := GF) l c) := by
  unfold userAddOptsCells; infer_instance

instance userAddOptsCells_timeless (l : Loc) (c : UserAddOptsC) : Timeless (userAddOptsCells (GF := GF) l c) := by
  unfold userAddOptsCells userAddOptsFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem userAddOptsCells_agree (l : Loc) (c1 c2 : UserAddOptsC) :
    userAddOptsCells (GF := GF) l c1 ⊢ userAddOptsCells l c2 -∗ ⌜c1.noPassword = c2.noPassword⌝ := by
  unfold userAddOptsCells userAddOptsFields
  iintro HF1 HF1'
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ipureintro; exact h1

theorem userAddOptsSize_congr (c1 c2 : UserAddOptsC) (h : c1.noPassword = c2.noPassword) (hu : c1.uf = c2.uf) :
    userAddOptsSize c1 = userAddOptsSize c2 := by
  have h1 := h
  unfold userAddOptsSize
  rw [h1, hu]

end defs

open Iris.ProofMode in
/-- **`UserAddOptions`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_userAddOpts [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF authpb.UserAddOptions where
  cells l uf n := iprop(∃ c : UserAddOptsC, userAddOptsCells l c ∗ ⌜c.uf = uf ∧ userAddOptsSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := userAddOptsCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact userAddOptsSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_userAddOpts [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) authpb.UserAddOptions l uf n =
      iprop(∃ c : UserAddOptsC, userAddOptsCells l c ∗ ⌜c.uf = uf ∧ userAddOptsSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*UserAddOptions` holding exactly `c`** (see the file header). -/
def userAddOptsRoC (l : Loc) (c : UserAddOptsC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ userAddOptsCells l c ∗ pbMsg authpb.UserAddOptions l c.uf ∗ ⌜ufWire userAddOptsSchema c.uf⌝)

instance userAddOptsRoC_persistent (l : Loc) (c : UserAddOptsC) : Persistent (userAddOptsRoC (GF := GF) l c) := by
  unfold userAddOptsRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbUserAddOptsC`'s `PbCodecOk` witness). -/
def userAddOptsFresh (l : Loc) (c : UserAddOptsC) : IProp GF :=
  pbFresh authpb.UserAddOptions l c.uf (userAddOptsSize c)

instance userAddOptsFresh_persistent (l : Loc) (c : UserAddOptsC) : Persistent (userAddOptsFresh (GF := GF) l c) := by
  unfold userAddOptsFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `UserAddOptions`'s visible fields are its carrier at its size. -/
theorem userAddOptsRoC_cells (l : Loc) (c : UserAddOptsC) :
    userAddOptsRoC (GF := GF) l c ⊢ pbCells authpb.UserAddOptions l c.uf (userAddOptsSize c) := by
  rw [pbCells_userAddOpts]
  unfold userAddOptsRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def userAddOptsOwnV (v : authpb.UserAddOptions) (c : UserAddOptsC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.NoPassword' = c.noPassword ∧ ufWire userAddOptsSchema c.uf⌝)

/-- **An owned `*UserAddOptions` holding `c`, its size cache `sc`.** -/
def userAddOptsOwnAt (l : Loc) (c : UserAddOptsC) (sc : w32) : IProp GF :=
  iprop(∃ v : authpb.UserAddOptions, l ↦ v ∗ userAddOptsOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*UserAddOptions` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def userAddOptsOwnC (l : Loc) (c : UserAddOptsC) : IProp GF := iprop(∃ sc, userAddOptsOwnAt l c sc)

/-- Any owned `*UserAddOptions` (`PbOwned`'s `anyC`). -/
def userAddOptsAny (l : Loc) : IProp GF := iprop(∃ v : authpb.UserAddOptions, l ↦ v)

/-- **The store of a `UserAddOptions`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def userAddOptsTree (m : UserAddOptsC) : VTree :=
  .strct authpb.UserAddOptions.ty
    [(go!"NoPassword", go.bool)]
    [.leaf #m.noPassword]

open Iris.ProofMode in
/-- **`UserAddOptions` at its wire content: the data** (no axiom). Its model is its content. -/
def pbUserAddOptsM : PbModelC GF where
  ty := authpb.UserAddOptions.ty
  M := UserAddOptsC
  ro l m := iprop(∃ c, userAddOptsRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := userAddOptsDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val authpb.UserAddOptions))
  dec l m := iprop(∃ c, userAddOptsOwnC l c ∗ ⌜id c = m⌝)
  C := UserAddOptsC
  roC := userAddOptsRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(userAddOptsSchema, c.uf)]
  size := userAddOptsSize
  tree := userAddOptsTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold userAddOptsRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := userAddOptsOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`UserAddOptions`'s encoder**: `userAddOptsEnc`, whose `enc_ok` is the round trip with `userAddOptsEnc_length` (a
theorem: no axiom). -/
def pbUserAddOptsC : PbTypeC GF where
  data := pbUserAddOptsM
  encd := { enc := userAddOptsEnc
            enc_ok := fun c _ hu hs => by
              have hl := userAddOptsEnc_length c
              have hs' : userAddOptsSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show userAddOptsDecodeC (userAddOptsEnc c) = some c
              exact userAddOptsDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`UserAddOptions`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbUserAddOptsO : PbOwned (pbUserAddOptsC (GF := GF)) where
  ownC := userAddOptsOwnC
  ownCFresh l c := userAddOptsOwnAt l c (cacheStore (userAddOptsSize c))
  anyC := userAddOptsAny

@[simp] theorem pbEncC_pbUserAddOptsC (c : UserAddOptsC) : pbEncC (pbUserAddOptsC (GF := GF)) c = userAddOptsEnc c := rfl
@[simp] theorem pbUserAddOptsC_ty : (pbUserAddOptsC (GF := GF)).data.ty = authpb.UserAddOptions.ty := rfl
@[simp] theorem pbUserAddOptsC_roC : (pbUserAddOptsC (GF := GF)).data.roC = userAddOptsRoC := rfl
@[simp] theorem pbUserAddOptsC_size : (pbUserAddOptsC (GF := GF)).data.size = userAddOptsSize := rfl
@[simp] theorem pbUserAddOptsC_decC (l : Loc) (c : UserAddOptsC) :
    (pbUserAddOptsC (GF := GF)).data.decC l c = userAddOptsOwnC l c := rfl
@[simp] theorem pbUserAddOptsC_blank (l : Loc) :
    (pbUserAddOptsC (GF := GF)).data.blank l = iprop(l ↦ (zero_val authpb.UserAddOptions)) := rfl
theorem pbUserAddOptsC_ufValid (c : UserAddOptsC) :
    (pbUserAddOptsC (GF := GF)).data.ufValid c ↔ ufWire userAddOptsSchema c.uf := by
  simp [PbModelC.ufValid, pbUserAddOptsC, pbUserAddOptsM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `UserAddOptions`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem userAddOptsOwnC_intro (l : Loc) (v : authpb.UserAddOptions) (du : DFrac)
    (uf : List w8) (hu : ufWire userAddOptsSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      userAddOptsOwnC (GF := GF) l
        ⟨v.NoPassword', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold userAddOptsOwnC userAddOptsOwnAt userAddOptsOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem userAddOptsOwnC_any (l : Loc) (c : UserAddOptsC) : userAddOptsOwnC (GF := GF) l c ⊢ userAddOptsAny l := by
  unfold userAddOptsOwnC userAddOptsOwnAt userAddOptsAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem userAddOptsOwnC_uf (l : Loc) (c : UserAddOptsC) :
    userAddOptsOwnC (GF := GF) l c ⊢ ⌜ufWire userAddOptsSchema c.uf⌝ := by
  unfold userAddOptsOwnC userAddOptsOwnAt userAddOptsOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem userAddOptsOwnAt_ownC (l : Loc) (c : UserAddOptsC) (sc : w32) :
    userAddOptsOwnAt (GF := GF) l c sc ⊢ userAddOptsOwnC l c := by
  unfold userAddOptsOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*UserAddOptions` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def userAddOptsDecSt (l : Loc) (c : UserAddOptsC) : IProp GF :=
  iprop(∃ v : authpb.UserAddOptions,
    l ↦ v ∗ ⌜v.NoPassword' = c.noPassword⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem userAddOptsDecSt_own (l : Loc) (c : UserAddOptsC) (hu : ufWire userAddOptsSchema c.uf) :
    userAddOptsDecSt (GF := GF) l c ⊢ userAddOptsOwnC l c := by
  unfold userAddOptsDecSt userAddOptsOwnC userAddOptsOwnAt userAddOptsOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem userAddOptsDecSt_any (l : Loc) (c : UserAddOptsC) : userAddOptsDecSt (GF := GF) l c ⊢ userAddOptsAny l := by
  unfold userAddOptsDecSt userAddOptsAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
