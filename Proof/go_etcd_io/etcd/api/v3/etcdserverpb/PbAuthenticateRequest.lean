/-
**`etcdserverpb.AuthenticateRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe: `AuthRoleAddRequest`'s files with a second proto3 `string`; a content **marshals** iff both are
valid UTF-8, `authenticateReqStrOk`; batch D): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbAuthenticateReqC`, and its owned predicates `pbAuthenticateReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbAuthenticateReqC` and `PbOwnedOk pbAuthenticateReqC pbAuthenticateReqO` are proved (`PbAuthenticateRequestCodecOk.lean`).

- **Frozen** (`authenticateReqRoC l c`): the visible fields `↦□` (`authenticateReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `authenticateReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`authenticateReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`authenticateReqOwnC_intro`).
- **Decoded** (`authenticateReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `authenticateReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthenticateRequest :=
  ⟨etcdserverpb.AuthenticateRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*AuthenticateRequest`'s visible fields at `dq`**. -/
def authenticateReqFields (l : Loc) (dq : DFrac) (c : AuthenticateReqC) : IProp GF :=
  iprop(l.[etcdserverpb.AuthenticateRequest, go!"Name"] ↦{dq} c.name ∗
    l.[etcdserverpb.AuthenticateRequest, go!"Password"] ↦{dq} c.password)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def authenticateReqCells (l : Loc) (c : AuthenticateReqC) : IProp GF :=
  authenticateReqFields l DFrac.discard c

instance authenticateReqFields_persistent (l : Loc) (c : AuthenticateReqC) :
    Persistent (authenticateReqFields (GF := GF) l DFrac.discard  c) := by
  unfold authenticateReqFields; infer_instance

instance authenticateReqCells_persistent (l : Loc) (c : AuthenticateReqC) : Persistent (authenticateReqCells (GF := GF) l c) := by
  unfold authenticateReqCells; infer_instance

instance authenticateReqCells_timeless (l : Loc) (c : AuthenticateReqC) : Timeless (authenticateReqCells (GF := GF) l c) := by
  unfold authenticateReqCells authenticateReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem authenticateReqCells_agree (l : Loc) (c1 c2 : AuthenticateReqC) :
    authenticateReqCells (GF := GF) l c1 ⊢ authenticateReqCells l c2 -∗ ⌜c1.name = c2.name ∧ c1.password = c2.password⌝ := by
  unfold authenticateReqCells authenticateReqFields
  iintro ⟨HF1, HF2⟩ ⟨HF1', HF2'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ipureintro; exact ⟨h1, h2⟩

theorem authenticateReqSize_congr (c1 c2 : AuthenticateReqC) (h : c1.name = c2.name ∧ c1.password = c2.password)
    (hu : c1.uf = c2.uf) :
    authenticateReqSize c1 = authenticateReqSize c2 := by
  unfold authenticateReqSize
  rw [h.1, h.2, hu]

end defs

open Iris.ProofMode in
/-- **`AuthenticateRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_authenticateReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthenticateRequest where
  cells l uf n := iprop(∃ c : AuthenticateReqC, authenticateReqCells l c ∗ ⌜c.uf = uf ∧ authenticateReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authenticateReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact authenticateReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_authenticateReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthenticateRequest l uf n =
      iprop(∃ c : AuthenticateReqC, authenticateReqCells l c ∗ ⌜c.uf = uf ∧ authenticateReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthenticateRequest` holding exactly `c`** (see the file header). -/
def authenticateReqRoC (l : Loc) (c : AuthenticateReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authenticateReqCells l c ∗ pbMsg etcdserverpb.AuthenticateRequest l c.uf ∗ ⌜ufWire authenticateReqSchema c.uf⌝)

instance authenticateReqRoC_persistent (l : Loc) (c : AuthenticateReqC) : Persistent (authenticateReqRoC (GF := GF) l c) := by
  unfold authenticateReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbAuthenticateReqC`'s `PbCodecOk` witness). -/
def authenticateReqFresh (l : Loc) (c : AuthenticateReqC) : IProp GF :=
  pbFresh etcdserverpb.AuthenticateRequest l c.uf (authenticateReqSize c)

instance authenticateReqFresh_persistent (l : Loc) (c : AuthenticateReqC) : Persistent (authenticateReqFresh (GF := GF) l c) := by
  unfold authenticateReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `AuthenticateRequest`'s visible fields are its carrier at its size. -/
theorem authenticateReqRoC_cells (l : Loc) (c : AuthenticateReqC) :
    authenticateReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthenticateRequest l c.uf (authenticateReqSize c) := by
  rw [pbCells_authenticateReq]
  unfold authenticateReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def authenticateReqOwnV (v : etcdserverpb.AuthenticateRequest) (c : AuthenticateReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Name' = c.name ∧ v.Password' = c.password ∧ ufWire authenticateReqSchema c.uf⌝)

/-- **An owned `*AuthenticateRequest` holding `c`, its size cache `sc`.** -/
def authenticateReqOwnAt (l : Loc) (c : AuthenticateReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthenticateRequest, l ↦ v ∗ authenticateReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*AuthenticateRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def authenticateReqOwnC (l : Loc) (c : AuthenticateReqC) : IProp GF := iprop(∃ sc, authenticateReqOwnAt l c sc)

/-- Any owned `*AuthenticateRequest` (`PbOwned`'s `anyC`). -/
def authenticateReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthenticateRequest, l ↦ v)

/-- **The store of a `AuthenticateRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def authenticateReqTree (m : AuthenticateReqC) : VTree :=
  .strct etcdserverpb.AuthenticateRequest.ty
    [(go!"Name", go.string), (go!"Password", go.string)]
    [.leaf #m.name, .leaf #m.password]

open Iris.ProofMode in
/-- **`AuthenticateRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthenticateReqM : PbModelC GF where
  ty := etcdserverpb.AuthenticateRequest.ty
  M := AuthenticateReqC
  ro l m := iprop(∃ c, authenticateReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := authenticateReqStrOk m
  wire m bs := authenticateReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthenticateRequest))
  dec l m := iprop(∃ c, authenticateReqOwnC l c ∗ ⌜id c = m⌝)
  C := AuthenticateReqC
  roC := authenticateReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(authenticateReqSchema, c.uf)]
  size := authenticateReqSize
  tree := authenticateReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold authenticateReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := authenticateReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthenticateRequest`'s encoder**: `authenticateReqEnc`, whose `enc_ok` is the round trip with `authenticateReqEnc_length` (a
theorem: no axiom). -/
def pbAuthenticateReqC : PbTypeC GF where
  data := pbAuthenticateReqM
  encd := { enc := authenticateReqEnc
            enc_ok := fun c hm hu hs => by
              have hl := authenticateReqEnc_length c
              have hs' : authenticateReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show authenticateReqDecodeC (authenticateReqEnc c) = some c
              exact authenticateReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`AuthenticateRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthenticateReqO : PbOwned (pbAuthenticateReqC (GF := GF)) where
  ownC := authenticateReqOwnC
  ownCFresh l c := authenticateReqOwnAt l c (cacheStore (authenticateReqSize c))
  anyC := authenticateReqAny

@[simp] theorem pbEncC_pbAuthenticateReqC (c : AuthenticateReqC) : pbEncC (pbAuthenticateReqC (GF := GF)) c = authenticateReqEnc c := rfl
@[simp] theorem pbAuthenticateReqC_ty : (pbAuthenticateReqC (GF := GF)).data.ty = etcdserverpb.AuthenticateRequest.ty := rfl
@[simp] theorem pbAuthenticateReqC_roC : (pbAuthenticateReqC (GF := GF)).data.roC = authenticateReqRoC := rfl
@[simp] theorem pbAuthenticateReqC_size : (pbAuthenticateReqC (GF := GF)).data.size = authenticateReqSize := rfl
@[simp] theorem pbAuthenticateReqC_decC (l : Loc) (c : AuthenticateReqC) :
    (pbAuthenticateReqC (GF := GF)).data.decC l c = authenticateReqOwnC l c := rfl
@[simp] theorem pbAuthenticateReqC_blank (l : Loc) :
    (pbAuthenticateReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthenticateRequest)) := rfl
theorem pbAuthenticateReqC_marshals (c : AuthenticateReqC) :
    (pbAuthenticateReqC (GF := GF)).data.marshals ((pbAuthenticateReqC (GF := GF)).data.modelOf c) ↔
      authenticateReqStrOk c := .rfl
theorem pbAuthenticateReqC_ufValid (c : AuthenticateReqC) :
    (pbAuthenticateReqC (GF := GF)).data.ufValid c ↔ ufWire authenticateReqSchema c.uf := by
  simp [PbModelC.ufValid, pbAuthenticateReqC, pbAuthenticateReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `AuthenticateRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem authenticateReqOwnC_intro (l : Loc) (v : etcdserverpb.AuthenticateRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire authenticateReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      authenticateReqOwnC (GF := GF) l
        ⟨v.Name', v.Password', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold authenticateReqOwnC authenticateReqOwnAt authenticateReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem authenticateReqOwnC_any (l : Loc) (c : AuthenticateReqC) : authenticateReqOwnC (GF := GF) l c ⊢ authenticateReqAny l := by
  unfold authenticateReqOwnC authenticateReqOwnAt authenticateReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem authenticateReqOwnC_uf (l : Loc) (c : AuthenticateReqC) :
    authenticateReqOwnC (GF := GF) l c ⊢ ⌜ufWire authenticateReqSchema c.uf⌝ := by
  unfold authenticateReqOwnC authenticateReqOwnAt authenticateReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2.2

open Iris.ProofMode in
theorem authenticateReqOwnAt_ownC (l : Loc) (c : AuthenticateReqC) (sc : w32) :
    authenticateReqOwnAt (GF := GF) l c sc ⊢ authenticateReqOwnC l c := by
  unfold authenticateReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*AuthenticateRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def authenticateReqDecSt (l : Loc) (c : AuthenticateReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthenticateRequest,
    l ↦ v ∗ ⌜v.Name' = c.name ∧ v.Password' = c.password⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem authenticateReqDecSt_own (l : Loc) (c : AuthenticateReqC) (hu : ufWire authenticateReqSchema c.uf) :
    authenticateReqDecSt (GF := GF) l c ⊢ authenticateReqOwnC l c := by
  unfold authenticateReqDecSt authenticateReqOwnC authenticateReqOwnAt authenticateReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs.1, Hs.2, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem authenticateReqDecSt_any (l : Loc) (c : AuthenticateReqC) : authenticateReqDecSt (GF := GF) l c ⊢ authenticateReqAny l := by
  unfold authenticateReqDecSt authenticateReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
