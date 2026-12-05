/-
**`etcdserverpb.RequestHeader` as a protobuf message type at its wire content** (#37 IRR step 1, 2026-12-04;
`DowngradeRequest`'s files, its enum a `uint64` and a second `uint64` field `AuthRevision`; a content **marshals**
iff its string is valid UTF-8, `reqHeaderStrOk`): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbReqHeaderC`, and its owned predicates `pbReqHeaderO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbReqHeaderC` and `PbOwnedOk pbReqHeaderC pbReqHeaderO` are proved (`PbRequestHeaderCodecOk.lean`).

- **Frozen** (`reqHeaderRoC l c`): the visible fields `↦□` (`reqHeaderCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `reqHeaderSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`reqHeaderOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`reqHeaderOwnC_intro`).
- **Decoded** (`reqHeaderDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `reqHeaderDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRequestHeaderWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.RequestHeader :=
  ⟨etcdserverpb.RequestHeader.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*RequestHeader`'s visible fields at `dq`**. -/
def reqHeaderFields (l : Loc) (dq : DFrac) (c : ReqHeaderC) : IProp GF :=
  iprop(l.[etcdserverpb.RequestHeader, go!"ID"] ↦{dq} c.id ∗
    l.[etcdserverpb.RequestHeader, go!"Username"] ↦{dq} c.username ∗
    l.[etcdserverpb.RequestHeader, go!"AuthRevision"] ↦{dq} c.authRevision)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def reqHeaderCells (l : Loc) (c : ReqHeaderC) : IProp GF :=
  reqHeaderFields l DFrac.discard c

instance reqHeaderFields_persistent (l : Loc) (c : ReqHeaderC) :
    Persistent (reqHeaderFields (GF := GF) l DFrac.discard  c) := by
  unfold reqHeaderFields; infer_instance

instance reqHeaderCells_persistent (l : Loc) (c : ReqHeaderC) : Persistent (reqHeaderCells (GF := GF) l c) := by
  unfold reqHeaderCells; infer_instance

instance reqHeaderCells_timeless (l : Loc) (c : ReqHeaderC) : Timeless (reqHeaderCells (GF := GF) l c) := by
  unfold reqHeaderCells reqHeaderFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem reqHeaderCells_agree (l : Loc) (c1 c2 : ReqHeaderC) :
    reqHeaderCells (GF := GF) l c1 ⊢ reqHeaderCells l c2 -∗
      ⌜c1.id = c2.id ∧ c1.username = c2.username ∧ c1.authRevision = c2.authRevision⌝ := by
  unfold reqHeaderCells reqHeaderFields
  iintro ⟨HF1, HF2, HF3⟩ ⟨HF1', HF2', HF3'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HF3 HF3'
  ipureintro; exact ⟨h1, h2, h3⟩

theorem reqHeaderSize_congr (c1 c2 : ReqHeaderC) (h : c1.id = c2.id ∧ c1.username = c2.username ∧ c1.authRevision = c2.authRevision)
    (hu : c1.uf = c2.uf) :
    reqHeaderSize c1 = reqHeaderSize c2 := by
  unfold reqHeaderSize
  rw [h.1, h.2.1, h.2.2, hu]

end defs

open Iris.ProofMode in
/-- **`RequestHeader`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_reqHeader [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.RequestHeader where
  cells l uf n := iprop(∃ c : ReqHeaderC, reqHeaderCells l c ∗ ⌜c.uf = uf ∧ reqHeaderSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := reqHeaderCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact reqHeaderSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_reqHeader [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.RequestHeader l uf n =
      iprop(∃ c : ReqHeaderC, reqHeaderCells l c ∗ ⌜c.uf = uf ∧ reqHeaderSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*RequestHeader` holding exactly `c`** (see the file header). -/
def reqHeaderRoC (l : Loc) (c : ReqHeaderC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ reqHeaderCells l c ∗ pbMsg etcdserverpb.RequestHeader l c.uf ∗ ⌜ufWire reqHeaderSchema c.uf⌝)

instance reqHeaderRoC_persistent (l : Loc) (c : ReqHeaderC) : Persistent (reqHeaderRoC (GF := GF) l c) := by
  unfold reqHeaderRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbReqHeaderC`'s `PbCodecOk` witness). -/
def reqHeaderFresh (l : Loc) (c : ReqHeaderC) : IProp GF :=
  pbFresh etcdserverpb.RequestHeader l c.uf (reqHeaderSize c)

instance reqHeaderFresh_persistent (l : Loc) (c : ReqHeaderC) : Persistent (reqHeaderFresh (GF := GF) l c) := by
  unfold reqHeaderFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `RequestHeader`'s visible fields are its carrier at its size. -/
theorem reqHeaderRoC_cells (l : Loc) (c : ReqHeaderC) :
    reqHeaderRoC (GF := GF) l c ⊢ pbCells etcdserverpb.RequestHeader l c.uf (reqHeaderSize c) := by
  rw [pbCells_reqHeader]
  unfold reqHeaderRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def reqHeaderOwnV (v : etcdserverpb.RequestHeader) (c : ReqHeaderC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.ID' = c.id ∧ v.Username' = c.username ∧ v.AuthRevision' = c.authRevision ∧ ufWire reqHeaderSchema c.uf⌝)

/-- **An owned `*RequestHeader` holding `c`, its size cache `sc`.** -/
def reqHeaderOwnAt (l : Loc) (c : ReqHeaderC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.RequestHeader, l ↦ v ∗ reqHeaderOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*RequestHeader` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def reqHeaderOwnC (l : Loc) (c : ReqHeaderC) : IProp GF := iprop(∃ sc, reqHeaderOwnAt l c sc)

/-- Any owned `*RequestHeader` (`PbOwned`'s `anyC`). -/
def reqHeaderAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.RequestHeader, l ↦ v)

/-- **The store of a `RequestHeader`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def reqHeaderTree (m : ReqHeaderC) : VTree :=
  .strct etcdserverpb.RequestHeader.ty
    [(go!"ID", go.uint64), (go!"Username", go.string), (go!"AuthRevision", go.uint64)]
    [.leaf #m.id, .leaf #m.username, .leaf #m.authRevision]

open Iris.ProofMode in
/-- **`RequestHeader` at its wire content: the data** (no axiom). Its model is its content. -/
def pbReqHeaderM : PbModelC GF where
  ty := etcdserverpb.RequestHeader.ty
  M := ReqHeaderC
  ro l m := iprop(∃ c, reqHeaderRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := reqHeaderStrOk m
  wire m bs := reqHeaderDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.RequestHeader))
  dec l m := iprop(∃ c, reqHeaderOwnC l c ∗ ⌜id c = m⌝)
  C := ReqHeaderC
  roC := reqHeaderRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(reqHeaderSchema, c.uf)]
  size := reqHeaderSize
  tree := reqHeaderTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold reqHeaderRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := reqHeaderOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`RequestHeader`'s encoder**: `reqHeaderEnc`, whose `enc_ok` is the round trip with `reqHeaderEnc_length` (a
theorem: no axiom). -/
def pbReqHeaderC : PbTypeC GF where
  data := pbReqHeaderM
  encd := { enc := reqHeaderEnc
            enc_ok := fun c hm hu hs => by
              have hl := reqHeaderEnc_length c
              have hs' : reqHeaderSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show reqHeaderDecodeC (reqHeaderEnc c) = some c
              exact reqHeaderDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`RequestHeader`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbReqHeaderO : PbOwned (pbReqHeaderC (GF := GF)) where
  ownC := reqHeaderOwnC
  ownCFresh l c := reqHeaderOwnAt l c (cacheStore (reqHeaderSize c))
  anyC := reqHeaderAny

@[simp] theorem pbEncC_pbReqHeaderC (c : ReqHeaderC) : pbEncC (pbReqHeaderC (GF := GF)) c = reqHeaderEnc c := rfl
@[simp] theorem pbReqHeaderC_ty : (pbReqHeaderC (GF := GF)).data.ty = etcdserverpb.RequestHeader.ty := rfl
@[simp] theorem pbReqHeaderC_roC : (pbReqHeaderC (GF := GF)).data.roC = reqHeaderRoC := rfl
@[simp] theorem pbReqHeaderC_size : (pbReqHeaderC (GF := GF)).data.size = reqHeaderSize := rfl
@[simp] theorem pbReqHeaderC_decC (l : Loc) (c : ReqHeaderC) :
    (pbReqHeaderC (GF := GF)).data.decC l c = reqHeaderOwnC l c := rfl
@[simp] theorem pbReqHeaderC_blank (l : Loc) :
    (pbReqHeaderC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.RequestHeader)) := rfl
theorem pbReqHeaderC_marshals (c : ReqHeaderC) :
    (pbReqHeaderC (GF := GF)).data.marshals ((pbReqHeaderC (GF := GF)).data.modelOf c) ↔
      reqHeaderStrOk c := .rfl
theorem pbReqHeaderC_ufValid (c : ReqHeaderC) :
    (pbReqHeaderC (GF := GF)).data.ufValid c ↔ ufWire reqHeaderSchema c.uf := by
  simp [PbModelC.ufValid, pbReqHeaderC, pbReqHeaderM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `RequestHeader`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem reqHeaderOwnC_intro (l : Loc) (v : etcdserverpb.RequestHeader) (du : DFrac)
    (uf : List w8) (hu : ufWire reqHeaderSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      reqHeaderOwnC (GF := GF) l
        ⟨v.ID', v.Username', v.AuthRevision', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold reqHeaderOwnC reqHeaderOwnAt reqHeaderOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, rfl, rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem reqHeaderOwnC_any (l : Loc) (c : ReqHeaderC) : reqHeaderOwnC (GF := GF) l c ⊢ reqHeaderAny l := by
  unfold reqHeaderOwnC reqHeaderOwnAt reqHeaderAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem reqHeaderOwnC_uf (l : Loc) (c : ReqHeaderC) :
    reqHeaderOwnC (GF := GF) l c ⊢ ⌜ufWire reqHeaderSchema c.uf⌝ := by
  unfold reqHeaderOwnC reqHeaderOwnAt reqHeaderOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2.2.2

open Iris.ProofMode in
theorem reqHeaderOwnAt_ownC (l : Loc) (c : ReqHeaderC) (sc : w32) :
    reqHeaderOwnAt (GF := GF) l c sc ⊢ reqHeaderOwnC l c := by
  unfold reqHeaderOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*RequestHeader` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def reqHeaderDecSt (l : Loc) (c : ReqHeaderC) : IProp GF :=
  iprop(∃ v : etcdserverpb.RequestHeader,
    l ↦ v ∗ ⌜v.ID' = c.id ∧ v.Username' = c.username ∧ v.AuthRevision' = c.authRevision⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem reqHeaderDecSt_own (l : Loc) (c : ReqHeaderC) (hu : ufWire reqHeaderSchema c.uf) :
    reqHeaderDecSt (GF := GF) l c ⊢ reqHeaderOwnC l c := by
  unfold reqHeaderDecSt reqHeaderOwnC reqHeaderOwnAt reqHeaderOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs.1, Hs.2.1, Hs.2.2, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem reqHeaderDecSt_any (l : Loc) (c : ReqHeaderC) : reqHeaderDecSt (GF := GF) l c ⊢ reqHeaderAny l := by
  unfold reqHeaderDecSt reqHeaderAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
