/-
**`etcdserverpb.PutRequest` as a protobuf message type at its wire content** (#37 S4.1, 2026-12-03; the
per-type pattern of `walpb.Record`'s `PbRecord.lean` and raft's `Entry`, for a proto3 type without message
fields): its frozen, owned and decoded objects, its `PbModelC` data, encoder and `PbTypeC` instance
`pbPutReqC`, and its owned predicates `pbPutReqO` (`PbOwned`, #37 S4.0). Nothing is registered (there is no registry since #37 S5):
S5 decides registrations; `PbCodecOk pbPutReqC` and `PbOwnedOk pbPutReqC pbPutReqO` are proved
(`PbPutRequestCodecOk.lean`).

- The wire content `PutReqC` and its pure functions are `PbPutRequestWire.lean`'s.
- **Frozen** (`putReqRoC l c`, what `Size`/`Marshal` read of a message handed out): the six visible
  fields `↦□` (`putReqCells`, the carrier of the size cache's flag: `PbLevelCells`), the key's and
  value's bytes `↦*□`, and the hidden fields in raft's generic `pbMsg` (`InvPbCore.lean`: `state` and
  `sizeCache` in an invariant with the flag, the unknown fields frozen). `pbMsg`'s own schema claim is
  `pbSchemaOf PutRequest.ty`, which is `[]` (`PbSchemaEtcd.lean`'s header), so the content's validity at
  `putReqSchema` is a separate conjunct.
- **Owned** (`putReqOwnAt l c sc`, `PbOwned`'s `ownC`/`ownCFresh`): the struct `l ↦ v` at `1`, its
  scalars `c`'s, its key's, value's and unknown fields' bytes at any fractions, its size cache `sc`. A
  client's `&pb.PutRequest{…}` literal is one (`putReqOwnC_intro`); the decoded object (`decC`) is one
  too (the decoder's copies at `1`, its cache anything).
- `blank l` / `anyC l`: the zero struct / any struct, owned (`PbModelReset` writes the whole struct).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire
public import Proof.go_etcd_io.raft.v3.InvPbCore
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import GeneratedProof.go_etcd_io.etcd.api.v3.etcdserverpb

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.PutRequest :=
  ⟨etcdserverpb.PutRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*PutRequest`'s six visible fields at `dq`**, the key and value slices `ks`, `vs`, the scalars
`c`'s. -/
def putReqFields (l : Loc) (dq : DFrac) (ks vs : GoSlice) (c : PutReqC) : IProp GF :=
  iprop(l.[etcdserverpb.PutRequest, go!"Key"] ↦{dq} ks ∗
    l.[etcdserverpb.PutRequest, go!"Value"] ↦{dq} vs ∗
    l.[etcdserverpb.PutRequest, go!"Lease"] ↦{dq} c.lease ∗
    l.[etcdserverpb.PutRequest, go!"PrevKv"] ↦{dq} c.prevKv ∗
    l.[etcdserverpb.PutRequest, go!"IgnoreValue"] ↦{dq} c.ignoreValue ∗
    l.[etcdserverpb.PutRequest, go!"IgnoreLease"] ↦{dq} c.ignoreLease)

/-- **The visible fields frozen at `c`'s** (`putReqRoC` without the hidden fields): the carrier of the
size cache's flag. -/
def putReqCells (l : Loc) (c : PutReqC) : IProp GF :=
  iprop(∃ ks vs : GoSlice, putReqFields l DFrac.discard ks vs c ∗ ks ↦*□ c.key ∗ vs ↦*□ c.value)

instance putReqFields_persistent (l : Loc) (ks vs : GoSlice) (c : PutReqC) :
    Persistent (putReqFields (GF := GF) l DFrac.discard ks vs c) := by
  unfold putReqFields; infer_instance

instance putReqCells_persistent (l : Loc) (c : PutReqC) : Persistent (putReqCells (GF := GF) l c) := by
  unfold putReqCells; infer_instance

instance putReqCells_timeless (l : Loc) (c : PutReqC) : Timeless (putReqCells (GF := GF) l c) := by
  unfold putReqCells putReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem putReqCells_agree (l : Loc) (c1 c2 : PutReqC) :
    putReqCells (GF := GF) l c1 ⊢ putReqCells l c2 -∗
      ⌜c1.key = c2.key ∧ c1.value = c2.value ∧ c1.lease = c2.lease ∧ c1.prevKv = c2.prevKv ∧
        c1.ignoreValue = c2.ignoreValue ∧ c1.ignoreLease = c2.ignoreLease⌝ := by
  unfold putReqCells putReqFields
  iintro ⟨%ks, %vs, ⟨HK, HV, HL, HP, HI, HJ⟩, Hk, Hv⟩ ⟨%ks', %vs', ⟨HK', HV', HL', HP', HI', HJ'⟩, Hk', Hv'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HK HK'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HV HV'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HL HL'
  ihave %h4 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  ihave %h5 := typedPointsto_agree_wand _ _ _ _ _ $$ HI HI'
  ihave %h6 := typedPointsto_agree_wand _ _ _ _ _ $$ HJ HJ'
  subst h1 h2
  ihave %e1 := ownSlice_agree _ _ _ _ _ $$ Hk Hk'
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ Hv Hv'
  ipureintro; exact ⟨e1, e2, h3, h4, h5, h6⟩

theorem putReqSize_congr (c1 c2 : PutReqC)
    (h : c1.key = c2.key ∧ c1.value = c2.value ∧ c1.lease = c2.lease ∧ c1.prevKv = c2.prevKv ∧
      c1.ignoreValue = c2.ignoreValue ∧ c1.ignoreLease = c2.ignoreLease)
    (hu : c1.uf = c2.uf) : putReqSize c1 = putReqSize c2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold putReqSize
  rw [h1, h2, h3, h4, h5, h6, hu]

end defs

open Iris.ProofMode in
/-- **`PutRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields
`uf`. -/
instance pbLevelCells_putReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.PutRequest where
  cells l uf n := iprop(∃ c : PutReqC, putReqCells l c ∗ ⌜c.uf = uf ∧ putReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := putReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact putReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_putReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.PutRequest l uf n =
      iprop(∃ c : PutReqC, putReqCells l c ∗ ⌜c.uf = uf ∧ putReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*PutRequest` holding exactly `c`** (see the file header). -/
def putReqRoC (l : Loc) (c : PutReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ putReqCells l c ∗ pbMsg etcdserverpb.PutRequest l c.uf ∗
    ⌜ufWire putReqSchema c.uf⌝)

instance putReqRoC_persistent (l : Loc) (c : PutReqC) : Persistent (putReqRoC (GF := GF) l c) := by
  unfold putReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbPutReqC`'s `PbCodecOk` witness): its flag set to the size. -/
def putReqFresh (l : Loc) (c : PutReqC) : IProp GF :=
  pbFresh etcdserverpb.PutRequest l c.uf (putReqSize c)

instance putReqFresh_persistent (l : Loc) (c : PutReqC) : Persistent (putReqFresh (GF := GF) l c) := by
  unfold putReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `PutRequest`'s visible fields are its carrier at its size. -/
theorem putReqRoC_cells (l : Loc) (c : PutReqC) :
    putReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.PutRequest l c.uf (putReqSize c) := by
  rw [pbCells_putReq]
  unfold putReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the key's, value's and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def putReqOwnV (v : etcdserverpb.PutRequest) (c : PutReqC) : IProp GF :=
  iprop((∃ dk, v.Key' ↦*{dk} c.key) ∗ (∃ dv, v.Value' ↦*{dv} c.value) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Lease' = c.lease ∧ v.PrevKv' = c.prevKv ∧ v.IgnoreValue' = c.ignoreValue ∧
      v.IgnoreLease' = c.ignoreLease ∧ ufWire putReqSchema c.uf⌝)

/-- **An owned `*PutRequest` holding `c`, its size cache `sc`** (see the file header). -/
def putReqOwnAt (l : Loc) (c : PutReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.PutRequest, l ↦ v ∗ putReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*PutRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def putReqOwnC (l : Loc) (c : PutReqC) : IProp GF := iprop(∃ sc, putReqOwnAt l c sc)

/-- Any owned `*PutRequest` (`PbOwned`'s `anyC`). -/
def putReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.PutRequest, l ↦ v)

/-- **The store of a `PutRequest`** (`Store.lean`): each `bytes` field `nil` if empty. -/
def putReqTree (m : PutReqM) : VTree :=
  .strct etcdserverpb.PutRequest.ty
    [(go!"Key", go.GoType.SliceType go.byte), (go!"Value", go.GoType.SliceType go.byte),
     (go!"Lease", go.int64), (go!"PrevKv", go.bool), (go!"IgnoreValue", go.bool),
     (go!"IgnoreLease", go.bool)]
    [bytesTree go.byte m.key, bytesTree go.byte m.value, .leaf #m.lease, .leaf #m.prevKv,
     .leaf #m.ignoreValue, .leaf #m.ignoreLease]

open Iris.ProofMode in
/-- **`PutRequest` at its wire content: the data** (no axiom). -/
def pbPutReqM : PbModelC GF where
  ty := etcdserverpb.PutRequest.ty
  M := PutReqM
  ro l m := iprop(∃ c, putReqRoC l c ∗ ⌜c.model = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := putReqDecode bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.PutRequest))
  dec l m := iprop(∃ c, putReqOwnC l c ∗ ⌜c.model = m⌝)
  C := PutReqC
  roC := putReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := PutReqC.model
  levels c := [(putReqSchema, c.uf)]
  size := putReqSize
  tree := putReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold putReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := putReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`PutRequest`'s encoder**: `putReqEnc`, whose `enc_ok` is the round trip with
`putReqEnc_length` (a theorem: no axiom). -/
def pbPutReqC : PbTypeC GF where
  data := pbPutReqM
  encd := { enc := putReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := putReqEnc_length c
              have hs' : putReqSize c < 2 ^ 63 := hs
              have hk : c.key.length < 2 ^ 64 := by have := putReqSize_key_le c; omega
              have hv : c.value.length < 2 ^ 64 := by have := putReqSize_value_le c; omega
              refine ⟨?_, hl⟩
              show putReqDecode (putReqEnc c) = some c.model
              unfold putReqDecode
              rw [putReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hk hv]
              rfl }

/-- **`PutRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbPutReqO : PbOwned (pbPutReqC (GF := GF)) where
  ownC := putReqOwnC
  ownCFresh l c := putReqOwnAt l c (cacheStore (putReqSize c))
  anyC := putReqAny

@[simp] theorem pbEncC_pbPutReqC (c : PutReqC) : pbEncC (pbPutReqC (GF := GF)) c = putReqEnc c := rfl
@[simp] theorem pbPutReqC_ty : (pbPutReqC (GF := GF)).data.ty = etcdserverpb.PutRequest.ty := rfl
@[simp] theorem pbPutReqC_roC : (pbPutReqC (GF := GF)).data.roC = putReqRoC := rfl
@[simp] theorem pbPutReqC_size : (pbPutReqC (GF := GF)).data.size = putReqSize := rfl
@[simp] theorem pbPutReqC_decC (l : Loc) (c : PutReqC) :
    (pbPutReqC (GF := GF)).data.decC l c = putReqOwnC l c := rfl
@[simp] theorem pbPutReqC_blank (l : Loc) :
    (pbPutReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.PutRequest)) := rfl
theorem pbPutReqC_ufValid (c : PutReqC) :
    (pbPutReqC (GF := GF)).data.ufValid c ↔ ufWire putReqSchema c.uf := by
  simp [PbModelC.ufValid, pbPutReqC, pbPutReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `PutRequest`** (`PbOwned`'s `ownC` intro, #37 S4.0's
`ownC_intro`): the struct at `1` holding the key's, value's and unknown fields' slices (a literal's are
nil: `ownSlice_nil`), its scalars, any size cache; the unknown fields valid (`[]` always is). -/
theorem putReqOwnC_intro (l : Loc) (v : etcdserverpb.PutRequest) (dk dv du : DFrac)
    (key value uf : List w8) (hu : ufWire putReqSchema uf) :
    l ↦ v ∗ v.Key' ↦*{dk} key ∗ v.Value' ↦*{dv} value ∗ v.unknownFields' ↦*{du} uf ⊢
      putReqOwnC (GF := GF) l
        ⟨key, value, v.Lease', v.PrevKv', v.IgnoreValue', v.IgnoreLease', uf⟩ := by
  iintro ⟨Hl, Hk, Hv, Hu⟩
  unfold putReqOwnC putReqOwnAt putReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hk Hv Hu]
  · isplitl [Hk]
    · iexists dk; iexact Hk
    isplitl [Hv]
    · iexists dv; iexact Hv
    isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, rfl, rfl, rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem putReqOwnC_any (l : Loc) (c : PutReqC) : putReqOwnC (GF := GF) l c ⊢ putReqAny l := by
  unfold putReqOwnC putReqOwnAt putReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem putReqOwnC_uf (l : Loc) (c : PutReqC) :
    putReqOwnC (GF := GF) l c ⊢ ⌜ufWire putReqSchema c.uf⌝ := by
  unfold putReqOwnC putReqOwnAt putReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, -, -, %H⟩, -⟩
  ipureintro; exact H.2.2.2.2

open Iris.ProofMode in
theorem putReqOwnAt_ownC (l : Loc) (c : PutReqC) (sc : w32) :
    putReqOwnAt (GF := GF) l c sc ⊢ putReqOwnC l c := by
  unfold putReqOwnC
  iintro H; iexists sc; iexact H

end defs2

end EtcdPb
end EtcdGrove
end Perennial
