/-
**`mvccpb.KeyValue` as a protobuf message type at its wire content** (2026-12-28; as `authpb.Permission`'s,
`authpb/PbPermission.lean`): `PbKeyValue.lean`'s frozen and decoded objects as a `PbModelC` (its model its content),
its encoder and `PbTypeC` instance `pbKvC`, and its owned predicates. With it the backend's stored key-values are
encoded and decoded by proved specs (`proto.Marshal`, `proto.Unmarshal` of a `KeyValue`; axioms until then).

- **Owned** (`kvOwnAt l q c sc`): the struct at `1` with the slices, `state` and fractions `q` gives, its bytes
  fields' and unknown fields' bytes `c`'s at those fractions, its size cache `sc`.
- `pbKvOAt q`: `PbOwned` at a fixed `q`, so that `proto.MarshalPbOwnedM` gives its caller its own slices back;
  `pbKvO`: at any.
- **Decoded** (`kvDecC l c`): `kvDecSt`, its unknown fields valid.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbKeyValue
public import Proof.google_golang_org.protobuf.proto.PbOwned

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- What an owned `*KeyValue` holds beside its content: its `state`, its slices, and the fractions of their bytes. -/
structure KvOwnSl where
  st : google_golang_org.protobuf.internal.impl.MessageState
  ks : GoSlice
  vs : GoSlice
  us : GoSlice
  dk : DFrac
  dv : DFrac
  du : DFrac

/-- **An owned `*KeyValue` holding `c`, its size cache `sc`** (see the file header). -/
def kvOwnAt (l : Loc) (q : KvOwnSl) (c : KvC) (sc : w32) : IProp GF :=
  iprop(l ↦ (mvccpb.KeyValue.mk q.st q.ks c.createRevision c.modRevision c.version q.vs c.lease q.us sc) ∗
    q.ks ↦*{q.dk} c.key ∗ q.vs ↦*{q.dv} c.value ∗ q.us ↦*{q.du} c.uf ∗ ⌜ufWire kvSchema c.uf⌝)

/-- Any owned `*KeyValue` (`PbOwned`'s `anyC`). -/
def kvAny (l : Loc) : IProp GF := iprop(∃ v : mvccpb.KeyValue, l ↦ v)

/-- **A decoded `*KeyValue` holding `c`**: `kvDecSt`, the unknown fields valid. -/
def kvDecC (l : Loc) (c : KvC) : IProp GF := iprop(kvDecSt l c ∗ ⌜ufWire kvSchema c.uf⌝)

open Iris.ProofMode in
theorem kvDecSt_decC (l : Loc) (c : KvC) (hu : ufWire kvSchema c.uf) :
    kvDecSt (GF := GF) l c ⊢ kvDecC l c := by
  unfold kvDecC
  iintro H
  iframe H
  ipureintro; exact hu

open Iris.ProofMode in
theorem kvDecSt_any (l : Loc) (c : KvC) : kvDecSt (GF := GF) l c ⊢ kvAny l := by
  unfold kvDecSt kvAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
/-- **`KeyValue` at its wire content: the data** (no axiom). Its model is its content. -/
def pbKvM : PbModelC GF where
  ty := mvccpb.KeyValue.ty
  M := KvC
  ro l m := iprop(∃ c, kvRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := kvDecodeInto kvEmpty bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val mvccpb.KeyValue))
  dec l m := iprop(∃ c, kvDecC l c ∗ ⌜id c = m⌝)
  C := KvC
  roC := kvRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(kvSchema, c.uf)]
  size := kvSize
  tree := kvTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold kvRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := kvDecC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`KeyValue`'s encoder**: `kvEnc`, whose `enc_ok` is the round trip with `kvEnc_length` (a theorem: no
axiom). -/
def pbKvC : PbTypeC GF where
  data := pbKvM
  encd := { enc := kvEnc
            enc_ok := fun c _ hu hs => by
              have hl := kvEnc_length c
              have hs' : kvSize c < 2 ^ 63 := hs
              have h1 : c.key.length < 2 ^ 64 := by have := kvSize_key_le c; omega
              have h2 : c.value.length < 2 ^ 64 := by have := kvSize_value_le c; omega
              refine ⟨?_, hl⟩
              show kvDecodeInto kvEmpty (kvEnc c) = some c
              exact kvDecodeInto_enc c (hu _ (List.mem_singleton.2 rfl)) h1 h2 }

/-- **`KeyValue`'s owned predicates at fixed slices** (see the file header). -/
def pbKvOAt (q : KvOwnSl) : PbOwned (pbKvC (GF := GF)) where
  ownC l c := iprop(∃ sc, kvOwnAt l q c sc)
  ownCFresh l c := kvOwnAt l q c (cacheStore (kvSize c))
  anyC := kvAny

/-- **`KeyValue`'s owned predicates** (`PbOwned`). -/
def pbKvO : PbOwned (pbKvC (GF := GF)) where
  ownC l c := iprop(∃ q sc, kvOwnAt l q c sc)
  ownCFresh l c := iprop(∃ q, kvOwnAt l q c (cacheStore (kvSize c)))
  anyC := kvAny

@[simp] theorem pbEncC_pbKvC (c : KvC) : pbEncC (pbKvC (GF := GF)) c = kvEnc c := rfl
@[simp] theorem pbKvC_ty : (pbKvC (GF := GF)).data.ty = mvccpb.KeyValue.ty := rfl
@[simp] theorem pbKvC_roC : (pbKvC (GF := GF)).data.roC = kvRoC := rfl
@[simp] theorem pbKvC_size : (pbKvC (GF := GF)).data.size = kvSize := rfl
@[simp] theorem pbKvC_decC (l : Loc) (c : KvC) : (pbKvC (GF := GF)).data.decC l c = kvDecC l c := rfl
@[simp] theorem pbKvC_blank (l : Loc) :
    (pbKvC (GF := GF)).data.blank l = iprop(l ↦ (zero_val mvccpb.KeyValue)) := rfl
theorem pbKvC_ufValid (c : KvC) : (pbKvC (GF := GF)).data.ufValid c ↔ ufWire kvSchema c.uf := by
  simp [PbModelC.ufValid, pbKvC, pbKvM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
theorem kvOwnAt_any (l : Loc) (q : KvOwnSl) (c : KvC) (sc : w32) : kvOwnAt (GF := GF) l q c sc ⊢ kvAny l := by
  unfold kvOwnAt kvAny
  iintro ⟨Hl, -⟩
  iexists _; iexact Hl

open Iris.ProofMode in
theorem kvOwnAt_uf (l : Loc) (q : KvOwnSl) (c : KvC) (sc : w32) :
    kvOwnAt (GF := GF) l q c sc ⊢ ⌜ufWire kvSchema c.uf⌝ := by
  unfold kvOwnAt
  iintro ⟨-, -, -, -, %H⟩
  ipureintro; exact H

open Iris.ProofMode in
/-- **The decoded message is an owned object.** -/
theorem kvDecC_own (l : Loc) (c : KvC) : kvDecC (GF := GF) l c ⊢ ∃ q sc, kvOwnAt l q c sc := by
  unfold kvDecC kvDecSt kvOwnAt
  iintro ⟨⟨%v, Hl, Hk, Hv, %Hs, Hu, -, -⟩, %Huf⟩
  rcases v with ⟨st, ks, a2, a3, a4, vs, a6, us, sc⟩
  obtain ⟨h2, h3, h4, h6, -⟩ := Hs
  simp only at h2 h3 h4 h6 ⊢
  subst h2 h3 h4 h6
  iexists (KvOwnSl.mk st ks vs us (DFrac.own 1) (DFrac.own 1) (DFrac.own 1)), sc
  iframe
  ipureintro; exact Huf

end defs

end EtcdPb
end EtcdGrove
end Perennial
