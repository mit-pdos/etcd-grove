/-
**The etcd replies' models read off their protobuf contents** (#81 K-a2, step S6 preparation, 2026-12-04):
the pure maps from the instances' content records to the grpc models' records (`hdrMOfC`: a
`ResponseHeader`'s content to `HdrM`; `kvOfC`: a `KeyValue`'s to `EtcdKv`), and the laws that read the old
models' frozen fields off the instances' frozen sub-messages (`optHdr_hdrFull`, `kvRoC_kvIs`,
`kvsRoC_kvsIs`): what the restated replies' `recv ⊢ old recv` lemmas use (`KVRespCodec.lean`,
`LeaseRespCodec.lean`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

/-- **A `ResponseHeader`'s model, read off its content** (its unknown fields dropped). -/
def hdrMOfC (h : HdrC) : HdrM := ⟨h.clusterId, h.memberId, h.revision, h.raftTerm, h.leaderId⟩

/-- **The header model of an optional `ResponseHeader`** (the empty header's if absent; the restated
replies' `recv` says it is present). -/
def optHdrM (o : Option HdrC) : HdrM := hdrMOfC (o.getD hdrEmpty)

/-- **A `KeyValue`'s model, read off its content.** -/
def kvOfC (k : KvC) : EtcdKv := ⟨k.key, k.createRevision, k.modRevision, k.version, k.value, k.lease⟩

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- **A present frozen header holds its model's fields** (`hdrFull`, the old replies' header). -/
theorem optHdr_hdrFull (ph : Loc) (oh : Option HdrC) (hs : oh.isSome = true) :
    optHdr (GF := GF) ph oh ⊢ hdrFull ph (optHdrM oh) := by
  cases oh with
  | none => cases hs
  | some h =>
    simp only [optHdr, optHdrM, Option.getD_some]
    unfold hdrRoC hdrCells hdrFields hdrFull hdrMOfC
    iintro ⟨%Hn, ⟨#H1, #H2, #H3, #H4, #H5⟩, -, -⟩
    isplitr
    · ipureintro; exact Hn
    iframe H1 H2 H3 H4 H5

open Iris.ProofMode in
/-- **A frozen `KeyValue` holds its model** (`txn.kvIs`, the old replies' key-values). -/
theorem kvRoC_kvIs (p : Loc) (k : KvC) : kvRoC (GF := GF) p k ⊢ txn.kvIs p (kvOfC k) := by
  unfold kvRoC kvCells kvFields txn.kvIs kvOfC
  iintro ⟨%Hn, ⟨%ks, %vs, ⟨#H1, #H2, #H3, #H4, #H5, #H6⟩, #Hk, #Hv⟩, -, -⟩
  iexists ks, vs
  iframe H1 H2 H3 H4 H5 H6 Hk Hv
  ipureintro; exact Hn

open Iris.ProofMode in
/-- **Frozen `KeyValue`s hold their models, in order** (`txn.kvsIs`). -/
theorem kvsRoC_kvsIs (ps : List Loc) (ks : List KvC) :
    ([∗list] p;k ∈ ps;ks, kvRoC (GF := GF) p k) ⊢ txn.kvsIs ps (ks.map kvOfC) := by
  iintro #H
  ihave %Hl := BigSepL2.bigSepL2_length $$ H
  unfold txn.kvsIs
  isplitr
  · ipureintro; rw [List.length_map]; exact Hl
  imodintro
  iintro %i %p %v %Hp %Hv
  rw [List.getElem?_map] at Hv
  cases hk : ks[i]? with
  | none => rw [hk] at Hv; cases Hv
  | some k =>
    rw [hk] at Hv
    simp only [Option.map, Option.some.injEq] at Hv
    subst Hv
    ihave Hk := (BigSepL2.bigSepL2_lookup Hp hk) $$ H
    iapply kvRoC_kvIs
    iexact Hk

end defs

end EtcdGrove
end Perennial
