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


open Iris.ProofMode in
/-- **A header with its fields held (at any fractions) and its hidden cells in protobuf's invariant, frozen**
(#81 (b), 2026-12-05: the lease handlers' filled headers, `v3rpc.hdrFilled`'s ids with the answer's revision). -/
theorem hdrRoC_of_cells (h : Loc) (hn : h ≠ null) (cid mid rv t ld : w64) (d1 d2 d3 d4 d5 : DFrac)
    (u : List w8) (hu : ufWire respHeaderSchema u) :
    (structFieldRef etcdserverpb.ResponseHeader go!"ClusterId" h ↦{d1} cid ∗
      structFieldRef etcdserverpb.ResponseHeader go!"MemberId" h ↦{d2} mid ∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦{d3} rv ∗
      structFieldRef etcdserverpb.ResponseHeader go!"RaftTerm" h ↦{d4} t ∗
      structFieldRef etcdserverpb.ResponseHeader go!"LeaderId" h ↦{d5} ld ∗
      pbMsg etcdserverpb.ResponseHeader h u : IProp GF) ⊢
      |==> hdrRoC h ⟨cid, mid, rv, t, ld, u⟩ := by
  iintro ⟨H1, H2, H3, H4, H5, #Hp⟩
  imod (typedPointsto_dfractional (GF := GF) _ cid).dfractional_persist _ $$ H1 with #H1
  imod (typedPointsto_dfractional (GF := GF) _ mid).dfractional_persist _ $$ H2 with #H2
  imod (typedPointsto_dfractional (GF := GF) _ rv).dfractional_persist _ $$ H3 with #H3
  imod (typedPointsto_dfractional (GF := GF) _ t).dfractional_persist _ $$ H4 with #H4
  imod (typedPointsto_dfractional (GF := GF) _ ld).dfractional_persist _ $$ H5 with #H5
  imodintro
  unfold hdrRoC hdrCells hdrFields
  isplitr
  · ipureintro; exact hn
  iframe H1 H2 H3 H4 H5 Hp
  ipureintro; exact hu

end defs

end EtcdGrove
end Perennial
