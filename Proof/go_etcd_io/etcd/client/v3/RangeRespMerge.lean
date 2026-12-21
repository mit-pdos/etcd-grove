/-
**A merged `RangeResponse` as the client reads it** (#101 item 7, 2026-12-21: the streamed `Get`'s
`GetStreamToGetResponse` returns the `RangeResponse` it merged the chunks into, `proto.Merge`'s destination
`rangeRespDecSt`, `etcdserverpb/PbRangeResponseMerge.lean`): with valid unknown fields and a header, it is the
restated reply's decoded form (`rangeRespRecvU_recv`, `RangeRespCodec.lean`: `rangeRespRecv` and the `Kvs` slice's
cells owned, the key-values read-only, `txn.kvsIs`) at its content's model, by the instance's read law
(`rangeRespDecSt_read`). Not the unary `Get`'s `rangeRespMsgO`: since ns100-kvo (77e759e51c9) that holds the
key-values' `Key` fields owned (`client.kvsIsK`), which the instance's frozen key-values (`kvRoC`) do not give.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.RangeRespCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeResponseMerge

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- **A merge destination with a header is the decoded reply at its content's model** (see the file header). -/
theorem rangeRespDecSt_recv (l : Loc) (c : EtcdPb.RangeRespC) (hu : EtcdPb.rangeRespUfValid c)
    (hh : c.header.isSome = true) (E : CoPset) :
    EtcdPb.rangeRespDecSt (GF := GF) l c ⊢ |={E}=> rangeRespRecv l (rangeRespToM c) ∗
      ∃ (sl : GoSlice) (ps : List Loc), structFieldRef etcdserverpb.RangeResponse go!"Kvs" l ↦□ sl ∗
        sl ↦* ps ∗ txn.kvsIs ps (rangeRespToM c).kvs := by
  iintro H
  imod (EtcdPb.rangeRespDecSt_read l c hu E) $$ H with ⟨#Hr, Hk⟩
  ihave %Hn : ⌜l ≠ null⌝ $$ [Hr]
  · iunfold EtcdPb.rangeRespRest at Hr
    icases Hr with ⟨%H, -⟩
    ipureintro; exact H
  ihave H2 := rangeRespRecvU_recv l (rangeRespToM c) $$ [Hk]
  · isplitr
    · unfold rangeRespRecvU; ipureintro; exact Hn
    unfold rangeRespRecvOwnU
    iexists c
    iframe Hr Hk
    ipureintro; exact ⟨rfl, hh⟩
  imodintro
  iexact H2

end defs

end EtcdGrove
end Perennial
