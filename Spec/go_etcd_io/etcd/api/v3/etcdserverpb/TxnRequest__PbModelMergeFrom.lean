/-
`(*etcdserverpb.TxnRequest).PbModelMergeFrom(src)` (#37 S4.3 batch E): a frozen `src` (or nil) merged into a
`TxnRequest` being decoded (`txnReqDecSt`): `txnReqMergeC`. Mutually recursive with `RequestOp.PbModelMergeFrom`
(proved together, `RequestOp__PbModelMergeFrom.lean`, by induction on `src`'s size). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestOwn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev TxnRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (t : TxnReqC) (src : Loc) (cs : TxnReqC),
  {{ txnReqDecSt (GF := GF) l t ∗ (⌜src = null⌝ ∨ txnReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); txnReqDecSt l (if src = null then t else txnReqMergeC t cs) }}

end spec

end EtcdGrove
end Perennial
