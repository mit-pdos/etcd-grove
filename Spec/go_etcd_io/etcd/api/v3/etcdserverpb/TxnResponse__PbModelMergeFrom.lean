/-
`(*etcdserverpb.TxnResponse).PbModelMergeFrom(src)` (#37 S4.3 batch E): a frozen `src` (or nil) merged into a
`TxnResponse` being decoded (`txnRespDecSt`): `txnRespMergeC`. Mutually recursive with `ResponseOp.PbModelMergeFrom`
(proved together, `ResponseOp__PbModelMergeFrom.lean`, by induction on `src`'s size). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseOwn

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
abbrev TxnResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (t : TxnRespC) (src : Loc) (cs : TxnRespC),
  {{ txnRespDecSt (GF := GF) l t ∗ (⌜src = null⌝ ∨ txnRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); txnRespDecSt l (if src = null then t else txnRespMergeC t cs) }}

end spec

end EtcdGrove
end Perennial
