/-
`(*etcdserverpb.TxnRequest).PbModelClone()` (#37 S4.3 batch E): a frozen `TxnRequest` (or nil) cloned: a new
owned one holding its content (`txnReqOwnC`), its sub-messages frozen. Lean-first.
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
abbrev TxnRequest.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (t : TxnReqC),
  {{ (⌜l = null⌝ ∨ txnReqRoC (GF := GF) l t) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.TxnRequest.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.TxnRequest.ty) #l'⌝ ∗
        txnReqOwnC l' t }}

end spec

end EtcdGrove
end Perennial
