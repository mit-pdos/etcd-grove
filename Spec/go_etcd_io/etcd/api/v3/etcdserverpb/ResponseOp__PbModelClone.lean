/-
`(*etcdserverpb.ResponseOp).PbModelClone()` (#37 S4.3 batch E): a frozen `ResponseOp` (or nil) cloned: a new
owned one holding its content (`respOpOwnC`), its sub-messages frozen. Lean-first.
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
abbrev ResponseOp.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : RespOpC),
  {{ (⌜l = null⌝ ∨ respOpRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.ResponseOp.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp.ty) #l'⌝ ∗
        respOpOwnC l' c }}

end spec

end EtcdGrove
end Perennial
