/-
`(*etcdserverpb.RequestOp).PbModelReset()` (#37 S4.3 batch E): the struct zeroed. Lean-first.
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
abbrev RequestOp.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ reqOpAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.RequestOp.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val etcdserverpb.RequestOp) }}

end spec

end EtcdGrove
end Perennial
