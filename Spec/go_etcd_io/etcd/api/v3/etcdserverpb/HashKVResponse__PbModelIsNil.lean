/-
`(*etcdserverpb.HashKVResponse).PbModelIsNil()` (#37 S4.3 batch I, by the S4.1 recipe): whether the receiver is nil. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashKVResponse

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
abbrev HashKVResponse.PbModelIsNil.spec : Prop :=
  ∀ (l : Loc),
  {{ (True : IProp GF) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.HashKVResponse.ty @!! go!"PbModelIsNil")) (Val #()))
  {{ RET #(decide (l = null)); True }}

end spec

end EtcdGrove
end Perennial
