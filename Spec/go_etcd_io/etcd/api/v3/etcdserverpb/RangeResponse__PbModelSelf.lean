/-
`(*etcdserverpb.RangeResponse).PbModelSelf()` (`proto.Merge`'s source, the protobuf model): the receiver, as
an `interface{}` of dynamic type `*RangeResponse`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeResponse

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
abbrev RangeResponse.PbModelSelf.spec : Prop :=
  ∀ (l : Loc),
  {{ (True : IProp GF) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.RangeResponse.ty @!! go!"PbModelSelf")) (Val #()))
  {{ RET #(interface.mkOk (go.GoType.PointerType etcdserverpb.RangeResponse.ty) #l); True }}

end spec

end EtcdGrove
end Perennial
