/-
`(*etcdserverpb.DowngradeInfo).PbModelReset()` (#37 S4.3 batch I, `DowngradeRequest`'s with a `bool` for its enum; `proto.Reset`): `*m = DowngradeInfo{}`, on an owned
message in any state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeInfo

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
abbrev DowngradeInfo.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ downgradeInfoAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DowngradeInfo.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val etcdserverpb.DowngradeInfo) }}

end spec

end EtcdGrove
end Perennial
