/-
`(*etcdserverpb.RequestHeader).PbModelReset()` (#37 IRR step 1, `DowngradeRequest`'s with its enum a `uint64` and a `uint64` field 3; `proto.Reset`): `*m = RequestHeader{}`, on an owned
message in any state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRequestHeader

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
abbrev RequestHeader.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ reqHeaderAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.RequestHeader.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val etcdserverpb.RequestHeader) }}

end spec

end EtcdGrove
end Perennial
