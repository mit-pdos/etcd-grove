/-
`(*etcdserverpb.CompactionResponse).PbModelReset()` (#37 S4.3, by the S4.1 recipe; `proto.Reset`): `*m = CompactionResponse{}`, on an owned
message in any state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompactionResponse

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
abbrev CompactionResponse.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ compactRespAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.CompactionResponse.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val etcdserverpb.CompactionResponse) }}

end spec

end EtcdGrove
end Perennial
