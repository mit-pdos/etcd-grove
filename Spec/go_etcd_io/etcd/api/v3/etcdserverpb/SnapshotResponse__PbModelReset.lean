/-
`(*etcdserverpb.SnapshotResponse).PbModelReset()` (#37 S4.3 batch I, `LeaseGrantResponse`'s with its `TTL` the bytes `Blob`; `proto.Reset`): `*m = SnapshotResponse{}`, on an owned
message in any state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSnapshotResponse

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
abbrev SnapshotResponse.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ snapshotRespAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.SnapshotResponse.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val etcdserverpb.SnapshotResponse) }}

end spec

end EtcdGrove
end Perennial
