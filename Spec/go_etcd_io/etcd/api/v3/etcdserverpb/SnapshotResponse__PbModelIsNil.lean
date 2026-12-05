/-
`(*etcdserverpb.SnapshotResponse).PbModelIsNil()` (#37 S4.3 batch I, `LeaseGrantResponse`'s with its `TTL` the bytes `Blob`): whether the receiver is nil. Lean-first.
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
abbrev SnapshotResponse.PbModelIsNil.spec : Prop :=
  ∀ (l : Loc),
  {{ (True : IProp GF) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.SnapshotResponse.ty @!! go!"PbModelIsNil")) (Val #()))
  {{ RET #(decide (l = null)); True }}

end spec

end EtcdGrove
end Perennial
