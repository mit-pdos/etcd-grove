/-
`(*etcdserverpb.LeaseCheckpoint).PbModelReset()` (#37 IRR step 1, 2026-12-04, by the S4.1 recipe; `proto.Reset`): `*m = LeaseCheckpoint{}`, on an owned
message in any state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseCheckpoint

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
abbrev LeaseCheckpoint.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ leaseCheckpointAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseCheckpoint.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val etcdserverpb.LeaseCheckpoint) }}

end spec

end EtcdGrove
end Perennial
