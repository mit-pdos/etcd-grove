/-
`(*leasepb.Lease).PbModelIsInit()` (the protobuf model's required-field check, pbgen's
`pbmodel_gen.go`): `true` (a `Lease` has no required field). (ax-codec, 2026-12-03.)
Lean-first.
-/
module

public import GeneratedProof.go_etcd_io.etcd.server.v3.lease.leasepb

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasepb.Assumptions]

/-- See the file header. -/
abbrev leasepb.Lease.PbModelIsInit.spec : Prop :=
  ∀ (l : Loc),
  {{ (True : IProp GF) }}
    (App (Val (l @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.leasepb.Lease.ty @!! go!"PbModelIsInit")) (Val #()))
  {{ RET #true; True }}

end spec

end EtcdGrove
end Perennial
