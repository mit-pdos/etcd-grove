/-
`(*authpb.Permission).PbModelReset()` (#37 S4.3, by the S4.1 recipe; `proto.Reset`): `*m = Permission{}`, on an owned
message in any state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.authpb.PbPermission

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
abbrev Permission.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ permAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType authpb.Permission.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val authpb.Permission) }}

end spec

end EtcdGrove
end Perennial
