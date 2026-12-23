/-
`(*authpb.User).PbModelReset()` (#91 landing B2, 2026-12-23; `proto.Reset`): `*m = User{}`, on an owned
message in any state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.authpb.PbUser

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
abbrev User.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ authUserAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType authpb.User.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val authpb.User) }}

end spec

end EtcdGrove
end Perennial
