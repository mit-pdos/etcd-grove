/-
`(*etcdserverpb.InternalAuthenticateRequest).PbModelReset()` (#37 IRR step 1, 2026-12-04, by the S4.1 recipe; `proto.Reset`): `*m = InternalAuthenticateRequest{}`, on an owned
message in any state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalAuthenticateRequest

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
abbrev InternalAuthenticateRequest.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ internalAuthReqAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.InternalAuthenticateRequest.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val etcdserverpb.InternalAuthenticateRequest) }}

end spec

end EtcdGrove
end Perennial
