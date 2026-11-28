/-
`s.RequestID()` (`server.go`; etcd#21401, pr-nocrash follow-up). Lean-first (no Rocq counterpart);
as `EtcdServer__NextRequestID.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `s.RequestID()` (etcd#21401, `server.go`: the unary log interceptor's id): `s.reqIDGen.Next()`, for one
id credit (`idCred`, the id budget), as `NextRequestID`. -/
abbrev EtcdServer.RequestID.spec : Prop :=
  ∀ (s g : Loc) (γi : IdNames) (Φ : w64 → List w8 → GName → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvReqIDGenAddr s ↦□ g ∗ idGen γi g Φ ∗ idCred γi 1 }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"RequestID")) (Val #()))
  {{ (id : w64), RET #id; idFresh γi id }}

end spec

end EtcdGrove
end Perennial
