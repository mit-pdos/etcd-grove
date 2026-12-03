/-
`(*etcdserverpb.AuthRoleRevokePermissionResponse).PbModelSize(cached)` (#37 S4.3 batch D, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbAuthRoleRevokePermissionResponse.lean`'s header).

- `spec`, on a frozen `AuthRoleRevokePermissionResponse` (`authRoleRevokePermissionRespRoC`): uncached, the size, and the message fresh for good
  (`authRoleRevokePermissionRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `AuthRoleRevokePermissionResponse` (`authRoleRevokePermissionRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleRevokePermissionResponse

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
abbrev AuthRoleRevokePermissionResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AuthRoleRevokePermissionRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authRoleRevokePermissionRespRoC (GF := GF) l c ∗
      (if fr then authRoleRevokePermissionRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleRevokePermissionResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜authRoleRevokePermissionRespSize c < 2 ^ 63 → sint.Z n = authRoleRevokePermissionRespSize c⌝ ∗
      (⌜cached = false ∧ authRoleRevokePermissionRespSize c < 2 ^ 63⌝ -∗ authRoleRevokePermissionRespFresh l c) }}

/-- See the file header. -/
abbrev AuthRoleRevokePermissionResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AuthRoleRevokePermissionRespC) (sc : w32) (ph : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authRoleRevokePermissionRespOwnP (GF := GF) l c sc ph ∗
      (if cached then ⌜sc = cacheStore (authRoleRevokePermissionRespSize c)⌝ ∗ authRoleRevokePermissionRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleRevokePermissionResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, authRoleRevokePermissionRespOwnP l c sc' ph ∗
      ⌜authRoleRevokePermissionRespSize c < 2 ^ 63 → sint.Z n = authRoleRevokePermissionRespSize c ∧ sc' = cacheStore (authRoleRevokePermissionRespSize c)⌝ ∗
      (⌜authRoleRevokePermissionRespSize c < 2 ^ 63⌝ -∗ authRoleRevokePermissionRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
