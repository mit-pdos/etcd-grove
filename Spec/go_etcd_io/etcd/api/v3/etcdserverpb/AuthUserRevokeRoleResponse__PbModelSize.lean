/-
`(*etcdserverpb.AuthUserRevokeRoleResponse).PbModelSize(cached)` (#37 S4.3 batch D, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbAuthUserRevokeRoleResponse.lean`'s header).

- `spec`, on a frozen `AuthUserRevokeRoleResponse` (`authUserRevokeRoleRespRoC`): uncached, the size, and the message fresh for good
  (`authUserRevokeRoleRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `AuthUserRevokeRoleResponse` (`authUserRevokeRoleRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserRevokeRoleResponse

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
abbrev AuthUserRevokeRoleResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserRevokeRoleRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authUserRevokeRoleRespRoC (GF := GF) l c ∗
      (if fr then authUserRevokeRoleRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserRevokeRoleResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜authUserRevokeRoleRespSize c < 2 ^ 63 → sint.Z n = authUserRevokeRoleRespSize c⌝ ∗
      (⌜cached = false ∧ authUserRevokeRoleRespSize c < 2 ^ 63⌝ -∗ authUserRevokeRoleRespFresh l c) }}

/-- See the file header. -/
abbrev AuthUserRevokeRoleResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AuthUserRevokeRoleRespC) (sc : w32) (ph : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authUserRevokeRoleRespOwnP (GF := GF) l c sc ph ∗
      (if cached then ⌜sc = cacheStore (authUserRevokeRoleRespSize c)⌝ ∗ authUserRevokeRoleRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserRevokeRoleResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, authUserRevokeRoleRespOwnP l c sc' ph ∗
      ⌜authUserRevokeRoleRespSize c < 2 ^ 63 → sint.Z n = authUserRevokeRoleRespSize c ∧ sc' = cacheStore (authUserRevokeRoleRespSize c)⌝ ∗
      (⌜authUserRevokeRoleRespSize c < 2 ^ 63⌝ -∗ authUserRevokeRoleRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
