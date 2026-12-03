/-
`(*etcdserverpb.AuthRoleGrantPermissionResponse).PbModelSize(cached)` (#37 S4.3 batch D, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbAuthRoleGrantPermissionResponse.lean`'s header).

- `spec`, on a frozen `AuthRoleGrantPermissionResponse` (`authRoleGrantPermissionRespRoC`): uncached, the size, and the message fresh for good
  (`authRoleGrantPermissionRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `AuthRoleGrantPermissionResponse` (`authRoleGrantPermissionRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGrantPermissionResponse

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
abbrev AuthRoleGrantPermissionResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AuthRoleGrantPermissionRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authRoleGrantPermissionRespRoC (GF := GF) l c ∗
      (if fr then authRoleGrantPermissionRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleGrantPermissionResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜authRoleGrantPermissionRespSize c < 2 ^ 63 → sint.Z n = authRoleGrantPermissionRespSize c⌝ ∗
      (⌜cached = false ∧ authRoleGrantPermissionRespSize c < 2 ^ 63⌝ -∗ authRoleGrantPermissionRespFresh l c) }}

/-- See the file header. -/
abbrev AuthRoleGrantPermissionResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AuthRoleGrantPermissionRespC) (sc : w32) (ph : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authRoleGrantPermissionRespOwnP (GF := GF) l c sc ph ∗
      (if cached then ⌜sc = cacheStore (authRoleGrantPermissionRespSize c)⌝ ∗ authRoleGrantPermissionRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleGrantPermissionResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, authRoleGrantPermissionRespOwnP l c sc' ph ∗
      ⌜authRoleGrantPermissionRespSize c < 2 ^ 63 → sint.Z n = authRoleGrantPermissionRespSize c ∧ sc' = cacheStore (authRoleGrantPermissionRespSize c)⌝ ∗
      (⌜authRoleGrantPermissionRespSize c < 2 ^ 63⌝ -∗ authRoleGrantPermissionRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
