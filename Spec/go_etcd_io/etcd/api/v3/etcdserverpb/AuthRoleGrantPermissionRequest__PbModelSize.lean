/-
`(*etcdserverpb.AuthRoleGrantPermissionRequest).PbModelSize(cached)` (#37 S4.3 batch H, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbAuthRoleGrantPermissionRequest.lean`'s header).

- `spec`, on a frozen `AuthRoleGrantPermissionRequest` (`authRoleGrantPermissionReqRoC`): uncached, the size, and the message fresh for good
  (`authRoleGrantPermissionReqFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `AuthRoleGrantPermissionRequest` (`authRoleGrantPermissionReqOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGrantPermissionRequest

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
abbrev AuthRoleGrantPermissionRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AuthRoleGrantPermissionReqC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authRoleGrantPermissionReqRoC (GF := GF) l c ∗
      (if fr then authRoleGrantPermissionReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleGrantPermissionRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜authRoleGrantPermissionReqSize c < 2 ^ 63 → sint.Z n = authRoleGrantPermissionReqSize c⌝ ∗
      (⌜cached = false ∧ authRoleGrantPermissionReqSize c < 2 ^ 63⌝ -∗ authRoleGrantPermissionReqFresh l c) }}

/-- See the file header. -/
abbrev AuthRoleGrantPermissionRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AuthRoleGrantPermissionReqC) (sc : w32) (po : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authRoleGrantPermissionReqOwnP (GF := GF) l c sc po ∗
      (if cached then ⌜sc = cacheStore (authRoleGrantPermissionReqSize c)⌝ ∗ authRoleGrantPermissionReqSubFresh po c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleGrantPermissionRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, authRoleGrantPermissionReqOwnP l c sc' po ∗
      ⌜authRoleGrantPermissionReqSize c < 2 ^ 63 → sint.Z n = authRoleGrantPermissionReqSize c ∧ sc' = cacheStore (authRoleGrantPermissionReqSize c)⌝ ∗
      (⌜authRoleGrantPermissionReqSize c < 2 ^ 63⌝ -∗ authRoleGrantPermissionReqSubFresh po c) }}

end spec

end EtcdGrove
end Perennial
