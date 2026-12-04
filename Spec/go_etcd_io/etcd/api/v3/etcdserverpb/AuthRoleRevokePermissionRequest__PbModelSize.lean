/-
`(*etcdserverpb.AuthRoleRevokePermissionRequest).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.3, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `AuthRoleRevokePermissionRequest` holding exactly `c` (`authRoleRevokePermissionReqRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`authRoleRevokePermissionReqSize`, the length of `authRoleRevokePermissionReqEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`authRoleRevokePermissionReqFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `authRoleRevokePermissionReqFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `AuthRoleRevokePermissionRequest` holding `c` with the cache `sc` (`authRoleRevokePermissionReqOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleRevokePermissionRequest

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
abbrev AuthRoleRevokePermissionRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AuthRoleRevokePermissionReqC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authRoleRevokePermissionReqRoC (GF := GF) l c ∗
      (if fr then authRoleRevokePermissionReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleRevokePermissionRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → authRoleRevokePermissionReqSize c < 2 ^ 63 →
        sint.Z n = authRoleRevokePermissionReqSize c⌝ ∗
      (⌜cached = false ∧ authRoleRevokePermissionReqSize c < 2 ^ 63⌝ -∗ authRoleRevokePermissionReqFresh l c) }}

/-- See the file header. -/
abbrev AuthRoleRevokePermissionRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AuthRoleRevokePermissionReqC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (authRoleRevokePermissionReqSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authRoleRevokePermissionReqOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleRevokePermissionRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, authRoleRevokePermissionReqOwnAt l c sc' ∗
      ⌜authRoleRevokePermissionReqSize c < 2 ^ 63 → sint.Z n = authRoleRevokePermissionReqSize c ∧ sc' = cacheStore (authRoleRevokePermissionReqSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
