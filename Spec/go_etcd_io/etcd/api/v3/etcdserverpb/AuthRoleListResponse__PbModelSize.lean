/-
`(*etcdserverpb.AuthRoleListResponse).PbModelSize(cached)` (#37 S4.3 batch H, 2026-12-04; by the S4.1 recipe): the size, from its sub-message's
`PbModelSize(cached)` and its roles' lengths (`PbAuthRoleListResponse.lean`'s header).

- `spec`, on a frozen `AuthRoleListResponse` (`authRoleListRespRoC`): uncached, the size, and the message fresh for good
  (`authRoleListRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `AuthRoleListResponse` (`authRoleListRespOwnP`, frozen sub-message, roles at some fraction): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleListResponse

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
abbrev AuthRoleListResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AuthRoleListRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authRoleListRespRoC (GF := GF) l c ∗
      (if fr then authRoleListRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleListResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜authRoleListRespSize c < 2 ^ 63 → sint.Z n = authRoleListRespSize c⌝ ∗
      (⌜cached = false ∧ authRoleListRespSize c < 2 ^ 63⌝ -∗ authRoleListRespFresh l c) }}

/-- See the file header. -/
abbrev AuthRoleListResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AuthRoleListRespC) (sc : w32) (ph : Loc) (rs : GoSlice) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authRoleListRespOwnP (GF := GF) l c sc ph rs ∗
      (if cached then ⌜sc = cacheStore (authRoleListRespSize c)⌝ ∗ authRoleListRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleListResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, authRoleListRespOwnP l c sc' ph rs ∗
      ⌜authRoleListRespSize c < 2 ^ 63 → sint.Z n = authRoleListRespSize c ∧ sc' = cacheStore (authRoleListRespSize c)⌝ ∗
      (⌜authRoleListRespSize c < 2 ^ 63⌝ -∗ authRoleListRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
