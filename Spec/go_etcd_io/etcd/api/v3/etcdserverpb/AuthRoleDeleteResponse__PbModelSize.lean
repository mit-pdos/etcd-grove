/-
`(*etcdserverpb.AuthRoleDeleteResponse).PbModelSize(cached)` (#37 S4.3 batch D, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbAuthRoleDeleteResponse.lean`'s header).

- `spec`, on a frozen `AuthRoleDeleteResponse` (`authRoleDeleteRespRoC`): uncached, the size, and the message fresh for good
  (`authRoleDeleteRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `AuthRoleDeleteResponse` (`authRoleDeleteRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleDeleteResponse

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
abbrev AuthRoleDeleteResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AuthRoleDeleteRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authRoleDeleteRespRoC (GF := GF) l c ∗
      (if fr then authRoleDeleteRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleDeleteResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜authRoleDeleteRespSize c < 2 ^ 63 → sint.Z n = authRoleDeleteRespSize c⌝ ∗
      (⌜cached = false ∧ authRoleDeleteRespSize c < 2 ^ 63⌝ -∗ authRoleDeleteRespFresh l c) }}

/-- See the file header. -/
abbrev AuthRoleDeleteResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AuthRoleDeleteRespC) (sc : w32) (ph : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authRoleDeleteRespOwnP (GF := GF) l c sc ph ∗
      (if cached then ⌜sc = cacheStore (authRoleDeleteRespSize c)⌝ ∗ authRoleDeleteRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleDeleteResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, authRoleDeleteRespOwnP l c sc' ph ∗
      ⌜authRoleDeleteRespSize c < 2 ^ 63 → sint.Z n = authRoleDeleteRespSize c ∧ sc' = cacheStore (authRoleDeleteRespSize c)⌝ ∗
      (⌜authRoleDeleteRespSize c < 2 ^ 63⌝ -∗ authRoleDeleteRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
