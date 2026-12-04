/-
`(*etcdserverpb.AuthRoleAddResponse).PbModelSize(cached)` (#37 S4.3 batch B, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbAuthRoleAddResponse.lean`'s header).

- `spec`, on a frozen `AuthRoleAddResponse` (`authRoleAddRespRoC`): uncached, the size, and the message fresh for good
  (`authRoleAddRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `AuthRoleAddResponse` (`authRoleAddRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleAddResponse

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
abbrev AuthRoleAddResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AuthRoleAddRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authRoleAddRespRoC (GF := GF) l c ∗
      (if fr then authRoleAddRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleAddResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜authRoleAddRespSize c < 2 ^ 63 → sint.Z n = authRoleAddRespSize c⌝ ∗
      (⌜cached = false ∧ authRoleAddRespSize c < 2 ^ 63⌝ -∗ authRoleAddRespFresh l c) }}

/-- See the file header. -/
abbrev AuthRoleAddResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AuthRoleAddRespC) (sc : w32) (ph : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authRoleAddRespOwnP (GF := GF) l c sc ph ∗
      (if cached then ⌜sc = cacheStore (authRoleAddRespSize c)⌝ ∗ authRoleAddRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleAddResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, authRoleAddRespOwnP l c sc' ph ∗
      ⌜authRoleAddRespSize c < 2 ^ 63 → sint.Z n = authRoleAddRespSize c ∧ sc' = cacheStore (authRoleAddRespSize c)⌝ ∗
      (⌜authRoleAddRespSize c < 2 ^ 63⌝ -∗ authRoleAddRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
