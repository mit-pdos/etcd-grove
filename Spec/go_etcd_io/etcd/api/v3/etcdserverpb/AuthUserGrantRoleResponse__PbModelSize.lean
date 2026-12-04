/-
`(*etcdserverpb.AuthUserGrantRoleResponse).PbModelSize(cached)` (#37 S4.3 batch D, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbAuthUserGrantRoleResponse.lean`'s header).

- `spec`, on a frozen `AuthUserGrantRoleResponse` (`authUserGrantRoleRespRoC`): uncached, the size, and the message fresh for good
  (`authUserGrantRoleRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `AuthUserGrantRoleResponse` (`authUserGrantRoleRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGrantRoleResponse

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
abbrev AuthUserGrantRoleResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserGrantRoleRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authUserGrantRoleRespRoC (GF := GF) l c ∗
      (if fr then authUserGrantRoleRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserGrantRoleResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜authUserGrantRoleRespSize c < 2 ^ 63 → sint.Z n = authUserGrantRoleRespSize c⌝ ∗
      (⌜cached = false ∧ authUserGrantRoleRespSize c < 2 ^ 63⌝ -∗ authUserGrantRoleRespFresh l c) }}

/-- See the file header. -/
abbrev AuthUserGrantRoleResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AuthUserGrantRoleRespC) (sc : w32) (ph : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authUserGrantRoleRespOwnP (GF := GF) l c sc ph ∗
      (if cached then ⌜sc = cacheStore (authUserGrantRoleRespSize c)⌝ ∗ authUserGrantRoleRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserGrantRoleResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, authUserGrantRoleRespOwnP l c sc' ph ∗
      ⌜authUserGrantRoleRespSize c < 2 ^ 63 → sint.Z n = authUserGrantRoleRespSize c ∧ sc' = cacheStore (authUserGrantRoleRespSize c)⌝ ∗
      (⌜authUserGrantRoleRespSize c < 2 ^ 63⌝ -∗ authUserGrantRoleRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
