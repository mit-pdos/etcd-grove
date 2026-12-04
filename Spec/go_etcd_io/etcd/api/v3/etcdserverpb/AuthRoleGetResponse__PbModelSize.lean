/-
`(*etcdserverpb.AuthRoleGetResponse).PbModelSize(cached)` (#37 S4.3, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbAuthRoleGetResponse.lean`'s header).

- `spec`, on a frozen `AuthRoleGetResponse` (`authRoleGetRespRoC`): uncached, the size, and the message fresh for good
  (`authRoleGetRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `AuthRoleGetResponse` (`authRoleGetRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGetResponse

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
abbrev AuthRoleGetResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AuthRoleGetRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authRoleGetRespRoC (GF := GF) l c ∗
      (if fr then authRoleGetRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleGetResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜authRoleGetRespSize c < 2 ^ 63 → sint.Z n = authRoleGetRespSize c⌝ ∗
      (⌜cached = false ∧ authRoleGetRespSize c < 2 ^ 63⌝ -∗ authRoleGetRespFresh l c) }}

/-- See the file header. -/
abbrev AuthRoleGetResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AuthRoleGetRespC) (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc)
    (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authRoleGetRespOwnP (GF := GF) l c sc ph ss ps ∗
      (if cached then ⌜sc = cacheStore (authRoleGetRespSize c)⌝ ∗ authRoleGetRespSubFresh ph ps c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleGetResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, authRoleGetRespOwnP l c sc' ph ss ps ∗
      ⌜authRoleGetRespSize c < 2 ^ 63 → sint.Z n = authRoleGetRespSize c ∧ sc' = cacheStore (authRoleGetRespSize c)⌝ ∗
      (⌜authRoleGetRespSize c < 2 ^ 63⌝ -∗ authRoleGetRespSubFresh ph ps c) }}

end spec

end EtcdGrove
end Perennial
