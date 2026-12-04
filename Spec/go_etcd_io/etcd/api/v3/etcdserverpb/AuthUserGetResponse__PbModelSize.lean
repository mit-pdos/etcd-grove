/-
`(*etcdserverpb.AuthUserGetResponse).PbModelSize(cached)` (#37 S4.3 batch H, 2026-12-04; by the S4.1 recipe): the size, from its sub-message's
`PbModelSize(cached)` and its roles' lengths (`PbAuthUserGetResponse.lean`'s header).

- `spec`, on a frozen `AuthUserGetResponse` (`authUserGetRespRoC`): uncached, the size, and the message fresh for good
  (`authUserGetRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `AuthUserGetResponse` (`authUserGetRespOwnP`, frozen sub-message, roles at some fraction): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGetResponse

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
abbrev AuthUserGetResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserGetRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authUserGetRespRoC (GF := GF) l c ∗
      (if fr then authUserGetRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserGetResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜authUserGetRespSize c < 2 ^ 63 → sint.Z n = authUserGetRespSize c⌝ ∗
      (⌜cached = false ∧ authUserGetRespSize c < 2 ^ 63⌝ -∗ authUserGetRespFresh l c) }}

/-- See the file header. -/
abbrev AuthUserGetResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AuthUserGetRespC) (sc : w32) (ph : Loc) (rs : GoSlice) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authUserGetRespOwnP (GF := GF) l c sc ph rs ∗
      (if cached then ⌜sc = cacheStore (authUserGetRespSize c)⌝ ∗ authUserGetRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserGetResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, authUserGetRespOwnP l c sc' ph rs ∗
      ⌜authUserGetRespSize c < 2 ^ 63 → sint.Z n = authUserGetRespSize c ∧ sc' = cacheStore (authUserGetRespSize c)⌝ ∗
      (⌜authUserGetRespSize c < 2 ^ 63⌝ -∗ authUserGetRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
