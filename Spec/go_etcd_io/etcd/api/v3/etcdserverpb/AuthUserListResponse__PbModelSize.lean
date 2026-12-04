/-
`(*etcdserverpb.AuthUserListResponse).PbModelSize(cached)` (#37 S4.3 batch H, 2026-12-04; by the S4.1 recipe): the size, from its sub-message's
`PbModelSize(cached)` and its users' lengths (`PbAuthUserListResponse.lean`'s header).

- `spec`, on a frozen `AuthUserListResponse` (`authUserListRespRoC`): uncached, the size, and the message fresh for good
  (`authUserListRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `AuthUserListResponse` (`authUserListRespOwnP`, frozen sub-message, users at some fraction): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserListResponse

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
abbrev AuthUserListResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserListRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authUserListRespRoC (GF := GF) l c ∗
      (if fr then authUserListRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserListResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜authUserListRespSize c < 2 ^ 63 → sint.Z n = authUserListRespSize c⌝ ∗
      (⌜cached = false ∧ authUserListRespSize c < 2 ^ 63⌝ -∗ authUserListRespFresh l c) }}

/-- See the file header. -/
abbrev AuthUserListResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AuthUserListRespC) (sc : w32) (ph : Loc) (rs : GoSlice) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authUserListRespOwnP (GF := GF) l c sc ph rs ∗
      (if cached then ⌜sc = cacheStore (authUserListRespSize c)⌝ ∗ authUserListRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserListResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, authUserListRespOwnP l c sc' ph rs ∗
      ⌜authUserListRespSize c < 2 ^ 63 → sint.Z n = authUserListRespSize c ∧ sc' = cacheStore (authUserListRespSize c)⌝ ∗
      (⌜authUserListRespSize c < 2 ^ 63⌝ -∗ authUserListRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
