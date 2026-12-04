/-
`(*etcdserverpb.AuthUserChangePasswordResponse).PbModelSize(cached)` (#37 S4.3 batch D, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbAuthUserChangePasswordResponse.lean`'s header).

- `spec`, on a frozen `AuthUserChangePasswordResponse` (`authUserChangePasswordRespRoC`): uncached, the size, and the message fresh for good
  (`authUserChangePasswordRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `AuthUserChangePasswordResponse` (`authUserChangePasswordRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserChangePasswordResponse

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
abbrev AuthUserChangePasswordResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserChangePasswordRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authUserChangePasswordRespRoC (GF := GF) l c ∗
      (if fr then authUserChangePasswordRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserChangePasswordResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜authUserChangePasswordRespSize c < 2 ^ 63 → sint.Z n = authUserChangePasswordRespSize c⌝ ∗
      (⌜cached = false ∧ authUserChangePasswordRespSize c < 2 ^ 63⌝ -∗ authUserChangePasswordRespFresh l c) }}

/-- See the file header. -/
abbrev AuthUserChangePasswordResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AuthUserChangePasswordRespC) (sc : w32) (ph : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authUserChangePasswordRespOwnP (GF := GF) l c sc ph ∗
      (if cached then ⌜sc = cacheStore (authUserChangePasswordRespSize c)⌝ ∗ authUserChangePasswordRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserChangePasswordResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, authUserChangePasswordRespOwnP l c sc' ph ∗
      ⌜authUserChangePasswordRespSize c < 2 ^ 63 → sint.Z n = authUserChangePasswordRespSize c ∧ sc' = cacheStore (authUserChangePasswordRespSize c)⌝ ∗
      (⌜authUserChangePasswordRespSize c < 2 ^ 63⌝ -∗ authUserChangePasswordRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
