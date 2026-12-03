/-
`(*etcdserverpb.AuthUserAddResponse).PbModelSize(cached)` (#37 S4.3 batch B, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbAuthUserAddResponse.lean`'s header).

- `spec`, on a frozen `AuthUserAddResponse` (`authUserAddRespRoC`): uncached, the size, and the message fresh for good
  (`authUserAddRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `AuthUserAddResponse` (`authUserAddRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserAddResponse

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
abbrev AuthUserAddResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserAddRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authUserAddRespRoC (GF := GF) l c ∗
      (if fr then authUserAddRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserAddResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜authUserAddRespSize c < 2 ^ 63 → sint.Z n = authUserAddRespSize c⌝ ∗
      (⌜cached = false ∧ authUserAddRespSize c < 2 ^ 63⌝ -∗ authUserAddRespFresh l c) }}

/-- See the file header. -/
abbrev AuthUserAddResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AuthUserAddRespC) (sc : w32) (ph : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authUserAddRespOwnP (GF := GF) l c sc ph ∗
      (if cached then ⌜sc = cacheStore (authUserAddRespSize c)⌝ ∗ authUserAddRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserAddResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, authUserAddRespOwnP l c sc' ph ∗
      ⌜authUserAddRespSize c < 2 ^ 63 → sint.Z n = authUserAddRespSize c ∧ sc' = cacheStore (authUserAddRespSize c)⌝ ∗
      (⌜authUserAddRespSize c < 2 ^ 63⌝ -∗ authUserAddRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
