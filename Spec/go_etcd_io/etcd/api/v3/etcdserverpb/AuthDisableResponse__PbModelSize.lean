/-
`(*etcdserverpb.AuthDisableResponse).PbModelSize(cached)` (#37 S4.3 batch D, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbAuthDisableResponse.lean`'s header).

- `spec`, on a frozen `AuthDisableResponse` (`authDisableRespRoC`): uncached, the size, and the message fresh for good
  (`authDisableRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `AuthDisableResponse` (`authDisableRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthDisableResponse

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
abbrev AuthDisableResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AuthDisableRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authDisableRespRoC (GF := GF) l c ∗
      (if fr then authDisableRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthDisableResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜authDisableRespSize c < 2 ^ 63 → sint.Z n = authDisableRespSize c⌝ ∗
      (⌜cached = false ∧ authDisableRespSize c < 2 ^ 63⌝ -∗ authDisableRespFresh l c) }}

/-- See the file header. -/
abbrev AuthDisableResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AuthDisableRespC) (sc : w32) (ph : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authDisableRespOwnP (GF := GF) l c sc ph ∗
      (if cached then ⌜sc = cacheStore (authDisableRespSize c)⌝ ∗ authDisableRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthDisableResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, authDisableRespOwnP l c sc' ph ∗
      ⌜authDisableRespSize c < 2 ^ 63 → sint.Z n = authDisableRespSize c ∧ sc' = cacheStore (authDisableRespSize c)⌝ ∗
      (⌜authDisableRespSize c < 2 ^ 63⌝ -∗ authDisableRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
