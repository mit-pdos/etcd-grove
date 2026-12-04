/-
`(*etcdserverpb.DowngradeResponse).PbModelSize(cached)` (#37 S4.3 batch D, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbDowngradeResponse.lean`'s header).

- `spec`, on a frozen `DowngradeResponse` (`downgradeRespRoC`): uncached, the size, and the message fresh for good
  (`downgradeRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `DowngradeResponse` (`downgradeRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeResponse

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
abbrev DowngradeResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : DowngradeRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ downgradeRespRoC (GF := GF) l c ∗
      (if fr then downgradeRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DowngradeResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜downgradeRespSize c < 2 ^ 63 → sint.Z n = downgradeRespSize c⌝ ∗
      (⌜cached = false ∧ downgradeRespSize c < 2 ^ 63⌝ -∗ downgradeRespFresh l c) }}

/-- See the file header. -/
abbrev DowngradeResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : DowngradeRespC) (sc : w32) (ph : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ downgradeRespOwnP (GF := GF) l c sc ph ∗
      (if cached then ⌜sc = cacheStore (downgradeRespSize c)⌝ ∗ downgradeRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DowngradeResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, downgradeRespOwnP l c sc' ph ∗
      ⌜downgradeRespSize c < 2 ^ 63 → sint.Z n = downgradeRespSize c ∧ sc' = cacheStore (downgradeRespSize c)⌝ ∗
      (⌜downgradeRespSize c < 2 ^ 63⌝ -∗ downgradeRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
