/-
`(*etcdserverpb.StatusResponse).PbModelSize(cached)` (#37 S4.3 batch I, 2026-12-04, pb37-h-s43r, `MemberAddResponse`'s spec with its second sub-message a `DowngradeInfo` and its repeated `Member` replaced by value fields, `PbStatusResponse.lean`): the size, from its sub-messages'
`PbModelSize(cached)` (`PbStatusResponse.lean`'s header).

- `spec`, on a frozen `StatusResponse` (`statusRespRoC`): uncached, the size, and the message fresh for good
  (`statusRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `StatusResponse` (`statusRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbStatusResponse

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
abbrev StatusResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : StatusRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ statusRespRoC (GF := GF) l c ∗
      (if fr then statusRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.StatusResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜statusRespSize c < 2 ^ 63 → sint.Z n = statusRespSize c⌝ ∗
      (⌜cached = false ∧ statusRespSize c < 2 ^ 63⌝ -∗ statusRespFresh l c) }}

/-- See the file header. -/
abbrev StatusResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : StatusRespC) (sc : w32) (ph pd : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ statusRespOwnP (GF := GF) l c sc ph pd ∗
      (if cached then ⌜sc = cacheStore (statusRespSize c)⌝ ∗ statusRespSubFresh ph pd c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.StatusResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, statusRespOwnP l c sc' ph pd ∗
      ⌜statusRespSize c < 2 ^ 63 → sint.Z n = statusRespSize c ∧ sc' = cacheStore (statusRespSize c)⌝ ∗
      (⌜statusRespSize c < 2 ^ 63⌝ -∗ statusRespSubFresh ph pd c) }}

end spec

end EtcdGrove
end Perennial
