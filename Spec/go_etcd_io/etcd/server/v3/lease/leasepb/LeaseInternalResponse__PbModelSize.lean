/-
`(*leasepb.LeaseInternalResponse).PbModelSize(cached)` (#37 S4.3 batch F, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbLeaseInternalResponse.lean`'s ttlResp).

- `spec`, on a frozen `LeaseInternalResponse` (`leaseIntRespRoC`): uncached, the size, and the message fresh for good
  (`leaseIntRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `LeaseInternalResponse` (`leaseIntRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalResponse

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.lease EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file ttlResp. -/
abbrev LeaseInternalResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : LeaseIntRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ leaseIntRespRoC (GF := GF) l c ∗
      (if fr then leaseIntRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType leasepb.LeaseInternalResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜leaseIntRespSize c < 2 ^ 63 → sint.Z n = leaseIntRespSize c⌝ ∗
      (⌜cached = false ∧ leaseIntRespSize c < 2 ^ 63⌝ -∗ leaseIntRespFresh l c) }}

/-- See the file ttlResp. -/
abbrev LeaseInternalResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : LeaseIntRespC) (sc : w32) (ph : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ leaseIntRespOwnP (GF := GF) l c sc ph ∗
      (if cached then ⌜sc = cacheStore (leaseIntRespSize c)⌝ ∗ leaseIntRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType leasepb.LeaseInternalResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, leaseIntRespOwnP l c sc' ph ∗
      ⌜leaseIntRespSize c < 2 ^ 63 → sint.Z n = leaseIntRespSize c ∧ sc' = cacheStore (leaseIntRespSize c)⌝ ∗
      (⌜leaseIntRespSize c < 2 ^ 63⌝ -∗ leaseIntRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
