/-
`(*leasepb.LeaseInternalRequest).PbModelSize(cached)` (#37 S4.3 batch F, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbLeaseInternalRequest.lean`'s ttlReq).

- `spec`, on a frozen `LeaseInternalRequest` (`leaseIntReqRoC`): uncached, the size, and the message fresh for good
  (`leaseIntReqFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `LeaseInternalRequest` (`leaseIntReqOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalRequest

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

/-- See the file ttlReq. -/
abbrev LeaseInternalRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : LeaseIntReqC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ leaseIntReqRoC (GF := GF) l c ∗
      (if fr then leaseIntReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType leasepb.LeaseInternalRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜leaseIntReqSize c < 2 ^ 63 → sint.Z n = leaseIntReqSize c⌝ ∗
      (⌜cached = false ∧ leaseIntReqSize c < 2 ^ 63⌝ -∗ leaseIntReqFresh l c) }}

/-- See the file ttlReq. -/
abbrev LeaseInternalRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : LeaseIntReqC) (sc : w32) (ph : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ leaseIntReqOwnP (GF := GF) l c sc ph ∗
      (if cached then ⌜sc = cacheStore (leaseIntReqSize c)⌝ ∗ leaseIntReqSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType leasepb.LeaseInternalRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, leaseIntReqOwnP l c sc' ph ∗
      ⌜leaseIntReqSize c < 2 ^ 63 → sint.Z n = leaseIntReqSize c ∧ sc' = cacheStore (leaseIntReqSize c)⌝ ∗
      (⌜leaseIntReqSize c < 2 ^ 63⌝ -∗ leaseIntReqSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
