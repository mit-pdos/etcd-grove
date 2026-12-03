/-
`(*etcdserverpb.LeaseRevokeResponse).PbModelSize(cached)` (#37 S4.3, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbLeaseRevokeResponse.lean`'s header).

- `spec`, on a frozen `LeaseRevokeResponse` (`leaseRevokeRespRoC`): uncached, the size, and the message fresh for good
  (`leaseRevokeRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `LeaseRevokeResponse` (`leaseRevokeRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseRevokeResponse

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
abbrev LeaseRevokeResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : LeaseRevokeRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ leaseRevokeRespRoC (GF := GF) l c ∗
      (if fr then leaseRevokeRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseRevokeResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜leaseRevokeRespSize c < 2 ^ 63 → sint.Z n = leaseRevokeRespSize c⌝ ∗
      (⌜cached = false ∧ leaseRevokeRespSize c < 2 ^ 63⌝ -∗ leaseRevokeRespFresh l c) }}

/-- See the file header. -/
abbrev LeaseRevokeResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : LeaseRevokeRespC) (sc : w32) (ph : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ leaseRevokeRespOwnP (GF := GF) l c sc ph ∗
      (if cached then ⌜sc = cacheStore (leaseRevokeRespSize c)⌝ ∗ leaseRevokeRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseRevokeResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, leaseRevokeRespOwnP l c sc' ph ∗
      ⌜leaseRevokeRespSize c < 2 ^ 63 → sint.Z n = leaseRevokeRespSize c ∧ sc' = cacheStore (leaseRevokeRespSize c)⌝ ∗
      (⌜leaseRevokeRespSize c < 2 ^ 63⌝ -∗ leaseRevokeRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
