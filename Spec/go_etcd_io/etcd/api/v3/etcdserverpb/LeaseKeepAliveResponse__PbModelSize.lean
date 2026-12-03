/-
`(*etcdserverpb.LeaseKeepAliveResponse).PbModelSize(cached)` (#37 S4.3 batch B, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbLeaseKeepAliveResponse.lean`'s header).

- `spec`, on a frozen `LeaseKeepAliveResponse` (`leaseKeepAliveRespRoC`): uncached, the size, and the message fresh for good
  (`leaseKeepAliveRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `LeaseKeepAliveResponse` (`leaseKeepAliveRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveResponse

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
abbrev LeaseKeepAliveResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : LeaseKeepAliveRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ leaseKeepAliveRespRoC (GF := GF) l c ∗
      (if fr then leaseKeepAliveRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseKeepAliveResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜leaseKeepAliveRespSize c < 2 ^ 63 → sint.Z n = leaseKeepAliveRespSize c⌝ ∗
      (⌜cached = false ∧ leaseKeepAliveRespSize c < 2 ^ 63⌝ -∗ leaseKeepAliveRespFresh l c) }}

/-- See the file header. -/
abbrev LeaseKeepAliveResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : LeaseKeepAliveRespC) (sc : w32) (ph : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ leaseKeepAliveRespOwnP (GF := GF) l c sc ph ∗
      (if cached then ⌜sc = cacheStore (leaseKeepAliveRespSize c)⌝ ∗ leaseKeepAliveRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseKeepAliveResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, leaseKeepAliveRespOwnP l c sc' ph ∗
      ⌜leaseKeepAliveRespSize c < 2 ^ 63 → sint.Z n = leaseKeepAliveRespSize c ∧ sc' = cacheStore (leaseKeepAliveRespSize c)⌝ ∗
      (⌜leaseKeepAliveRespSize c < 2 ^ 63⌝ -∗ leaseKeepAliveRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
