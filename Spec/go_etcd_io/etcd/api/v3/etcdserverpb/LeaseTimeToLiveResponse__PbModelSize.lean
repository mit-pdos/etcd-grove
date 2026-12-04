/-
`(*etcdserverpb.LeaseTimeToLiveResponse).PbModelSize(cached)` (#37 S4.3 batch F, by the S4.1 recipe): the size, from its sub-message's
`PbModelSize(cached)` and its keys' lengths (`PbLeaseTimeToLiveResponse.lean`'s header).

- `spec`, on a frozen `LeaseTimeToLiveResponse` (`leaseTTLRespRoC`): uncached, the size, and the message fresh for good
  (`leaseTTLRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `LeaseTimeToLiveResponse` (`leaseTTLRespOwnP`, frozen sub-message and keys): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponse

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
abbrev LeaseTimeToLiveResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : LeaseTTLRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ leaseTTLRespRoC (GF := GF) l c ∗
      (if fr then leaseTTLRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseTimeToLiveResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜leaseTTLRespSize c < 2 ^ 63 → sint.Z n = leaseTTLRespSize c⌝ ∗
      (⌜cached = false ∧ leaseTTLRespSize c < 2 ^ 63⌝ -∗ leaseTTLRespFresh l c) }}

/-- See the file header. -/
abbrev LeaseTimeToLiveResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : LeaseTTLRespC) (sc : w32) (ph : Loc) (ks : GoSlice) (ss : List GoSlice)
    (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ leaseTTLRespOwnP (GF := GF) l c sc ph ks ss ∗
      (if cached then ⌜sc = cacheStore (leaseTTLRespSize c)⌝ ∗ leaseTTLRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseTimeToLiveResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, leaseTTLRespOwnP l c sc' ph ks ss ∗
      ⌜leaseTTLRespSize c < 2 ^ 63 → sint.Z n = leaseTTLRespSize c ∧ sc' = cacheStore (leaseTTLRespSize c)⌝ ∗
      (⌜leaseTTLRespSize c < 2 ^ 63⌝ -∗ leaseTTLRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
