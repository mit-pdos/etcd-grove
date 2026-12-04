/-
`(*etcdserverpb.LeaseGrantResponse).PbModelSize(cached)` (#37 S4.3 batch B, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbLeaseGrantResponse.lean`'s header).

- `spec`, on a frozen `LeaseGrantResponse` (`leaseGrantRespRoC`): uncached, the size, and the message fresh for good
  (`leaseGrantRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `LeaseGrantResponse` (`leaseGrantRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseGrantResponse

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
abbrev LeaseGrantResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : LeaseGrantRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ leaseGrantRespRoC (GF := GF) l c ∗
      (if fr then leaseGrantRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseGrantResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜leaseGrantRespSize c < 2 ^ 63 → sint.Z n = leaseGrantRespSize c⌝ ∗
      (⌜cached = false ∧ leaseGrantRespSize c < 2 ^ 63⌝ -∗ leaseGrantRespFresh l c) }}

/-- See the file header. -/
abbrev LeaseGrantResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : LeaseGrantRespC) (sc : w32) (ph : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ leaseGrantRespOwnP (GF := GF) l c sc ph ∗
      (if cached then ⌜sc = cacheStore (leaseGrantRespSize c)⌝ ∗ leaseGrantRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseGrantResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, leaseGrantRespOwnP l c sc' ph ∗
      ⌜leaseGrantRespSize c < 2 ^ 63 → sint.Z n = leaseGrantRespSize c ∧ sc' = cacheStore (leaseGrantRespSize c)⌝ ∗
      (⌜leaseGrantRespSize c < 2 ^ 63⌝ -∗ leaseGrantRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
