/-
`(*etcdserverpb.LeaseCheckpointRequest).PbModelSize(cached)` (#37 IRR step 1, 2026-12-04, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbLeaseCheckpointRequest.lean`'s header).

- `spec`, on a frozen `LeaseCheckpointRequest` (`leaseCheckpointReqRoC`): uncached, the size, and the message fresh for good
  (`leaseCheckpointReqFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `LeaseCheckpointRequest` (`leaseCheckpointReqOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseCheckpointRequest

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
abbrev LeaseCheckpointRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : LeaseCheckpointReqC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ leaseCheckpointReqRoC (GF := GF) l c ∗
      (if fr then leaseCheckpointReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseCheckpointRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜leaseCheckpointReqSize c < 2 ^ 63 → sint.Z n = leaseCheckpointReqSize c⌝ ∗
      (⌜cached = false ∧ leaseCheckpointReqSize c < 2 ^ 63⌝ -∗ leaseCheckpointReqFresh l c) }}

/-- See the file header. -/
abbrev LeaseCheckpointRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : LeaseCheckpointReqC) (sc : w32) (ss : GoSlice) (ps : List Loc)
    (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ leaseCheckpointReqOwnP (GF := GF) l c sc ss ps ∗
      (if cached then ⌜sc = cacheStore (leaseCheckpointReqSize c)⌝ ∗ leaseCheckpointReqSubFresh ps c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseCheckpointRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, leaseCheckpointReqOwnP l c sc' ss ps ∗
      ⌜leaseCheckpointReqSize c < 2 ^ 63 → sint.Z n = leaseCheckpointReqSize c ∧ sc' = cacheStore (leaseCheckpointReqSize c)⌝ ∗
      (⌜leaseCheckpointReqSize c < 2 ^ 63⌝ -∗ leaseCheckpointReqSubFresh ps c) }}

end spec

end EtcdGrove
end Perennial
