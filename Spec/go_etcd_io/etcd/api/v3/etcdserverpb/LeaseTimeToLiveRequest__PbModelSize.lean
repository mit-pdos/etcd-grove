/-
`(*etcdserverpb.LeaseTimeToLiveRequest).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.3 batch B, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `LeaseTimeToLiveRequest` holding exactly `c` (`leaseTTLReqRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`leaseTTLReqSize`, the length of `leaseTTLReqEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`leaseTTLReqFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `leaseTTLReqFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `LeaseTimeToLiveRequest` holding `c` with the cache `sc` (`leaseTTLReqOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveRequest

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
abbrev LeaseTimeToLiveRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : LeaseTTLReqC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ leaseTTLReqRoC (GF := GF) l c ∗
      (if fr then leaseTTLReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseTimeToLiveRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → leaseTTLReqSize c < 2 ^ 63 →
        sint.Z n = leaseTTLReqSize c⌝ ∗
      (⌜cached = false ∧ leaseTTLReqSize c < 2 ^ 63⌝ -∗ leaseTTLReqFresh l c) }}

/-- See the file header. -/
abbrev LeaseTimeToLiveRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : LeaseTTLReqC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (leaseTTLReqSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ leaseTTLReqOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseTimeToLiveRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, leaseTTLReqOwnAt l c sc' ∗
      ⌜leaseTTLReqSize c < 2 ^ 63 → sint.Z n = leaseTTLReqSize c ∧ sc' = cacheStore (leaseTTLReqSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
