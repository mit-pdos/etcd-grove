/-
`(*etcdserverpb.LeaseStatus).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.3 batch D, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `LeaseStatus` holding exactly `c` (`leaseStatusRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`leaseStatusSize`, the length of `leaseStatusEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`leaseStatusFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `leaseStatusFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `LeaseStatus` holding `c` with the cache `sc` (`leaseStatusOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseStatus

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
abbrev LeaseStatus.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : LeaseStatusC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ leaseStatusRoC (GF := GF) l c ∗
      (if fr then leaseStatusFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseStatus.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → leaseStatusSize c < 2 ^ 63 →
        sint.Z n = leaseStatusSize c⌝ ∗
      (⌜cached = false ∧ leaseStatusSize c < 2 ^ 63⌝ -∗ leaseStatusFresh l c) }}

/-- See the file header. -/
abbrev LeaseStatus.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : LeaseStatusC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (leaseStatusSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ leaseStatusOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseStatus.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, leaseStatusOwnAt l c sc' ∗
      ⌜leaseStatusSize c < 2 ^ 63 → sint.Z n = leaseStatusSize c ∧ sc' = cacheStore (leaseStatusSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
