/-
(Lease timing S5, 2026-12-06, #90: written from `MemberRemoveRequest`'s file by renaming: the fork's new `LeasePrimaryRequest` has the same Go code, one `uint64` field numbered 1.)
`(*etcdserverpb.LeasePrimaryRequest).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.3, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `LeasePrimaryRequest` holding exactly `c` (`leasePrimaryReqRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`leasePrimaryReqSize`, the length of `leasePrimaryReqEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`leasePrimaryReqFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `leasePrimaryReqFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `LeasePrimaryRequest` holding `c` with the cache `sc` (`leasePrimaryReqOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeasePrimaryRequest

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
abbrev LeasePrimaryRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : LeasePrimaryReqC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ leasePrimaryReqRoC (GF := GF) l c ∗
      (if fr then leasePrimaryReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeasePrimaryRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → leasePrimaryReqSize c < 2 ^ 63 →
        sint.Z n = leasePrimaryReqSize c⌝ ∗
      (⌜cached = false ∧ leasePrimaryReqSize c < 2 ^ 63⌝ -∗ leasePrimaryReqFresh l c) }}

/-- See the file header. -/
abbrev LeasePrimaryRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : LeasePrimaryReqC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (leasePrimaryReqSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ leasePrimaryReqOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeasePrimaryRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, leasePrimaryReqOwnAt l c sc' ∗
      ⌜leasePrimaryReqSize c < 2 ^ 63 → sint.Z n = leasePrimaryReqSize c ∧ sc' = cacheStore (leasePrimaryReqSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
