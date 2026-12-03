/-
`(*etcdserverpb.RangeRequest).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.3, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `RangeRequest` holding exactly `c` (`rangeReqRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`rangeReqSize`, the length of `rangeReqEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`rangeReqFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `rangeReqFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `RangeRequest` holding `c` with the cache `sc` (`rangeReqOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequest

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
abbrev RangeRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : RangeReqC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ rangeReqRoC (GF := GF) l c ∗
      (if fr then rangeReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.RangeRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → rangeReqSize c < 2 ^ 63 →
        sint.Z n = rangeReqSize c⌝ ∗
      (⌜cached = false ∧ rangeReqSize c < 2 ^ 63⌝ -∗ rangeReqFresh l c) }}

/-- See the file header. -/
abbrev RangeRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : RangeReqC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (rangeReqSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ rangeReqOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.RangeRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, rangeReqOwnAt l c sc' ∗
      ⌜rangeReqSize c < 2 ^ 63 → sint.Z n = rangeReqSize c ∧ sc' = cacheStore (rangeReqSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
