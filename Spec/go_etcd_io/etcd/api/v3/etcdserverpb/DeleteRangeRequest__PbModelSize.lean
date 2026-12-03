/-
`(*etcdserverpb.DeleteRangeRequest).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.3, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `DeleteRangeRequest` holding exactly `c` (`delRangeReqRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`delRangeReqSize`, the length of `delRangeReqEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`delRangeReqFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `delRangeReqFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `DeleteRangeRequest` holding `c` with the cache `sc` (`delRangeReqOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeRequest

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
abbrev DeleteRangeRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : DelRangeReqC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ delRangeReqRoC (GF := GF) l c ∗
      (if fr then delRangeReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DeleteRangeRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → delRangeReqSize c < 2 ^ 63 →
        sint.Z n = delRangeReqSize c⌝ ∗
      (⌜cached = false ∧ delRangeReqSize c < 2 ^ 63⌝ -∗ delRangeReqFresh l c) }}

/-- See the file header. -/
abbrev DeleteRangeRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : DelRangeReqC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (delRangeReqSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ delRangeReqOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DeleteRangeRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, delRangeReqOwnAt l c sc' ∗
      ⌜delRangeReqSize c < 2 ^ 63 → sint.Z n = delRangeReqSize c ∧ sc' = cacheStore (delRangeReqSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
