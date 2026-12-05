/-
`(*etcdserverpb.DowngradeInfo).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.3 batch D, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `DowngradeInfo` holding exactly `c` (`downgradeInfoRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`downgradeInfoSize`, the length of `downgradeInfoEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`downgradeInfoFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `downgradeInfoFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `DowngradeInfo` holding `c` with the cache `sc` (`downgradeInfoOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeInfo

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
abbrev DowngradeInfo.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : DowngradeInfoC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ downgradeInfoRoC (GF := GF) l c ∗
      (if fr then downgradeInfoFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DowngradeInfo.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → downgradeInfoSize c < 2 ^ 63 →
        sint.Z n = downgradeInfoSize c⌝ ∗
      (⌜cached = false ∧ downgradeInfoSize c < 2 ^ 63⌝ -∗ downgradeInfoFresh l c) }}

/-- See the file header. -/
abbrev DowngradeInfo.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : DowngradeInfoC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (downgradeInfoSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ downgradeInfoOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DowngradeInfo.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, downgradeInfoOwnAt l c sc' ∗
      ⌜downgradeInfoSize c < 2 ^ 63 → sint.Z n = downgradeInfoSize c ∧ sc' = cacheStore (downgradeInfoSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
