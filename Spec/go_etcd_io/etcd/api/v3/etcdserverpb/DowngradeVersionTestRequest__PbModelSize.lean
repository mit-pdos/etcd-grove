/-
`(*etcdserverpb.DowngradeVersionTestRequest).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 IRR step 1, 2026-12-04, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `DowngradeVersionTestRequest` holding exactly `c` (`downgradeVersionTestReqRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`downgradeVersionTestReqSize`, the length of `downgradeVersionTestReqEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`downgradeVersionTestReqFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `downgradeVersionTestReqFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `DowngradeVersionTestRequest` holding `c` with the cache `sc` (`downgradeVersionTestReqOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeVersionTestRequest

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
abbrev DowngradeVersionTestRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : DowngradeVersionTestReqC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ downgradeVersionTestReqRoC (GF := GF) l c ∗
      (if fr then downgradeVersionTestReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DowngradeVersionTestRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → downgradeVersionTestReqSize c < 2 ^ 63 →
        sint.Z n = downgradeVersionTestReqSize c⌝ ∗
      (⌜cached = false ∧ downgradeVersionTestReqSize c < 2 ^ 63⌝ -∗ downgradeVersionTestReqFresh l c) }}

/-- See the file header. -/
abbrev DowngradeVersionTestRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : DowngradeVersionTestReqC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (downgradeVersionTestReqSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ downgradeVersionTestReqOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DowngradeVersionTestRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, downgradeVersionTestReqOwnAt l c sc' ∗
      ⌜downgradeVersionTestReqSize c < 2 ^ 63 → sint.Z n = downgradeVersionTestReqSize c ∧ sc' = cacheStore (downgradeVersionTestReqSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
