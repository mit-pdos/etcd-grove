/-
`(*etcdserverpb.SnapshotRequest).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.3 batch D, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `SnapshotRequest` holding exactly `c` (`snapshotReqRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`snapshotReqSize`, the length of `snapshotReqEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`snapshotReqFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `snapshotReqFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `SnapshotRequest` holding `c` with the cache `sc` (`snapshotReqOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSnapshotRequest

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
abbrev SnapshotRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : SnapshotReqC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ snapshotReqRoC (GF := GF) l c ∗
      (if fr then snapshotReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.SnapshotRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → snapshotReqSize c < 2 ^ 63 →
        sint.Z n = snapshotReqSize c⌝ ∗
      (⌜cached = false ∧ snapshotReqSize c < 2 ^ 63⌝ -∗ snapshotReqFresh l c) }}

/-- See the file header. -/
abbrev SnapshotRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : SnapshotReqC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (snapshotReqSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ snapshotReqOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.SnapshotRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, snapshotReqOwnAt l c sc' ∗
      ⌜snapshotReqSize c < 2 ^ 63 → sint.Z n = snapshotReqSize c ∧ sc' = cacheStore (snapshotReqSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
