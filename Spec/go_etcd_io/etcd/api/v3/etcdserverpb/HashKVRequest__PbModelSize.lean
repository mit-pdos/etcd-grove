/-
`(*etcdserverpb.HashKVRequest).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.3, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `HashKVRequest` holding exactly `c` (`hashKVReqRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`hashKVReqSize`, the length of `hashKVReqEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`hashKVReqFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `hashKVReqFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `HashKVRequest` holding `c` with the cache `sc` (`hashKVReqOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashKVRequest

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
abbrev HashKVRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : HashKVReqC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ hashKVReqRoC (GF := GF) l c ∗
      (if fr then hashKVReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.HashKVRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → hashKVReqSize c < 2 ^ 63 →
        sint.Z n = hashKVReqSize c⌝ ∗
      (⌜cached = false ∧ hashKVReqSize c < 2 ^ 63⌝ -∗ hashKVReqFresh l c) }}

/-- See the file header. -/
abbrev HashKVRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : HashKVReqC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (hashKVReqSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ hashKVReqOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.HashKVRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, hashKVReqOwnAt l c sc' ∗
      ⌜hashKVReqSize c < 2 ^ 63 → sint.Z n = hashKVReqSize c ∧ sc' = cacheStore (hashKVReqSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
