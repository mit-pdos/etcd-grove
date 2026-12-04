/-
`(*etcdserverpb.HashRequest).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.3 batch D, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `HashRequest` holding exactly `c` (`hashReqRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`hashReqSize`, the length of `hashReqEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`hashReqFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `hashReqFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `HashRequest` holding `c` with the cache `sc` (`hashReqOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashRequest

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
abbrev HashRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : HashReqC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ hashReqRoC (GF := GF) l c ∗
      (if fr then hashReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.HashRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → hashReqSize c < 2 ^ 63 →
        sint.Z n = hashReqSize c⌝ ∗
      (⌜cached = false ∧ hashReqSize c < 2 ^ 63⌝ -∗ hashReqFresh l c) }}

/-- See the file header. -/
abbrev HashRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : HashReqC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (hashReqSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ hashReqOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.HashRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, hashReqOwnAt l c sc' ∗
      ⌜hashReqSize c < 2 ^ 63 → sint.Z n = hashReqSize c ∧ sc' = cacheStore (hashReqSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
