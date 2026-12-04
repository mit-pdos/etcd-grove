/-
`(*etcdserverpb.RequestHeader).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.3 batch D, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `RequestHeader` holding exactly `c` (`reqHeaderRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`reqHeaderSize`, the length of `reqHeaderEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`reqHeaderFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `reqHeaderFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `RequestHeader` holding `c` with the cache `sc` (`reqHeaderOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRequestHeader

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
abbrev RequestHeader.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : ReqHeaderC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ reqHeaderRoC (GF := GF) l c ∗
      (if fr then reqHeaderFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.RequestHeader.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → reqHeaderSize c < 2 ^ 63 →
        sint.Z n = reqHeaderSize c⌝ ∗
      (⌜cached = false ∧ reqHeaderSize c < 2 ^ 63⌝ -∗ reqHeaderFresh l c) }}

/-- See the file header. -/
abbrev RequestHeader.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : ReqHeaderC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (reqHeaderSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ reqHeaderOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.RequestHeader.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, reqHeaderOwnAt l c sc' ∗
      ⌜reqHeaderSize c < 2 ^ 63 → sint.Z n = reqHeaderSize c ∧ sc' = cacheStore (reqHeaderSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
