/-
`(*etcdserverpb.Compare).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.3, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `Compare` holding exactly `c` (`cmpRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`cmpSize`, the length of `cmpEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`cmpFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `cmpFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `Compare` holding `c` with the cache `sc` (`cmpOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompare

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
abbrev Compare.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : CmpC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ cmpRoC (GF := GF) l c ∗
      (if fr then cmpFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.Compare.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → cmpSize c < 2 ^ 63 →
        sint.Z n = cmpSize c⌝ ∗
      (⌜cached = false ∧ cmpSize c < 2 ^ 63⌝ -∗ cmpFresh l c) }}

/-- See the file header. -/
abbrev Compare.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : CmpC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (cmpSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ cmpOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.Compare.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, cmpOwnAt l c sc' ∗
      ⌜cmpSize c < 2 ^ 63 → sint.Z n = cmpSize c ∧ sc' = cacheStore (cmpSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
