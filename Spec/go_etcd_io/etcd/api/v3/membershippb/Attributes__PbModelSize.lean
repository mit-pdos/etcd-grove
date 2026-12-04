/-
`(*membershippb.Attributes).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 IRR step 1, 2026-12-04, `etcdserverpb.Member`'s files without `ID`, `ClientURLs` and `IsLearner`), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `Attributes` holding exactly `c` (`attrsRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`attrsSize`, the length of `attrsEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`attrsFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `attrsFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `Attributes` holding `c` with the cache `sc` (`attrsOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbAttributes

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
abbrev Attributes.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AttrsC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ attrsRoC (GF := GF) l c ∗
      (if fr then attrsFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType membershippb.Attributes.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → attrsSize c < 2 ^ 63 →
        sint.Z n = attrsSize c⌝ ∗
      (⌜cached = false ∧ attrsSize c < 2 ^ 63⌝ -∗ attrsFresh l c) }}

/-- See the file header. -/
abbrev Attributes.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AttrsC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (attrsSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ attrsOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType membershippb.Attributes.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, attrsOwnAt l c sc' ∗
      ⌜attrsSize c < 2 ^ 63 → sint.Z n = attrsSize c ∧ sc' = cacheStore (attrsSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
