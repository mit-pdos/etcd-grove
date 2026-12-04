/-
`(*raxos.replica.src.Empty).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4 QuePaxa, 2026-12-04, etcdserverpb.LeaseLeasesRequest's files renamed, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `Empty` holding exactly `c` (`qpEmptyRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`qpEmptySize`, the length of `qpEmptyEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`qpEmptyFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `qpEmptyFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `Empty` holding `c` with the cache `sc` (`qpEmptyOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbEmpty

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI EtcdPb QpxPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev QpxEmpty.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : QpEmptyC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpEmptyRoC (GF := GF) l c ∗
      (if fr then qpEmptyFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.Empty.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → qpEmptySize c < 2 ^ 63 →
        sint.Z n = qpEmptySize c⌝ ∗
      (⌜cached = false ∧ qpEmptySize c < 2 ^ 63⌝ -∗ qpEmptyFresh l c) }}

/-- See the file header. -/
abbrev QpxEmpty.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : QpEmptyC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (qpEmptySize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpEmptyOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.Empty.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, qpEmptyOwnAt l c sc' ∗
      ⌜qpEmptySize c < 2 ^ 63 → sint.Z n = qpEmptySize c ∧ sc' = cacheStore (qpEmptySize c)⌝ }}

end spec

end EtcdGrove
end Perennial
