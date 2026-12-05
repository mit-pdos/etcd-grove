/-
`(*raxos.replica.src.RecorderResponse_Proposal).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx2, `Decisions_DecidedSlot`'s files with three `int64`s before the strings, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `RecorderResponse_Proposal` holding exactly `c` (`qpRrPropRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`qpRrPropSize`, the length of `qpRrPropEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`qpRrPropFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `qpRrPropFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `RecorderResponse_Proposal` holding `c` with the cache `sc` (`qpRrPropOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbRecorderResponse_Proposal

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
abbrev QpxRecorderResponse_Proposal.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : QpRrPropC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpRrPropRoC (GF := GF) l c ∗
      (if fr then qpRrPropFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.RecorderResponse_Proposal.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → qpRrPropSize c < 2 ^ 63 →
        sint.Z n = qpRrPropSize c⌝ ∗
      (⌜cached = false ∧ qpRrPropSize c < 2 ^ 63⌝ -∗ qpRrPropFresh l c) }}

/-- See the file header. -/
abbrev QpxRecorderResponse_Proposal.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : QpRrPropC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (qpRrPropSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpRrPropOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.RecorderResponse_Proposal.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, qpRrPropOwnAt l c sc' ∗
      ⌜qpRrPropSize c < 2 ^ 63 → sint.Z n = qpRrPropSize c ∧ sc' = cacheStore (qpRrPropSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
