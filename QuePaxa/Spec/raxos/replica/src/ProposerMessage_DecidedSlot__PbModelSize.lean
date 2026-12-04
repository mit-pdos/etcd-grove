/-
`(*raxos.replica.src.ProposerMessage_DecidedSlot).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4 QuePaxa, 2026-12-04, Decisions_DecidedSlot's files renamed, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `ProposerMessage_DecidedSlot` holding exactly `c` (`qpPmSlotRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`qpPmSlotSize`, the length of `qpPmSlotEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`qpPmSlotFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `qpPmSlotFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `ProposerMessage_DecidedSlot` holding `c` with the cache `sc` (`qpPmSlotOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_DecidedSlot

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
abbrev QpxProposerMessage_DecidedSlot.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : QpPmSlotC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpPmSlotRoC (GF := GF) l c ∗
      (if fr then qpPmSlotFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_DecidedSlot.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → qpPmSlotSize c < 2 ^ 63 →
        sint.Z n = qpPmSlotSize c⌝ ∗
      (⌜cached = false ∧ qpPmSlotSize c < 2 ^ 63⌝ -∗ qpPmSlotFresh l c) }}

/-- See the file header. -/
abbrev QpxProposerMessage_DecidedSlot.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : QpPmSlotC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (qpPmSlotSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpPmSlotOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_DecidedSlot.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, qpPmSlotOwnAt l c sc' ∗
      ⌜qpPmSlotSize c < 2 ^ 63 → sint.Z n = qpPmSlotSize c ∧ sc' = cacheStore (qpPmSlotSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
