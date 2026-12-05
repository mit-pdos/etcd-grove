/-
`(*raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4 QuePaxa, 2026-12-04, etcdserverpb.AuthRoleAddRequest's files renamed, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `ProposerMessage_ClientBatch_SingleMessage` holding exactly `c` (`qpPmSingleRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`qpPmSingleSize`, the length of `qpPmSingleEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`qpPmSingleFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `qpPmSingleFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `ProposerMessage_ClientBatch_SingleMessage` holding `c` with the cache `sc` (`qpPmSingleOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_ClientBatch_SingleMessage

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
abbrev QpxProposerMessage_ClientBatch_SingleMessage.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : QpPmSingleC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpPmSingleRoC (GF := GF) l c ∗
      (if fr then qpPmSingleFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → qpPmSingleSize c < 2 ^ 63 →
        sint.Z n = qpPmSingleSize c⌝ ∗
      (⌜cached = false ∧ qpPmSingleSize c < 2 ^ 63⌝ -∗ qpPmSingleFresh l c) }}

/-- See the file header. -/
abbrev QpxProposerMessage_ClientBatch_SingleMessage.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : QpPmSingleC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (qpPmSingleSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpPmSingleOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, qpPmSingleOwnAt l c sc' ∗
      ⌜qpPmSingleSize c < 2 ^ 63 → sint.Z n = qpPmSingleSize c ∧ sc' = cacheStore (qpPmSingleSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
