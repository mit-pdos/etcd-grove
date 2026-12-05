/-
`(*raxos.replica.src.ProposerMessage).PbModelSize(cached)` (#37 S4 QuePaxa, pb37-h-qpx5; `RecorderResponse`'s with
`Decisions`' elements): the size, from its sub-messages' `PbModelSize(cached)` (its `Proposal`'s and its
`DecidedSlot`s'; `PbProposerMessage.lean`'s header).

- `spec`, on a frozen `ProposerMessage` (`qpPmRoC`): uncached, the size, and the message fresh for good
  (`qpPmFresh`: its own flag, its `Proposal`'s and its elements'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `ProposerMessage` (`qpPmOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage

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
abbrev QpxProposerMessage.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : QpPmC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpPmRoC (GF := GF) l c ∗
      (if fr then qpPmFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜qpPmSize c < 2 ^ 63 → sint.Z n = qpPmSize c⌝ ∗
      (⌜cached = false ∧ qpPmSize c < 2 ^ 63⌝ -∗ qpPmFresh l c) }}

/-- See the file header. -/
abbrev QpxProposerMessage.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : QpPmC) (sc : w32) (pk : Loc) (ss : GoSlice) (ps : List Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpPmOwnP (GF := GF) l c sc pk ss ps ∗
      (if cached then ⌜sc = cacheStore (qpPmSize c)⌝ ∗ qpPmSubFresh pk ps c else True) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, qpPmOwnP l c sc' pk ss ps ∗
      ⌜qpPmSize c < 2 ^ 63 → sint.Z n = qpPmSize c ∧ sc' = cacheStore (qpPmSize c)⌝ ∗
      (⌜qpPmSize c < 2 ^ 63⌝ -∗ qpPmSubFresh pk ps c) }}

end spec

end EtcdGrove
end Perennial
