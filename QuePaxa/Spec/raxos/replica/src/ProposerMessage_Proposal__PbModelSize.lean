/-
`(*raxos.replica.src.ProposerMessage_Proposal).PbModelSize(cached)` (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx4, `DecideResponse`'s files with `RecorderResponse.Proposal`'s scalars and strings before the elements): the size, from its sub-messages'
`PbModelSize(cached)` (`PbProposerMessage_Proposal.lean`'s header).

- `spec`, on a frozen `ProposerMessage_Proposal` (`qpPmPropRoC`): uncached, the size, and the message fresh for good
  (`qpPmPropFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `ProposerMessage_Proposal` (`qpPmPropOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_Proposal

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
abbrev QpxProposerMessage_Proposal.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : QpPmPropC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpPmPropRoC (GF := GF) l c ∗
      (if fr then qpPmPropFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_Proposal.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜qpPmPropSize c < 2 ^ 63 → sint.Z n = qpPmPropSize c⌝ ∗
      (⌜cached = false ∧ qpPmPropSize c < 2 ^ 63⌝ -∗ qpPmPropFresh l c) }}

/-- See the file header. -/
abbrev QpxProposerMessage_Proposal.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : QpPmPropC) (sc : w32) (ss : GoSlice) (ps : List Loc)
    (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpPmPropOwnP (GF := GF) l c sc ss ps ∗
      (if cached then ⌜sc = cacheStore (qpPmPropSize c)⌝ ∗ qpPmPropSubFresh ps c else True) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_Proposal.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, qpPmPropOwnP l c sc' ss ps ∗
      ⌜qpPmPropSize c < 2 ^ 63 → sint.Z n = qpPmPropSize c ∧ sc' = cacheStore (qpPmPropSize c)⌝ ∗
      (⌜qpPmPropSize c < 2 ^ 63⌝ -∗ qpPmPropSubFresh ps c) }}

end spec

end EtcdGrove
end Perennial
