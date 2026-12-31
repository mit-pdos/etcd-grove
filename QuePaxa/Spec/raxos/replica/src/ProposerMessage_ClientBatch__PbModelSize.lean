/-
`(*raxos.replica.src.ProposerMessage_ClientBatch).PbModelSize(cached)` (#37 S4 QuePaxa, 2026-12-04, Decisions' files renamed (from etcdserverpb.LeaseLeasesResponse's), by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbProposerMessage_ClientBatch.lean`'s header).

- `spec`, on a frozen `ProposerMessage_ClientBatch` (`qpPmBatchRoC`): uncached, the size, and the message fresh for good
  (`qpPmBatchFresh`: its own flag and its sub-messages'); cached, **only under the witness**, unless the
  size overflows an `int` (`cached = true → qpPmBatchSize c < 2 ^ 63 → fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `ProposerMessage_ClientBatch` (`qpPmBatchOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_ClientBatch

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
abbrev QpxProposerMessage_ClientBatch.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : QpPmBatchC) (cached fr : Bool), (cached = true → qpPmBatchSize c < 2 ^ 63 → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpPmBatchRoC (GF := GF) l c ∗
      (if fr then qpPmBatchFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_ClientBatch.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜qpPmBatchSize c < 2 ^ 63 → sint.Z n = qpPmBatchSize c⌝ ∗
      (⌜cached = false ∧ qpPmBatchSize c < 2 ^ 63⌝ -∗ qpPmBatchFresh l c) }}

/-- See the file header. -/
abbrev QpxProposerMessage_ClientBatch.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : QpPmBatchC) (sc : w32) (ss : GoSlice) (ps : List Loc)
    (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpPmBatchOwnP (GF := GF) l c sc ss ps ∗
      (if cached then ⌜sc = cacheStore (qpPmBatchSize c)⌝ ∗ qpPmBatchSubFresh ps c else True) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_ClientBatch.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, qpPmBatchOwnP l c sc' ss ps ∗
      ⌜qpPmBatchSize c < 2 ^ 63 → sint.Z n = qpPmBatchSize c ∧ sc' = cacheStore (qpPmBatchSize c)⌝ ∗
      (⌜qpPmBatchSize c < 2 ^ 63⌝ -∗ qpPmBatchSubFresh ps c) }}

end spec

end EtcdGrove
end Perennial
