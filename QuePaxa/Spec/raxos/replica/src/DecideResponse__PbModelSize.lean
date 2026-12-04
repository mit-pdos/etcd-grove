/-
`(*raxos.replica.src.DecideResponse).PbModelSize(cached)` (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx2, `Decisions`' files renamed with `ClientBatch` elements, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbDecideResponse.lean`'s header).

- `spec`, on a frozen `DecideResponse` (`qpDecRespRoC`): uncached, the size, and the message fresh for good
  (`qpDecRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `DecideResponse` (`qpDecRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecideResponse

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
abbrev QpxDecideResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : QpDecRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpDecRespRoC (GF := GF) l c ∗
      (if fr then qpDecRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.DecideResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜qpDecRespSize c < 2 ^ 63 → sint.Z n = qpDecRespSize c⌝ ∗
      (⌜cached = false ∧ qpDecRespSize c < 2 ^ 63⌝ -∗ qpDecRespFresh l c) }}

/-- See the file header. -/
abbrev QpxDecideResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : QpDecRespC) (sc : w32) (ss : GoSlice) (ps : List Loc)
    (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpDecRespOwnP (GF := GF) l c sc ss ps ∗
      (if cached then ⌜sc = cacheStore (qpDecRespSize c)⌝ ∗ qpDecRespSubFresh ps c else True) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.DecideResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, qpDecRespOwnP l c sc' ss ps ∗
      ⌜qpDecRespSize c < 2 ^ 63 → sint.Z n = qpDecRespSize c ∧ sc' = cacheStore (qpDecRespSize c)⌝ ∗
      (⌜qpDecRespSize c < 2 ^ 63⌝ -∗ qpDecRespSubFresh ps c) }}

end spec

end EtcdGrove
end Perennial
