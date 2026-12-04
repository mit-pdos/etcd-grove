/-
`(*raxos.replica.src.Decisions).PbModelSize(cached)` (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.LeaseLeasesResponse's files renamed, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbDecisions.lean`'s header).

- `spec`, on a frozen `Decisions` (`qpDecsRoC`): uncached, the size, and the message fresh for good
  (`qpDecsFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `Decisions` (`qpDecsOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecisions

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
abbrev QpxDecisions.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : QpDecsC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpDecsRoC (GF := GF) l c ∗
      (if fr then qpDecsFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.Decisions.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜qpDecsSize c < 2 ^ 63 → sint.Z n = qpDecsSize c⌝ ∗
      (⌜cached = false ∧ qpDecsSize c < 2 ^ 63⌝ -∗ qpDecsFresh l c) }}

/-- See the file header. -/
abbrev QpxDecisions.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : QpDecsC) (sc : w32) (ss : GoSlice) (ps : List Loc)
    (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpDecsOwnP (GF := GF) l c sc ss ps ∗
      (if cached then ⌜sc = cacheStore (qpDecsSize c)⌝ ∗ qpDecsSubFresh ps c else True) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.Decisions.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, qpDecsOwnP l c sc' ss ps ∗
      ⌜qpDecsSize c < 2 ^ 63 → sint.Z n = qpDecsSize c ∧ sc' = cacheStore (qpDecsSize c)⌝ ∗
      (⌜qpDecsSize c < 2 ^ 63⌝ -∗ qpDecsSubFresh ps c) }}

end spec

end EtcdGrove
end Perennial
