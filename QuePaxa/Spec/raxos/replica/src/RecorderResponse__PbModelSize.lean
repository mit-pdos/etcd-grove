/-
`(*raxos.replica.src.RecorderResponse).PbModelSize(cached)` (#37 S4 QuePaxa, pb37-h-qpx3): the size, from its sub-messages'
`PbModelSize(cached)` (`PbRecorderResponse.lean`'s header).

- `spec`, on a frozen `RecorderResponse` (`qpRrRoC`): uncached, the size, and the message fresh for good
  (`qpRrFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `RecorderResponse` (`qpRrOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbRecorderResponse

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
abbrev QpxRecorderResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : QpRrC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpRrRoC (GF := GF) l c ∗
      (if fr then qpRrFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.RecorderResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜qpRrSize c < 2 ^ 63 → sint.Z n = qpRrSize c⌝ ∗
      (⌜cached = false ∧ qpRrSize c < 2 ^ 63⌝ -∗ qpRrFresh l c) }}

/-- See the file header. -/
abbrev QpxRecorderResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : QpRrC) (sc : w32) (pk pp : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpRrOwnP (GF := GF) l c sc pk pp ∗
      (if cached then ⌜sc = cacheStore (qpRrSize c)⌝ ∗ qpRrSubFresh pk pp c else True) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.RecorderResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, qpRrOwnP l c sc' pk pp ∗
      ⌜qpRrSize c < 2 ^ 63 → sint.Z n = qpRrSize c ∧ sc' = cacheStore (qpRrSize c)⌝ ∗
      (⌜qpRrSize c < 2 ^ 63⌝ -∗ qpRrSubFresh pk pp c) }}

end spec

end EtcdGrove
end Perennial
