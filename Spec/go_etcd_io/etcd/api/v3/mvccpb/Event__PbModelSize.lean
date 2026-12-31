/-
`(*mvccpb.Event).PbModelSize(cached)` (#37 S4.3 batch G): the size, from its sub-messages'
`PbModelSize(cached)` (`PbEvent.lean`'s header).

- `spec`, on a frozen `Event` (`eventRoC`): uncached, the size, and the message fresh for good
  (`eventFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `Event` (`eventOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbEvent

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev mvccpb.Event.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : EventC) (cached fr : Bool), (cached = true → eventSize c < 2 ^ 63 → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ eventRoC (GF := GF) l c ∗
      (if fr then eventFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType mvccpb.Event.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜eventSize c < 2 ^ 63 → sint.Z n = eventSize c⌝ ∗
      (⌜cached = false ∧ eventSize c < 2 ^ 63⌝ -∗ eventFresh l c) }}

/-- See the file header. -/
abbrev mvccpb.Event.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : EventC) (sc : w32) (pk pp : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ eventOwnP (GF := GF) l c sc pk pp ∗
      (if cached then ⌜sc = cacheStore (eventSize c)⌝ ∗ eventSubFresh pk pp c else True) }}
    (App (Val (l @!! go.GoType.PointerType mvccpb.Event.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, eventOwnP l c sc' pk pp ∗
      ⌜eventSize c < 2 ^ 63 → sint.Z n = eventSize c ∧ sc' = cacheStore (eventSize c)⌝ ∗
      (⌜eventSize c < 2 ^ 63⌝ -∗ eventSubFresh pk pp c) }}

end spec

end EtcdGrove
end Perennial
