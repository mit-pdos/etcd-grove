/-
`(*etcdserverpb.MoveLeaderResponse).PbModelSize(cached)` (#37 S4.3 batch D, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbMoveLeaderResponse.lean`'s header).

- `spec`, on a frozen `MoveLeaderResponse` (`moveLeaderRespRoC`): uncached, the size, and the message fresh for good
  (`moveLeaderRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `MoveLeaderResponse` (`moveLeaderRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMoveLeaderResponse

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
abbrev MoveLeaderResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : MoveLeaderRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ moveLeaderRespRoC (GF := GF) l c ∗
      (if fr then moveLeaderRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MoveLeaderResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜moveLeaderRespSize c < 2 ^ 63 → sint.Z n = moveLeaderRespSize c⌝ ∗
      (⌜cached = false ∧ moveLeaderRespSize c < 2 ^ 63⌝ -∗ moveLeaderRespFresh l c) }}

/-- See the file header. -/
abbrev MoveLeaderResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : MoveLeaderRespC) (sc : w32) (ph : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ moveLeaderRespOwnP (GF := GF) l c sc ph ∗
      (if cached then ⌜sc = cacheStore (moveLeaderRespSize c)⌝ ∗ moveLeaderRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MoveLeaderResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, moveLeaderRespOwnP l c sc' ph ∗
      ⌜moveLeaderRespSize c < 2 ^ 63 → sint.Z n = moveLeaderRespSize c ∧ sc' = cacheStore (moveLeaderRespSize c)⌝ ∗
      (⌜moveLeaderRespSize c < 2 ^ 63⌝ -∗ moveLeaderRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
