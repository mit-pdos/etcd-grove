/-
`(*etcdserverpb.SnapshotResponse).PbModelSize(cached)` (#37 S4.3 batch I, `LeaseGrantResponse`'s with its `TTL` the bytes `Blob`): the size, from its sub-messages'
`PbModelSize(cached)` (`PbSnapshotResponse.lean`'s header).

- `spec`, on a frozen `SnapshotResponse` (`snapshotRespRoC`): uncached, the size, and the message fresh for good
  (`snapshotRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `SnapshotResponse` (`snapshotRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSnapshotResponse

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
abbrev SnapshotResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : SnapshotRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ snapshotRespRoC (GF := GF) l c ∗
      (if fr then snapshotRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.SnapshotResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜snapshotRespSize c < 2 ^ 63 → sint.Z n = snapshotRespSize c⌝ ∗
      (⌜cached = false ∧ snapshotRespSize c < 2 ^ 63⌝ -∗ snapshotRespFresh l c) }}

/-- See the file header. -/
abbrev SnapshotResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : SnapshotRespC) (sc : w32) (ph : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ snapshotRespOwnP (GF := GF) l c sc ph ∗
      (if cached then ⌜sc = cacheStore (snapshotRespSize c)⌝ ∗ snapshotRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.SnapshotResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, snapshotRespOwnP l c sc' ph ∗
      ⌜snapshotRespSize c < 2 ^ 63 → sint.Z n = snapshotRespSize c ∧ sc' = cacheStore (snapshotRespSize c)⌝ ∗
      (⌜snapshotRespSize c < 2 ^ 63⌝ -∗ snapshotRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
