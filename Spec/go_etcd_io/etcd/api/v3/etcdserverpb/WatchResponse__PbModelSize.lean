/-
`(*etcdserverpb.WatchResponse).PbModelSize(cached)` (#37 S4.3 batch G, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbWatchResponse.lean`'s header).

- `spec`, on a frozen `WatchResponse` (`watchRespRoC`): uncached, the size, and the message fresh for good
  (`watchRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `WatchResponse` (`watchRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
- `specOwnedV` (2026-12-21, `v3rpc.sendFragments`): `specOwned` with the struct value named (`watchRespOwnV`):
  the call changes its size cache only (`specOwned` follows from it).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchResponseOwnV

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
abbrev WatchResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : WatchRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ watchRespRoC (GF := GF) l c ∗
      (if fr then watchRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜watchRespSize c < 2 ^ 63 → sint.Z n = watchRespSize c⌝ ∗
      (⌜cached = false ∧ watchRespSize c < 2 ^ 63⌝ -∗ watchRespFresh l c) }}

/-- See the file header. -/
abbrev WatchResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : WatchRespC) (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc)
    (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ watchRespOwnP (GF := GF) l c sc ph ss ps ∗
      (if cached then ⌜sc = cacheStore (watchRespSize c)⌝ ∗ watchRespSubFresh ph ps c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, watchRespOwnP l c sc' ph ss ps ∗
      ⌜watchRespSize c < 2 ^ 63 → sint.Z n = watchRespSize c ∧ sc' = cacheStore (watchRespSize c)⌝ ∗
      (⌜watchRespSize c < 2 ^ 63⌝ -∗ watchRespSubFresh ph ps c) }}

/-- See the file header. -/
abbrev WatchResponse.PbModelSize.specOwnedV : Prop :=
  ∀ (l : Loc) (v : etcdserverpb.WatchResponse) (c : WatchRespC) (ps : List Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ watchRespOwnV (GF := GF) l v c ps ∗
      (if cached then ⌜v.sizeCache' = cacheStore (watchRespSize c)⌝ ∗ watchRespSubFresh v.Header' ps c
       else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, watchRespOwnV l { v with sizeCache' := sc' } c ps ∗
      ⌜watchRespSize c < 2 ^ 63 → sint.Z n = watchRespSize c ∧ sc' = cacheStore (watchRespSize c)⌝ ∗
      (⌜watchRespSize c < 2 ^ 63⌝ -∗ watchRespSubFresh v.Header' ps c) }}

end spec

end EtcdGrove
end Perennial
