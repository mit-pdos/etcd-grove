/-
`(*etcdserverpb.LeaseLeasesResponse).PbModelSize(cached)` (#37 S4.3, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbLeaseLeasesResponse.lean`'s header).

- `spec`, on a frozen `LeaseLeasesResponse` (`leaseLeasesRespRoC`): uncached, the size, and the message fresh for good
  (`leaseLeasesRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `LeaseLeasesResponse` (`leaseLeasesRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseLeasesResponse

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
abbrev LeaseLeasesResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : LeaseLeasesRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ leaseLeasesRespRoC (GF := GF) l c ∗
      (if fr then leaseLeasesRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseLeasesResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜leaseLeasesRespSize c < 2 ^ 63 → sint.Z n = leaseLeasesRespSize c⌝ ∗
      (⌜cached = false ∧ leaseLeasesRespSize c < 2 ^ 63⌝ -∗ leaseLeasesRespFresh l c) }}

/-- See the file header. -/
abbrev LeaseLeasesResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : LeaseLeasesRespC) (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc)
    (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ leaseLeasesRespOwnP (GF := GF) l c sc ph ss ps ∗
      (if cached then ⌜sc = cacheStore (leaseLeasesRespSize c)⌝ ∗ leaseLeasesRespSubFresh ph ps c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseLeasesResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, leaseLeasesRespOwnP l c sc' ph ss ps ∗
      ⌜leaseLeasesRespSize c < 2 ^ 63 → sint.Z n = leaseLeasesRespSize c ∧ sc' = cacheStore (leaseLeasesRespSize c)⌝ ∗
      (⌜leaseLeasesRespSize c < 2 ^ 63⌝ -∗ leaseLeasesRespSubFresh ph ps c) }}

end spec

end EtcdGrove
end Perennial
