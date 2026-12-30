/-
`(*etcdserverpb.RangeResponse).PbModelSize(cached)` (#37 S4.3, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbRangeResponse.lean`'s header).

- `spec`, on a frozen `RangeResponse` (`rangeRespRoC`): uncached, the size, and the message fresh for good
  (`rangeRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `RangeResponse` (`rangeRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbReplyLent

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
abbrev RangeResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : RangeRespC) (cached fr : Bool), (cached = true → rangeRespSize c < 2 ^ 63 → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ rangeRespRoC (GF := GF) l c ∗
      (if fr then rangeRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.RangeResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜rangeRespSize c < 2 ^ 63 → sint.Z n = rangeRespSize c⌝ ∗
      (⌜cached = false ∧ rangeRespSize c < 2 ^ 63⌝ -∗ rangeRespFresh l c) }}

/-- See the file header. -/
abbrev RangeResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : RangeRespC) (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc)
    (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ rangeRespOwnP (GF := GF) l c sc ph ss ps ∗
      (if cached then ⌜sc = cacheStore (rangeRespSize c)⌝ ∗ rangeRespSubFresh ph ps c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.RangeResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, rangeRespOwnP l c sc' ph ss ps ∗
      ⌜rangeRespSize c < 2 ^ 63 → sint.Z n = rangeRespSize c ∧ sc' = cacheStore (rangeRespSize c)⌝ ∗
      (⌜rangeRespSize c < 2 ^ 63⌝ -∗ rangeRespSubFresh ph ps c) }}

/-- **On a reply whose header is lent** (`rangeRespLent`; #81 s8r, W-b, coordinator-E #81 7430111726):
the uncached call (`proto.Size`'s) returns the size when it fits an `int`, the reply given back. It stores
the caches without setting their flags (the header is not frozen). -/
abbrev RangeResponse.PbModelSize.specHdrLent : Prop :=
  ∀ (l : Loc) (c : RangeRespC) (dqI dqR : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ rangeRespLent (GF := GF) l dqI dqR c }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.RangeResponse.ty @!! go!"PbModelSize"))
      (Val #false))
  {{ (n : w64), RET #n; ⌜rangeRespSize c < 2 ^ 63 → sint.Z n = rangeRespSize c⌝ ∗ rangeRespLent l dqI dqR c }}

end spec

end EtcdGrove
end Perennial
