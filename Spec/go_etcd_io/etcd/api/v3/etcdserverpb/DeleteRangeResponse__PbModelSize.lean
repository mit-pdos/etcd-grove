/-
`(*etcdserverpb.DeleteRangeResponse).PbModelSize(cached)` (#37 S4.3, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbDeleteRangeResponse.lean`'s header).

- `spec`, on a frozen `DeleteRangeResponse` (`delRangeRespRoC`): uncached, the size, and the message fresh for good
  (`delRangeRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `DeleteRangeResponse` (`delRangeRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeResponse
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
abbrev DeleteRangeResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : DelRangeRespC) (cached fr : Bool), (cached = true → delRangeRespSize c < 2 ^ 63 → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ delRangeRespRoC (GF := GF) l c ∗
      (if fr then delRangeRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DeleteRangeResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜delRangeRespSize c < 2 ^ 63 → sint.Z n = delRangeRespSize c⌝ ∗
      (⌜cached = false ∧ delRangeRespSize c < 2 ^ 63⌝ -∗ delRangeRespFresh l c) }}

/-- See the file header. -/
abbrev DeleteRangeResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : DelRangeRespC) (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc)
    (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ delRangeRespOwnP (GF := GF) l c sc ph ss ps ∗
      (if cached then ⌜sc = cacheStore (delRangeRespSize c)⌝ ∗ delRangeRespSubFresh ph ps c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DeleteRangeResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, delRangeRespOwnP l c sc' ph ss ps ∗
      ⌜delRangeRespSize c < 2 ^ 63 → sint.Z n = delRangeRespSize c ∧ sc' = cacheStore (delRangeRespSize c)⌝ ∗
      (⌜delRangeRespSize c < 2 ^ 63⌝ -∗ delRangeRespSubFresh ph ps c) }}

/-- **On a reply whose header is lent** (`delRangeRespLent`; #81 s8r, W-b, coordinator-E #81 7430111726):
the uncached call (`proto.Size`'s) returns the size when it fits an `int`, the reply given back. It stores
the caches without setting their flags (the header is not frozen). -/
abbrev DeleteRangeResponse.PbModelSize.specHdrLent : Prop :=
  ∀ (l : Loc) (c : DelRangeRespC) (dqI dqR : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ delRangeRespLent (GF := GF) l dqI dqR c }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DeleteRangeResponse.ty @!! go!"PbModelSize"))
      (Val #false))
  {{ (n : w64), RET #n; ⌜delRangeRespSize c < 2 ^ 63 → sint.Z n = delRangeRespSize c⌝ ∗ delRangeRespLent l dqI dqR c }}

end spec

end EtcdGrove
end Perennial
