/-
`(*etcdserverpb.RangeStreamResponse).PbModelSize(cached)` (#101 item 7, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbRangeStreamResponse.lean`'s header).

- `spec`, on a frozen `RangeStreamResponse` (`rangeStreamRespRoC`): uncached, the size, and the message fresh for good
  (`rangeStreamRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache). Each level's witness is guarded by its own size (`guardF`), so
  a message too large for an `int` still leaves its sub-messages' witnesses, as `TxnResponse`'s.
- `specOwned`, on an owned `RangeStreamResponse` (`rangeStreamRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeStreamResponse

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
abbrev RangeStreamResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : RangeStreamRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ rangeStreamRespRoC (GF := GF) l c ∗
      (if fr then rangeStreamRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.RangeStreamResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜rangeStreamRespSize c < 2 ^ 63 → sint.Z n = rangeStreamRespSize c⌝ ∗
      (⌜cached = false⌝ -∗ rangeStreamRespFresh l c) }}

/-- See the file header. -/
abbrev RangeStreamResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : RangeStreamRespC) (sc : w32) (pr : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ rangeStreamRespOwnP (GF := GF) l c sc pr ∗
      (if cached then ⌜rangeStreamRespSize c < 2 ^ 63 → sc = cacheStore (rangeStreamRespSize c)⌝ ∗ rangeStreamRespSubFresh pr c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.RangeStreamResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, rangeStreamRespOwnP l c sc' pr ∗
      ⌜rangeStreamRespSize c < 2 ^ 63 → sint.Z n = rangeStreamRespSize c ∧ sc' = cacheStore (rangeStreamRespSize c)⌝ ∗
      rangeStreamRespSubFresh pr c }}

end spec

end EtcdGrove
end Perennial
