/-
`(*etcdserverpb.CompactionResponse).PbModelSize(cached)` (#37 S4.3, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbCompactionResponse.lean`'s header).

- `spec`, on a frozen `CompactionResponse` (`compactRespRoC`): uncached, the size, and the message fresh for good
  (`compactRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `CompactionResponse` (`compactRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompactionResponse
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
abbrev CompactionResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : CompactRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ compactRespRoC (GF := GF) l c ∗
      (if fr then compactRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.CompactionResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜compactRespSize c < 2 ^ 63 → sint.Z n = compactRespSize c⌝ ∗
      (⌜cached = false ∧ compactRespSize c < 2 ^ 63⌝ -∗ compactRespFresh l c) }}

/-- See the file header. -/
abbrev CompactionResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : CompactRespC) (sc : w32) (ph : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ compactRespOwnP (GF := GF) l c sc ph ∗
      (if cached then ⌜sc = cacheStore (compactRespSize c)⌝ ∗ compactRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.CompactionResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, compactRespOwnP l c sc' ph ∗
      ⌜compactRespSize c < 2 ^ 63 → sint.Z n = compactRespSize c ∧ sc' = cacheStore (compactRespSize c)⌝ ∗
      (⌜compactRespSize c < 2 ^ 63⌝ -∗ compactRespSubFresh ph c) }}

/-- **On a reply whose header is lent** (`compactRespLent`; #81 s8r, W-b, coordinator-E #81 7430111726):
the uncached call (`proto.Size`'s) returns the size when it fits an `int`, the reply given back. It stores
the caches without setting their flags (the header is not frozen). -/
abbrev CompactionResponse.PbModelSize.specHdrLent : Prop :=
  ∀ (l : Loc) (c : CompactRespC) (dqI dqR : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ compactRespLent (GF := GF) l dqI dqR c }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.CompactionResponse.ty @!! go!"PbModelSize"))
      (Val #false))
  {{ (n : w64), RET #n; ⌜compactRespSize c < 2 ^ 63 → sint.Z n = compactRespSize c⌝ ∗ compactRespLent l dqI dqR c }}

end spec

end EtcdGrove
end Perennial
