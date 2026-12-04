/-
`(*etcdserverpb.WatchRequest).PbModelSize(cached)` (#37 S4.3 batch G): the size, from its member's
`PbModelSize(cached)` (`WatchRequest`'s, batch E, without the recursion).

- `spec`, on a frozen `WatchRequest` (`watchReqRoC`): uncached, the size, and the message fresh for good
  (`watchReqFresh`: its own flag and its member's witness); cached, **only under the witness** (`cached = true →
  fr = true`, as `RangeResponse`'s: a cached recompute adds the member's cached size).
- `specOwned`, on an owned `WatchRequest` (`watchReqOwnP`, a frozen member): uncached, or cached with the cache
  already `cacheStore` of the size and the member fresh, the size; the cache then `cacheStore` of it and the
  member fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchRequest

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
abbrev WatchRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : WatchReqC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ watchReqRoC (GF := GF) l c ∗
      (if fr then watchReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜watchReqSize c < 2 ^ 63 → sint.Z n = watchReqSize c⌝ ∗
      (⌜cached = false ∧ watchReqSize c < 2 ^ 63⌝ -∗ watchReqFresh l c) }}

/-- See the file header. -/
abbrev WatchRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : WatchReqC) (sc : w32) (iv : GoInterface) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ watchReqOwnP (GF := GF) l c sc iv ∗
      (if cached then ⌜sc = cacheStore (watchReqSize c)⌝ ∗ watchReqUFresh iv c.req else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, watchReqOwnP l c sc' iv ∗
      ⌜watchReqSize c < 2 ^ 63 → sint.Z n = watchReqSize c ∧ sc' = cacheStore (watchReqSize c)⌝ ∗
      (⌜watchReqSize c < 2 ^ 63⌝ -∗ watchReqUFresh iv c.req) }}

end spec

end EtcdGrove
end Perennial
