/-
`(*etcdserverpb.HashKVResponse).PbModelSize(cached)` (#37 S4.3 batch I, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbHashKVResponse.lean`'s header).

- `spec`, on a frozen `HashKVResponse` (`hashKVRespRoC`): uncached, the size, and the message fresh for good
  (`hashKVRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `HashKVResponse` (`hashKVRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashKVResponse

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
abbrev HashKVResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : HashKVRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ hashKVRespRoC (GF := GF) l c ∗
      (if fr then hashKVRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.HashKVResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜hashKVRespSize c < 2 ^ 63 → sint.Z n = hashKVRespSize c⌝ ∗
      (⌜cached = false ∧ hashKVRespSize c < 2 ^ 63⌝ -∗ hashKVRespFresh l c) }}

/-- See the file header. -/
abbrev HashKVResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : HashKVRespC) (sc : w32) (ph : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ hashKVRespOwnP (GF := GF) l c sc ph ∗
      (if cached then ⌜sc = cacheStore (hashKVRespSize c)⌝ ∗ hashKVRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.HashKVResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, hashKVRespOwnP l c sc' ph ∗
      ⌜hashKVRespSize c < 2 ^ 63 → sint.Z n = hashKVRespSize c ∧ sc' = cacheStore (hashKVRespSize c)⌝ ∗
      (⌜hashKVRespSize c < 2 ^ 63⌝ -∗ hashKVRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
