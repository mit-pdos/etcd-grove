/-
`(*etcdserverpb.PutResponse).PbModelSize(cached)` (#37 S4.1): the size, from its sub-messages'
`PbModelSize(cached)` (`PbPutResponse.lean`'s header).

- `spec`, on a frozen `PutResponse` (`putRespRoC`): uncached, the size, and the message fresh for good
  (`putRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `PutResponse` (`putRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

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
abbrev PutResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : PutRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ putRespRoC (GF := GF) l c ∗
      (if fr then putRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.PutResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜putRespSize c < 2 ^ 63 → sint.Z n = putRespSize c⌝ ∗
      (⌜cached = false ∧ putRespSize c < 2 ^ 63⌝ -∗ putRespFresh l c) }}

/-- See the file header. -/
abbrev PutResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : PutRespC) (sc : w32) (ph pk : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ putRespOwnP (GF := GF) l c sc ph pk ∗
      (if cached then ⌜sc = cacheStore (putRespSize c)⌝ ∗ putRespSubFresh ph pk c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.PutResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, putRespOwnP l c sc' ph pk ∗
      ⌜putRespSize c < 2 ^ 63 → sint.Z n = putRespSize c ∧ sc' = cacheStore (putRespSize c)⌝ ∗
      (⌜putRespSize c < 2 ^ 63⌝ -∗ putRespSubFresh ph pk c) }}

end spec

end EtcdGrove
end Perennial
