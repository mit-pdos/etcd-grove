/-
`(*etcdserverpb.DefragmentResponse).PbModelSize(cached)` (#37 S4.3 batch D, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbDefragmentResponse.lean`'s header).

- `spec`, on a frozen `DefragmentResponse` (`defragRespRoC`): uncached, the size, and the message fresh for good
  (`defragRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `DefragmentResponse` (`defragRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDefragmentResponse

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
abbrev DefragmentResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : DefragRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ defragRespRoC (GF := GF) l c ∗
      (if fr then defragRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DefragmentResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜defragRespSize c < 2 ^ 63 → sint.Z n = defragRespSize c⌝ ∗
      (⌜cached = false ∧ defragRespSize c < 2 ^ 63⌝ -∗ defragRespFresh l c) }}

/-- See the file header. -/
abbrev DefragmentResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : DefragRespC) (sc : w32) (ph : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ defragRespOwnP (GF := GF) l c sc ph ∗
      (if cached then ⌜sc = cacheStore (defragRespSize c)⌝ ∗ defragRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DefragmentResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, defragRespOwnP l c sc' ph ∗
      ⌜defragRespSize c < 2 ^ 63 → sint.Z n = defragRespSize c ∧ sc' = cacheStore (defragRespSize c)⌝ ∗
      (⌜defragRespSize c < 2 ^ 63⌝ -∗ defragRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
