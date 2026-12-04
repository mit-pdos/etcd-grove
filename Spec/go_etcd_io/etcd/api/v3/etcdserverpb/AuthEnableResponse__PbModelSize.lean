/-
`(*etcdserverpb.AuthEnableResponse).PbModelSize(cached)` (#37 S4.3 batch D, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbAuthEnableResponse.lean`'s header).

- `spec`, on a frozen `AuthEnableResponse` (`authEnableRespRoC`): uncached, the size, and the message fresh for good
  (`authEnableRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `AuthEnableResponse` (`authEnableRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthEnableResponse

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
abbrev AuthEnableResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AuthEnableRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authEnableRespRoC (GF := GF) l c ∗
      (if fr then authEnableRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthEnableResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜authEnableRespSize c < 2 ^ 63 → sint.Z n = authEnableRespSize c⌝ ∗
      (⌜cached = false ∧ authEnableRespSize c < 2 ^ 63⌝ -∗ authEnableRespFresh l c) }}

/-- See the file header. -/
abbrev AuthEnableResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AuthEnableRespC) (sc : w32) (ph : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authEnableRespOwnP (GF := GF) l c sc ph ∗
      (if cached then ⌜sc = cacheStore (authEnableRespSize c)⌝ ∗ authEnableRespSubFresh ph c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthEnableResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, authEnableRespOwnP l c sc' ph ∗
      ⌜authEnableRespSize c < 2 ^ 63 → sint.Z n = authEnableRespSize c ∧ sc' = cacheStore (authEnableRespSize c)⌝ ∗
      (⌜authEnableRespSize c < 2 ^ 63⌝ -∗ authEnableRespSubFresh ph c) }}

end spec

end EtcdGrove
end Perennial
