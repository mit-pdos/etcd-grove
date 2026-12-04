/-
`(*etcdserverpb.AuthUserAddRequest).PbModelSize(cached)` (#37 S4.3 batch F, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbAuthUserAddRequest.lean`'s header).

- `spec`, on a frozen `AuthUserAddRequest` (`authUserAddReqRoC`): uncached, the size, and the message fresh for good
  (`authUserAddReqFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `AuthUserAddRequest` (`authUserAddReqOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserAddRequest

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
abbrev AuthUserAddRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserAddReqC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authUserAddReqRoC (GF := GF) l c ∗
      (if fr then authUserAddReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserAddRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜authUserAddReqSize c < 2 ^ 63 → sint.Z n = authUserAddReqSize c⌝ ∗
      (⌜cached = false ∧ authUserAddReqSize c < 2 ^ 63⌝ -∗ authUserAddReqFresh l c) }}

/-- See the file header. -/
abbrev AuthUserAddRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AuthUserAddReqC) (sc : w32) (po : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authUserAddReqOwnP (GF := GF) l c sc po ∗
      (if cached then ⌜sc = cacheStore (authUserAddReqSize c)⌝ ∗ authUserAddReqSubFresh po c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserAddRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, authUserAddReqOwnP l c sc' po ∗
      ⌜authUserAddReqSize c < 2 ^ 63 → sint.Z n = authUserAddReqSize c ∧ sc' = cacheStore (authUserAddReqSize c)⌝ ∗
      (⌜authUserAddReqSize c < 2 ^ 63⌝ -∗ authUserAddReqSubFresh po c) }}

end spec

end EtcdGrove
end Perennial
