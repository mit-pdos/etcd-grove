/-
`(*membershippb.ClusterMemberAttrSetRequest).PbModelSize(cached)` (#37 IRR step 1, as `AuthRoleGrantPermissionRequest`): the size, from its sub-messages'
`PbModelSize(cached)` (`PbClusterMemberAttrSetRequest.lean`'s header).

- `spec`, on a frozen `ClusterMemberAttrSetRequest` (`clusterMemberAttrSetReqRoC`): uncached, the size, and the message fresh for good
  (`clusterMemberAttrSetReqFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `ClusterMemberAttrSetRequest` (`clusterMemberAttrSetReqOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbClusterMemberAttrSetRequest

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
abbrev ClusterMemberAttrSetRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : ClusterMemberAttrSetReqC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ clusterMemberAttrSetReqRoC (GF := GF) l c ∗
      (if fr then clusterMemberAttrSetReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType membershippb.ClusterMemberAttrSetRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜clusterMemberAttrSetReqSize c < 2 ^ 63 → sint.Z n = clusterMemberAttrSetReqSize c⌝ ∗
      (⌜cached = false ∧ clusterMemberAttrSetReqSize c < 2 ^ 63⌝ -∗ clusterMemberAttrSetReqFresh l c) }}

/-- See the file header. -/
abbrev ClusterMemberAttrSetRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : ClusterMemberAttrSetReqC) (sc : w32) (po : Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ clusterMemberAttrSetReqOwnP (GF := GF) l c sc po ∗
      (if cached then ⌜sc = cacheStore (clusterMemberAttrSetReqSize c)⌝ ∗ clusterMemberAttrSetReqSubFresh po c else True) }}
    (App (Val (l @!! go.GoType.PointerType membershippb.ClusterMemberAttrSetRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, clusterMemberAttrSetReqOwnP l c sc' po ∗
      ⌜clusterMemberAttrSetReqSize c < 2 ^ 63 → sint.Z n = clusterMemberAttrSetReqSize c ∧ sc' = cacheStore (clusterMemberAttrSetReqSize c)⌝ ∗
      (⌜clusterMemberAttrSetReqSize c < 2 ^ 63⌝ -∗ clusterMemberAttrSetReqSubFresh po c) }}

end spec

end EtcdGrove
end Perennial
