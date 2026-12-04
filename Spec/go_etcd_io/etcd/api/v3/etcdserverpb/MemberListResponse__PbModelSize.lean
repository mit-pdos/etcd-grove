/-
`(*etcdserverpb.MemberListResponse).PbModelSize(cached)` (#37 S4.3 batch H, 2026-12-04, `MemberRemoveResponse`'s files renamed, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbMemberListResponse.lean`'s header).

- `spec`, on a frozen `MemberListResponse` (`memberListRespRoC`): uncached, the size, and the message fresh for good
  (`memberListRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `MemberListResponse` (`memberListRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberListResponse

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
abbrev MemberListResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : MemberListRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ memberListRespRoC (GF := GF) l c ∗
      (if fr then memberListRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberListResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜memberListRespSize c < 2 ^ 63 → sint.Z n = memberListRespSize c⌝ ∗
      (⌜cached = false ∧ memberListRespSize c < 2 ^ 63⌝ -∗ memberListRespFresh l c) }}

/-- See the file header. -/
abbrev MemberListResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : MemberListRespC) (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc)
    (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ memberListRespOwnP (GF := GF) l c sc ph ss ps ∗
      (if cached then ⌜sc = cacheStore (memberListRespSize c)⌝ ∗ memberListRespSubFresh ph ps c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberListResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, memberListRespOwnP l c sc' ph ss ps ∗
      ⌜memberListRespSize c < 2 ^ 63 → sint.Z n = memberListRespSize c ∧ sc' = cacheStore (memberListRespSize c)⌝ ∗
      (⌜memberListRespSize c < 2 ^ 63⌝ -∗ memberListRespSubFresh ph ps c) }}

end spec

end EtcdGrove
end Perennial
