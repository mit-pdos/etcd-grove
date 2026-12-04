/-
`(*etcdserverpb.MemberPromoteResponse).PbModelSize(cached)` (#37 S4.3 batch H, 2026-12-04, `MemberRemoveResponse`'s files renamed, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbMemberPromoteResponse.lean`'s header).

- `spec`, on a frozen `MemberPromoteResponse` (`memberPromoteRespRoC`): uncached, the size, and the message fresh for good
  (`memberPromoteRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `MemberPromoteResponse` (`memberPromoteRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberPromoteResponse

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
abbrev MemberPromoteResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : MemberPromoteRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ memberPromoteRespRoC (GF := GF) l c ∗
      (if fr then memberPromoteRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberPromoteResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜memberPromoteRespSize c < 2 ^ 63 → sint.Z n = memberPromoteRespSize c⌝ ∗
      (⌜cached = false ∧ memberPromoteRespSize c < 2 ^ 63⌝ -∗ memberPromoteRespFresh l c) }}

/-- See the file header. -/
abbrev MemberPromoteResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : MemberPromoteRespC) (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc)
    (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ memberPromoteRespOwnP (GF := GF) l c sc ph ss ps ∗
      (if cached then ⌜sc = cacheStore (memberPromoteRespSize c)⌝ ∗ memberPromoteRespSubFresh ph ps c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberPromoteResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, memberPromoteRespOwnP l c sc' ph ss ps ∗
      ⌜memberPromoteRespSize c < 2 ^ 63 → sint.Z n = memberPromoteRespSize c ∧ sc' = cacheStore (memberPromoteRespSize c)⌝ ∗
      (⌜memberPromoteRespSize c < 2 ^ 63⌝ -∗ memberPromoteRespSubFresh ph ps c) }}

end spec

end EtcdGrove
end Perennial
