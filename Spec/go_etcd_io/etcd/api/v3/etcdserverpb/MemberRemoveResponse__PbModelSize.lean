/-
`(*etcdserverpb.MemberRemoveResponse).PbModelSize(cached)` (#37 S4.3 batch H, 2026-12-04, `LeaseLeasesResponse`'s files with `Member` elements, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbMemberRemoveResponse.lean`'s header).

- `spec`, on a frozen `MemberRemoveResponse` (`memberRemoveRespRoC`): uncached, the size, and the message fresh for good
  (`memberRemoveRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `MemberRemoveResponse` (`memberRemoveRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberRemoveResponse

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
abbrev MemberRemoveResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : MemberRemoveRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ memberRemoveRespRoC (GF := GF) l c ∗
      (if fr then memberRemoveRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberRemoveResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜memberRemoveRespSize c < 2 ^ 63 → sint.Z n = memberRemoveRespSize c⌝ ∗
      (⌜cached = false ∧ memberRemoveRespSize c < 2 ^ 63⌝ -∗ memberRemoveRespFresh l c) }}

/-- See the file header. -/
abbrev MemberRemoveResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : MemberRemoveRespC) (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc)
    (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ memberRemoveRespOwnP (GF := GF) l c sc ph ss ps ∗
      (if cached then ⌜sc = cacheStore (memberRemoveRespSize c)⌝ ∗ memberRemoveRespSubFresh ph ps c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberRemoveResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, memberRemoveRespOwnP l c sc' ph ss ps ∗
      ⌜memberRemoveRespSize c < 2 ^ 63 → sint.Z n = memberRemoveRespSize c ∧ sc' = cacheStore (memberRemoveRespSize c)⌝ ∗
      (⌜memberRemoveRespSize c < 2 ^ 63⌝ -∗ memberRemoveRespSubFresh ph ps c) }}

end spec

end EtcdGrove
end Perennial
