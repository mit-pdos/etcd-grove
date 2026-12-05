/-
`(*etcdserverpb.MemberAddResponse).PbModelSize(cached)` (#37 S4.3 batch H, 2026-12-04, `MemberRemoveResponse`'s files with a singular `Member` (field 2) handled as its `Header` is (`optMember`, as `PutResponse`'s `optKv`), by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbMemberAddResponse.lean`'s header).

- `spec`, on a frozen `MemberAddResponse` (`memberAddRespRoC`): uncached, the size, and the message fresh for good
  (`memberAddRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `MemberAddResponse` (`memberAddRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberAddResponse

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
abbrev MemberAddResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : MemberAddRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ memberAddRespRoC (GF := GF) l c ∗
      (if fr then memberAddRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberAddResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜memberAddRespSize c < 2 ^ 63 → sint.Z n = memberAddRespSize c⌝ ∗
      (⌜cached = false ∧ memberAddRespSize c < 2 ^ 63⌝ -∗ memberAddRespFresh l c) }}

/-- See the file header. -/
abbrev MemberAddResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : MemberAddRespC) (sc : w32) (ph pm : Loc) (ss : GoSlice) (ps : List Loc)
    (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ memberAddRespOwnP (GF := GF) l c sc ph pm ss ps ∗
      (if cached then ⌜sc = cacheStore (memberAddRespSize c)⌝ ∗ memberAddRespSubFresh ph pm ps c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberAddResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, memberAddRespOwnP l c sc' ph pm ss ps ∗
      ⌜memberAddRespSize c < 2 ^ 63 → sint.Z n = memberAddRespSize c ∧ sc' = cacheStore (memberAddRespSize c)⌝ ∗
      (⌜memberAddRespSize c < 2 ^ 63⌝ -∗ memberAddRespSubFresh ph pm ps c) }}

end spec

end EtcdGrove
end Perennial
