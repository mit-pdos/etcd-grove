/-
`(*etcdserverpb.MemberUpdateResponse).PbModelSize(cached)` (#37 S4.3 batch H, 2026-12-04, `MemberRemoveResponse`'s files renamed, by the S4.1 recipe): the size, from its sub-messages'
`PbModelSize(cached)` (`PbMemberUpdateResponse.lean`'s header).

- `spec`, on a frozen `MemberUpdateResponse` (`memberUpdRespRoC`): uncached, the size, and the message fresh for good
  (`memberUpdRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `MemberUpdateResponse` (`memberUpdRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberUpdateResponse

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
abbrev MemberUpdateResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : MemberUpdRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ memberUpdRespRoC (GF := GF) l c ∗
      (if fr then memberUpdRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberUpdateResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜memberUpdRespSize c < 2 ^ 63 → sint.Z n = memberUpdRespSize c⌝ ∗
      (⌜cached = false ∧ memberUpdRespSize c < 2 ^ 63⌝ -∗ memberUpdRespFresh l c) }}

/-- See the file header. -/
abbrev MemberUpdateResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : MemberUpdRespC) (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc)
    (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ memberUpdRespOwnP (GF := GF) l c sc ph ss ps ∗
      (if cached then ⌜sc = cacheStore (memberUpdRespSize c)⌝ ∗ memberUpdRespSubFresh ph ps c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberUpdateResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, memberUpdRespOwnP l c sc' ph ss ps ∗
      ⌜memberUpdRespSize c < 2 ^ 63 → sint.Z n = memberUpdRespSize c ∧ sc' = cacheStore (memberUpdRespSize c)⌝ ∗
      (⌜memberUpdRespSize c < 2 ^ 63⌝ -∗ memberUpdRespSubFresh ph ps c) }}

end spec

end EtcdGrove
end Perennial
