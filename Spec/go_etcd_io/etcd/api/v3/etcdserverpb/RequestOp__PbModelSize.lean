/-
`(*etcdserverpb.RequestOp).PbModelSize(cached)` (#37 S4.3 batch E): the size, from its member's
`PbModelSize(cached)`; mutually recursive with `TxnRequest.PbModelSize` (proved together,
`RequestOp__PbModelSize.lean`, by induction on the size).

- `spec`, on a frozen `RequestOp` (`reqOpRoC`): uncached, the size, and the message fresh for good
  (`reqOpFresh`: its own flag and its member's witness); cached, **only under the witness** (`cached = true →
  fr = true`, as `RangeResponse`'s: a cached recompute adds the member's cached size).
- `specOwned`, on an owned `RequestOp` (`reqOpOwnP`, a frozen member): uncached, or cached with the cache
  already `cacheStore` of the size and the member fresh, the size; the cache then `cacheStore` of it and the
  member fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestOwn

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
abbrev RequestOp.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : ReqOpC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ reqOpRoC (GF := GF) l c ∗
      (if fr then reqOpFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.RequestOp.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜reqOpSize c < 2 ^ 63 → sint.Z n = reqOpSize c⌝ ∗
      (⌜cached = false ∧ reqOpSize c < 2 ^ 63⌝ -∗ reqOpFresh l c) }}

/-- See the file header. -/
abbrev RequestOp.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : ReqOpC) (sc : w32) (iv : GoInterface) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ reqOpOwnP (GF := GF) l c sc iv ∗
      (if cached then ⌜sc = cacheStore (reqOpSize c)⌝ ∗ reqOpUFresh iv c.req else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.RequestOp.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, reqOpOwnP l c sc' iv ∗
      ⌜reqOpSize c < 2 ^ 63 → sint.Z n = reqOpSize c ∧ sc' = cacheStore (reqOpSize c)⌝ ∗
      (⌜reqOpSize c < 2 ^ 63⌝ -∗ reqOpUFresh iv c.req) }}

end spec

end EtcdGrove
end Perennial
