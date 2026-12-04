/-
`(*etcdserverpb.ResponseOp).PbModelSize(cached)` (#37 S4.3 batch E): the size, from its member's
`PbModelSize(cached)`; mutually recursive with `TxnResponse.PbModelSize` (proved together,
`ResponseOp__PbModelSize.lean`, by induction on the size).

- `spec`, on a frozen `ResponseOp` (`respOpRoC`): uncached, the size, and the message fresh for good
  (`respOpFresh`: its own flag and its member's witness); cached, **only under the witness** (`cached = true →
  fr = true`, as `RangeResponse`'s: a cached recompute adds the member's cached size).
- `specOwned`, on an owned `ResponseOp` (`respOpOwnP`, a frozen member): uncached, or cached with the cache
  already `cacheStore` of the size and the member fresh, the size; the cache then `cacheStore` of it and the
  member fresh.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseOwn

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
abbrev ResponseOp.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : RespOpC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ respOpRoC (GF := GF) l c ∗
      (if fr then respOpFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.ResponseOp.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜respOpSize c < 2 ^ 63 → sint.Z n = respOpSize c⌝ ∗
      (⌜cached = false ∧ respOpSize c < 2 ^ 63⌝ -∗ respOpFresh l c) }}

/-- See the file header. -/
abbrev ResponseOp.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : RespOpC) (sc : w32) (iv : GoInterface) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ respOpOwnP (GF := GF) l c sc iv ∗
      (if cached then ⌜sc = cacheStore (respOpSize c)⌝ ∗ respOpUFresh iv c.resp else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.ResponseOp.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, respOpOwnP l c sc' iv ∗
      ⌜respOpSize c < 2 ^ 63 → sint.Z n = respOpSize c ∧ sc' = cacheStore (respOpSize c)⌝ ∗
      (⌜respOpSize c < 2 ^ 63⌝ -∗ respOpUFresh iv c.resp) }}

end spec

end EtcdGrove
end Perennial
