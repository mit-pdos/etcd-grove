/-
`(*lessor).revokeExpiredLeases()` (`server/lease/lessor.go:638-663`). Lean-first (no Rocq
counterpart); prove-ps2-newlessor3, 2026-11-21.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LessorBackend
public import Proof.go_etcd_io.etcd.server.v3.lease.NoExpiryCond

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.lease lease

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- `le.revokeExpiredLeases()`, the expiry loop's (its reader slot, its token of the notifier's
cell, the level-0 token): under the read lock, if primary, the expired leases of the map
(`findExpiredLeases`); if any, sent on `expiredC` unless the receiver is busy or the lessor stops
(`select` with a `default`). Each slice sent meets `expiredC`'s predicate (`lessorExpiredC lp GA`). (#90 D1 (a) P3b) With the lessor's cap facts at the cap bit `cap`: its TTL pin `Wt` with the pin's law at
`cap` and `lessorCap γl cap`, from which the expiry search's run-bound tie source is made (`runTieSrc_of_mu`); every
caller is at `cap = false` until the dist start sets it. -/
abbrev lease.lessor.revokeExpiredLeases.spec : Prop :=
  ∀ (lp : Loc) (γl : GName) (GA : w64 → IProp GF) (ri : _root_.Perennial.time.Duration) (cap : Bool) (N : Prop)
    (Wt : GName → w64 → Int → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ lessorInv lp γl ∗
      lessorTtlPin γl Wt ∗ lessorCap γl cap ∗
      □ (∀ (id : w64) (t : Int), Wt γl id t -∗ ⌜cap = true → t = 946080000⌝) ∗
      ⌜N → noExpiryCondE cap⌝ ∗
      lessorCfg lp ∗ lessorExpiredC lp GA N ∗ lessorGuard γl GA ∗
      lF go!"expiredLeaseRetryInterval" lp ↦□ ri ∗ lessorRd lp γl ∗ notifRTok γl ∗
      levelTok leaseLvl ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ }}
    (App (Val (lp @!! go.GoType.PointerType lessor.ty @!! go!"revokeExpiredLeases")) (Val #()))
  {{ RET #(); lessorRd lp γl ∗ notifRTok γl ∗ levelTok leaseLvl }}

end spec

end EtcdGrove
end Perennial
