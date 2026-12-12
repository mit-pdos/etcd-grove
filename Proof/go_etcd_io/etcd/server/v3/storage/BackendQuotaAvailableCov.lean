/-
S18 (`backendUnderQuota` coverage): untrusted concrete specifications and proofs for
`storage.BackendQuota.Available` and `storage.NewBackendQuota` (`server/storage/quota.go:75-134`),
without modifying any trusted spec or axiom.

1. `storage.BackendQuota.Available.wp_exact`: preserves `storage.BackendQuota.Cost.spec`'s exact
   wire-model cost over `storage.quotaReqOkM`, records that zero cost bypasses `q.be.Size()`,
   parameterizes the nonzero branch by a caller-supplied `Size` WP `(Psize, Qsize b)` over the
   captured receiver `b` and returned word `sz`, and keeps the exact signed wrapping comparison
   `decide (sint.Z (sz + c) < sint.Z mx)`.
2. `storage.BackendQuota.Available.wp_zero_cost`: proves zero-cost requests (`rm.fits ∧ rm.cost = 0`,
   such as a `Txn` with no puts in either branch) return `true` without any `Size` spec.
3. `storage.BackendQuota.Available.wp_erasure`: recovers the existing `storage.BackendQuota.Available.spec`
   by erasing `availPost`.
4. Exact threshold, wraparound, wire-model charge, and stale-handle swap corollaries and witnesses.
5. `storage.NewBackendQuota.wp_concrete`: proves the real translated `NewBackendQuota` body returns
   `*passthroughQuota` for `cfg < 0`, `*BackendQuota` at `DefaultQuotaBytes` (2 GiB) for `cfg = 0`,
   and `*BackendQuota` at `cfg` for `cfg > 0`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.BackendQuota__Available
public import Spec.go_etcd_io.etcd.server.v3.storage.BackendQuota__Cost
public import Spec.go_etcd_io.etcd.server.v3.storage.passthroughQuota__Available
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Size
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Int64
public import Spec.github_com.dustin.go_humanize.Bytes
public import Proof.sync.OnceLend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3 go_uber_org

/-! ## Pure arithmetic lemmas and witnesses for `Available` and `Cost` -/

namespace storage

/-- Signed 64-bit comparison when cost is positive and `sz + cost` does not wrap `int64`. -/
theorem avail_cmp_eq_nat (sz c mx : w64) (cost : Nat)
    (hc : sint.Z c = (cost : Int)) (hsz0 : 0 ≤ sint.Z sz)
    (hnoWrap : sint.Z sz + (cost : Int) < 2 ^ 63) :
    decide (sint.Z (sz + c) < sint.Z mx) = decide (sint.Z sz + (cost : Int) < sint.Z mx) := by
  have hsum : sint.Z (sz + c) = sint.Z sz + (cost : Int) := by
    have : 0 ≤ (cost : Int) := Int.natCast_nonneg cost
    word
  rw [hsum]

/-- Exact threshold boundary (`sz + cost = mx`, no wraparound): `Available`'s strict `<` returns `false`. -/
theorem avail_cmp_boundary_eq_false (sz c mx : w64) (cost : Nat)
    (hc : sint.Z c = (cost : Int)) (hsz0 : 0 ≤ sint.Z sz)
    (hnoWrap : sint.Z sz + (cost : Int) < 2 ^ 63)
    (heq : sint.Z sz + (cost : Int) = sint.Z mx) :
    decide (sint.Z (sz + c) < sint.Z mx) = false := by
  rw [avail_cmp_eq_nat sz c mx cost hc hsz0 hnoWrap, heq]
  simp

/-- At or above quota (`mx ≤ sz + cost`, no wraparound): strict `<` returns `false`. -/
theorem avail_cmp_ge_false (sz c mx : w64) (cost : Nat)
    (hc : sint.Z c = (cost : Int)) (hsz0 : 0 ≤ sint.Z sz)
    (hnoWrap : sint.Z sz + (cost : Int) < 2 ^ 63)
    (hge : sint.Z mx ≤ sint.Z sz + (cost : Int)) :
    decide (sint.Z (sz + c) < sint.Z mx) = false := by
  rw [avail_cmp_eq_nat sz c mx cost hc hsz0 hnoWrap]
  exact decide_eq_false (by omega)

/-- Strictly below quota (`sz + cost < mx`, no wraparound): strict `<` returns `true`. -/
theorem avail_cmp_below_true (sz c mx : w64) (cost : Nat)
    (hc : sint.Z c = (cost : Int)) (hsz0 : 0 ≤ sint.Z sz)
    (hnoWrap : sint.Z sz + (cost : Int) < 2 ^ 63)
    (hlt : sint.Z sz + (cost : Int) < sint.Z mx) :
    decide (sint.Z (sz + c) < sint.Z mx) = true := by
  rw [avail_cmp_eq_nat sz c mx cost hc hsz0 hnoWrap]
  exact decide_eq_true hlt

/-- Witness 1: 64-byte positive quota, size 0, `LeaseGrant` (cost 64) fails (`0 + 64 < 64` is false). -/
theorem witness_leaseGrant_64_fails :
    QuotaReq.leaseGrant.fits ∧
    QuotaReq.leaseGrant.cost = 64 ∧
    decide (sint.Z (W64 0 + W64 64) < sint.Z (W64 64)) = false := by
  refine ⟨by simp only [QuotaReq.fits, QuotaReq.cost]; omega, rfl, by decide⟩

/-- Witness 2: 1 MiB quota, size 24576, 1-byte key + 1,023,743-byte value => cost 1,024,000,
sum = 1,048,576 = 1 MiB => fails (strict `<`). -/
theorem witness_put_1MiB_boundary_fails (o : OpFull)
    (hk : o.key.length = 1) (hv : o.val.length = 1023743) :
    (QuotaReq.put o).fits ∧
    (QuotaReq.put o).cost = 1024000 ∧
    decide (sint.Z (W64 24576 + W64 1024000) < sint.Z (W64 1048576)) = false := by
  refine ⟨?_, ?_, by decide⟩
  · simp only [QuotaReq.fits, QuotaReq.cost, putCost]; omega
  · simp only [QuotaReq.cost, putCost]; omega

/-- Witness 3: one byte below 1 MiB (1-byte key + 1,023,742-byte value => cost 1,023,999,
sum = 1,048,575 < 1,048,576) => passes. -/
theorem witness_put_1MiB_below_passes (o : OpFull)
    (hk : o.key.length = 1) (hv : o.val.length = 1023742) :
    (QuotaReq.put o).fits ∧
    (QuotaReq.put o).cost = 1023999 ∧
    decide (sint.Z (W64 24576 + W64 1023999) < sint.Z (W64 1048576)) = true := by
  refine ⟨?_, ?_, by decide⟩
  · simp only [QuotaReq.fits, QuotaReq.cost, putCost]; omega
  · simp only [QuotaReq.cost, putCost]; omega

/-- Witness 4: `rm.fits` alone does not prevent signed 64-bit wraparound in `sz + int64(cost)`.
At `sz = 2^63 - 1` and `cost = 64` (LeaseGrant), `sz + 64` wraps negative and compares `< 1 MiB`. -/
theorem witness_signed_wraparound :
    QuotaReq.leaseGrant.fits ∧
    sint.Z (W64 (2 ^ 63 - 1)) + (QuotaReq.leaseGrant.cost : Int) ≥ sint.Z (W64 1048576) ∧
    decide (sint.Z (W64 (2 ^ 63 - 1) + W64 64) < sint.Z (W64 1048576)) = true := by
  refine ⟨by simp only [QuotaReq.fits, QuotaReq.cost]; omega, ?_, by decide⟩
  simp only [QuotaReq.cost]
  decide

/-- Witness 5: `costPut` charges `len(Value)` even when `IgnoreValue = true`, although `txn.putTxnOp`
erases `val` into `.putIgnVal`. -/
theorem witness_put_ignoreValue_charged (o : OpFull) (hign : o.ignoreValue = true)
    (hnil : o.ignoreLease = false) :
    txn.putTxnOp o = .putIgnVal o.key o.leaseID ∧
    putCost o = 256 + o.key.length + o.val.length := by
  refine ⟨?_, rfl⟩
  unfold txn.putTxnOp
  simp [hign, hnil]

/-- Witness 6: a `Txn` with empty `cmps` (always executing `thenOps`) is charged `elseOps` when
`elseOps` is larger than `thenOps`. -/
theorem witness_txn_unused_else_branch_charged (oSmall oBig : OpFull)
    (hle : putCost oSmall ≤ putCost oBig) :
    txnCost { cmps := [], thenOps := [.put oSmall], elseOps := [.put oBig] } = putCost oBig := by
  simp only [txnCost, opsCost, opCost, Nat.add_zero]
  omega

/-- Witness 7: stale-handle swap divergence (`mx = 65536`, `LeaseGrant` cost 64):
old backend at 65,536 bytes fails, new backend at 24,576 bytes passes. -/
theorem witness_stale_handle_swap_pure :
    decide (sint.Z (W64 65536 + W64 64) < sint.Z (W64 65536)) = false ∧
    decide (sint.Z (W64 24576 + W64 64) < sint.Z (W64 65536)) = true := by
  exact ⟨by decide, by decide⟩

end storage

/-! ## Concrete Iris WPs for `BackendQuota.Available` and `NewBackendQuota` -/

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [backend_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- Exact postcondition of `storage.BackendQuota.Available` at wire request model `rm`,
configured limit `mx`, captured concrete backend pointer `b`, and nonzero-branch `Size` contract
`(Psize, Qsize)`. -/
def storage.availPost (rm : storage.QuotaReq) (mx : w64) (b : Loc)
    (Psize : IProp GF) (Qsize : Loc → w64 → IProp GF) (ok : Bool) : IProp GF :=
  iprop(∃ c : w64, ⌜rm.fits → sint.Z c = rm.cost⌝ ∗
    ((⌜c = W64 0 ∧ ok = true⌝ ∗ Psize) ∨
     (⌜c ≠ W64 0⌝ ∗ ∃ sz : w64, Qsize b sz ∗
       ⌜ok = decide (sint.Z (sz + c) < sint.Z mx)⌝)))

/-- **Stronger concrete `storage.BackendQuota.Available` WP**:
keeps `Cost`'s exact wire-model postcondition, records zero-cost bypass without calling `Size`
(returning `Psize` untouched), and on the nonzero branch invokes the caller's parameterized `Size`
WP on the captured receiver `b` and returns the exact signed wrapping comparison
`decide (sint.Z (sz + c) < sint.Z mx)`. -/
theorem storage.BackendQuota.Available.wp_exact
    (hCost : storage.BackendQuota.Cost.spec (GF := GF) (hG := hG))
    (q b : Loc) (mx : w64) (t : go.GoType) (r : Loc) (rm : storage.QuotaReq)
    (Psize : IProp GF) (Qsize : Loc → w64 → IProp GF)
    (hSize :
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ Psize }}
        (App (Val (b @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty
          @!! go!"Size")) (Val #()))
      {{ (sz : w64), RET #sz; Qsize b sz }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
        structFieldRef go_etcd_io.etcd.server.v3.storage.BackendQuota go!"be" q ↦□
          interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b ∗
        structFieldRef go_etcd_io.etcd.server.v3.storage.BackendQuota go!"maxBackendBytes" q ↦□ mx ∗
        storage.quotaReqOkM t r rm ∗ Psize }}
      (App (Val (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendQuota.ty
        @!! go!"Available")) (Val #(interface.mkOk t #r)))
    {{ (ok : Bool), RET #ok; storage.availPost rm mx b Psize Qsize ok }} := by
  wp_start as ⟨#Hbe, #Hmx, #Hrm, HPs⟩
  try wp_auto
  wp_apply (hCost q t r rm) $$ [$Hrm] as %c %Hc
  try wp_auto
  wp_if_destruct
  · try wp_auto
    iapply HΦ
    iunfold storage.availPost
    iexists W64 0
    isplitr
    · ipureintro; exact Hc
    ileft
    iframe HPs
    ipureintro
    exact ⟨rfl, rfl⟩
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  try wp_auto
  wp_apply hSize $$ [$Hbpkg $HPs] as %sz HQs
  try wp_auto
  iapply HΦ
  iunfold storage.availPost
  iexists c
  isplitr
  · ipureintro; exact Hc
  iright
  isplitr
  · ipureintro; exact Hif
  iexists sz
  iframe HQs
  ipureintro
  rfl

/-- **Zero-cost bypass corollary**: when `rm.fits` and `rm.cost = 0` (e.g., a `Txn` with no puts in
either branch), `Available` returns `true` without requiring any `Size` specification or backend
invariant — `q.be.Size()` is never called. -/
theorem storage.BackendQuota.Available.wp_zero_cost
    (hCost : storage.BackendQuota.Cost.spec (GF := GF) (hG := hG))
    (q : Loc) (be : GoInterface) (mx : w64) (t : go.GoType) (r : Loc) (rm : storage.QuotaReq)
    (hfit : rm.fits) (hzero : rm.cost = 0) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
        structFieldRef go_etcd_io.etcd.server.v3.storage.BackendQuota go!"be" q ↦□ be ∗
        structFieldRef go_etcd_io.etcd.server.v3.storage.BackendQuota go!"maxBackendBytes" q ↦□ mx ∗
        storage.quotaReqOkM t r rm }}
      (App (Val (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendQuota.ty
        @!! go!"Available")) (Val #(interface.mkOk t #r)))
    {{ (ok : Bool), RET #ok; ⌜ok = true⌝ }} := by
  wp_start as ⟨#Hbe, #Hmx, #Hrm⟩
  try wp_auto
  wp_apply (hCost q t r rm) $$ [$Hrm] as %c %Hc
  have hc0 : c = W64 0 := by
    have hz : sint.Z c = 0 := by rw [Hc hfit, hzero]; rfl
    word
  try wp_auto
  wp_if_destruct
  · try wp_auto
    iapply HΦ
    ipureintro; rfl
  · exfalso; exact Hif hc0

/-- Zero-cost `Txn` specialization: any fitting `Txn` with `apply.txnHasPut tw.toModel = false`
bypasses `Size` and returns `true`. -/
theorem storage.BackendQuota.Available.wp_zero_cost_txn
    (hCost : storage.BackendQuota.Cost.spec (GF := GF) (hG := hG))
    (q : Loc) (be : GoInterface) (mx : w64) (r : Loc) (tw : txn.TxnModelW)
    (hfit : storage.txnCostFits tw) (hnoput : apply.txnHasPut tw.toModel = false) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
        structFieldRef go_etcd_io.etcd.server.v3.storage.BackendQuota go!"be" q ↦□ be ∗
        structFieldRef go_etcd_io.etcd.server.v3.storage.BackendQuota go!"maxBackendBytes" q ↦□ mx ∗
        txn.txnRequestIsW r tw }}
      (App (Val (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendQuota.ty
        @!! go!"Available"))
        (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty) #r)))
    {{ (ok : Bool), RET #ok; ⌜ok = true⌝ }} := by
  have hzero : (storage.QuotaReq.txn tw).cost = 0 := by
    have hiff := storage.txnCost_pos_iff tw
    simp only [storage.QuotaReq.cost]
    apply Classical.byContradiction
    intro hne
    have hpos : 0 < storage.txnCost tw := Nat.pos_of_ne_zero hne
    have ht := hiff.mp hpos
    rw [hnoput] at ht
    cases ht
  iintro %Φ ⟨#Hp, #Hbe, #Hmx, #Htw⟩ HΦ
  iapply (storage.BackendQuota.Available.wp_zero_cost hCost q be mx _ r (.txn tw) hfit hzero) $$
    [$Hp $Hbe $Hmx]
  · simp only [storage.quotaReqOkM]
    iframe #
  iexact HΦ

/-- **Erasure corollary**: `wp_exact` implies the existing `storage.BackendQuota.Available.spec`. -/
theorem storage.BackendQuota.Available.wp_erasure
    (hCost : storage.BackendQuota.Cost.spec (GF := GF) (hG := hG))
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG)) :
    storage.BackendQuota.Available.spec (GF := GF) (hG := hG) := by
  intro q be mx t r
  iintro %Φ ⟨#Hpkg, #Hbe, #Hmx, #Hqb, #Hr⟩ HΦ
  iunfold apply.quotaBackend at Hqb
  icases Hqb with ⟨%b, %Hb, #Hm⟩
  subst Hb
  ihave #⟨%rm, #Hrm⟩ := storage.quotaReqOk_M t r $$ Hr
  iapply (storage.BackendQuota.Available.wp_exact hCost q b mx t r rm
    (backend.metricsInv b) (fun _ _ => iprop(True)) (hSize b)) $$ [$Hpkg $Hbe $Hmx $Hrm $Hm]
  iintro !> %ok -
  iapply HΦ
  itrivial

/-- **Iris boundary corollary (`sz + cost = mx` → `ok = false`)**:
when `rm.fits`, `0 < rm.cost`, and `Qsize b sz` forces `0 ≤ sint.Z sz`, `sint.Z sz + rm.cost < 2^63`,
and `sint.Z sz + rm.cost = sint.Z mx`, then `availPost` forces `ok = false`. -/
theorem storage.availPost_boundary_eq_false
    (rm : storage.QuotaReq) (mx : w64) (b : Loc)
    (Psize : IProp GF) (Qsize : Loc → w64 → IProp GF) (ok : Bool)
    (hfit : rm.fits) (hpos : 0 < rm.cost)
    (hQ : ∀ sz : w64, Qsize b sz ⊢
      ⌜0 ≤ sint.Z sz ∧ sint.Z sz + (rm.cost : Int) < 2 ^ 63 ∧
       sint.Z sz + (rm.cost : Int) = sint.Z mx⌝) :
    storage.availPost (GF := GF) rm mx b Psize Qsize ok ⊢ ⌜ok = false⌝ := by
  iintro H
  iunfold storage.availPost at H
  icases H with ⟨%c, %Hc, (⟨⟨%Hc0, -⟩, -⟩ | ⟨-, %sz, HQs, %Hok⟩)⟩
  · exfalso
    have hz : sint.Z c = (rm.cost : Int) := Hc hfit
    rw [Hc0] at hz
    have : sint.Z (W64 0) = 0 := rfl
    omega
  · ihave %Hq := hQ sz $$ HQs
    obtain ⟨h0, hnw, heq⟩ := Hq
    ipureintro
    rw [Hok]
    exact storage.avail_cmp_boundary_eq_false sz c mx rm.cost (Hc hfit) h0 hnw heq

/-- **Iris strictly-below corollary (`sz + cost < mx` → `ok = true`)**:
when `rm.fits`, `0 < rm.cost`, and `Qsize b sz` forces `0 ≤ sint.Z sz`, `sint.Z sz + rm.cost < 2^63`,
and `sint.Z sz + rm.cost < sint.Z mx`, then `availPost` forces `ok = true`. -/
theorem storage.availPost_below_true
    (rm : storage.QuotaReq) (mx : w64) (b : Loc)
    (Psize : IProp GF) (Qsize : Loc → w64 → IProp GF) (ok : Bool)
    (hfit : rm.fits)
    (hQ : ∀ sz : w64, Qsize b sz ⊢
      ⌜0 ≤ sint.Z sz ∧ sint.Z sz + (rm.cost : Int) < 2 ^ 63 ∧
       sint.Z sz + (rm.cost : Int) < sint.Z mx⌝) :
    storage.availPost (GF := GF) rm mx b Psize Qsize ok ⊢ ⌜ok = true⌝ := by
  iintro H
  iunfold storage.availPost at H
  icases H with ⟨%c, %Hc, (⟨⟨-, %Hok⟩, -⟩ | ⟨-, %sz, HQs, %Hok⟩)⟩
  · ipureintro; exact Hok
  · ihave %Hq := hQ sz $$ HQs
    obtain ⟨h0, hnw, hlt⟩ := Hq
    ipureintro
    rw [Hok]
    exact storage.avail_cmp_below_true sz c mx rm.cost (Hc hfit) h0 hnw hlt

/-- **Iris at-or-above corollary (`mx ≤ sz + cost` → `ok = false`)**. -/
theorem storage.availPost_ge_false
    (rm : storage.QuotaReq) (mx : w64) (b : Loc)
    (Psize : IProp GF) (Qsize : Loc → w64 → IProp GF) (ok : Bool)
    (hfit : rm.fits) (hpos : 0 < rm.cost)
    (hQ : ∀ sz : w64, Qsize b sz ⊢
      ⌜0 ≤ sint.Z sz ∧ sint.Z sz + (rm.cost : Int) < 2 ^ 63 ∧
       sint.Z mx ≤ sint.Z sz + (rm.cost : Int)⌝) :
    storage.availPost (GF := GF) rm mx b Psize Qsize ok ⊢ ⌜ok = false⌝ := by
  iintro H
  iunfold storage.availPost at H
  icases H with ⟨%c, %Hc, (⟨⟨%Hc0, -⟩, -⟩ | ⟨-, %sz, HQs, %Hok⟩)⟩
  · exfalso
    have hz : sint.Z c = (rm.cost : Int) := Hc hfit
    rw [Hc0] at hz
    have : sint.Z (W64 0) = 0 := rfl
    omega
  · ihave %Hq := hQ sz $$ HQs
    obtain ⟨h0, hnw, hge⟩ := Hq
    ipureintro
    rw [Hok]
    exact storage.avail_cmp_ge_false sz c mx rm.cost (Hc hfit) h0 hnw hge

/-- **Stale-handle swap divergence corollary**:
the same quota limit `mx = 65536` and `LeaseGrant` request (`cost = 64`) yields `false` when
`Available` samples a stale/closed receiver `b_old` reporting `65536`, and `true` when it samples
the post-snapshot receiver `b_new` reporting `24576`. -/
theorem storage.availPost_stale_handle_divergence
    (b_old b_new : Loc) (Pold Pnew : IProp GF) (ok_old ok_new : Bool) :
    storage.availPost (GF := GF) .leaseGrant (W64 65536) b_old Pold
      (fun b sz => iprop(⌜b = b_old ∧ sz = W64 65536⌝)) ok_old ∗
    storage.availPost (GF := GF) .leaseGrant (W64 65536) b_new Pnew
      (fun b sz => iprop(⌜b = b_new ∧ sz = W64 24576⌝)) ok_new ⊢
    ⌜ok_old = false ∧ ok_new = true⌝ := by
  iintro ⟨Hold, Hnew⟩
  ihave %hf := storage.availPost_ge_false .leaseGrant (W64 65536) b_old Pold
    (fun b sz => iprop(⌜b = b_old ∧ sz = W64 65536⌝)) ok_old
    (by simp only [storage.QuotaReq.fits, storage.QuotaReq.cost]; omega)
    (by simp only [storage.QuotaReq.cost]; omega)
    (fun sz => by
      iintro ⟨-, %hsz⟩; subst hsz; ipureintro
      simp only [storage.QuotaReq.cost]
      refine ⟨by decide, by decide, by decide⟩) $$ Hold
  ihave %ht := storage.availPost_below_true .leaseGrant (W64 65536) b_new Pnew
    (fun b sz => iprop(⌜b = b_new ∧ sz = W64 24576⌝)) ok_new
    (by simp only [storage.QuotaReq.fits, storage.QuotaReq.cost]; omega)
    (fun sz => by
      iintro ⟨-, %hsz⟩; subst hsz; ipureintro
      simp only [storage.QuotaReq.cost]
      refine ⟨by decide, by decide, by decide⟩) $$ Hnew
  ipureintro
  exact ⟨hf, ht⟩

/-! ## Concrete WP for `storage.NewBackendQuota` (all three config branches) -/

/-- Exact concrete representation returned by `storage.NewBackendQuota(lg, cfg, be, name)`:
- `cfg < 0`: `*passthroughQuota` (disabled quota; `Available` always returns `true`).
- `cfg = 0`: `*BackendQuota` with `be` and `maxBackendBytes = DefaultQuotaBytes` (`2 GiB`).
- `cfg > 0`: `*BackendQuota` with `be` and `maxBackendBytes = cfg`. -/
def storage.quotaBuilt (cfg : w64) (be : GoInterface) (q : GoInterface) : IProp GF :=
  if sint.Z cfg < 0 then
    iprop(∃ pq : Loc,
      ⌜q = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.passthroughQuota.ty) #pq⌝)
  else
    iprop(∃ bq : Loc,
      ⌜q = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendQuota.ty) #bq⌝ ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.BackendQuota go!"be" bq ↦□ be ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.BackendQuota go!"maxBackendBytes" bq ↦□
        (if cfg = W64 0 then W64 2147483648 else cfg))

instance storage.quotaBuilt_persistent (cfg : w64) (be q : GoInterface) :
    Persistent (storage.quotaBuilt (GF := GF) cfg be q) := by
  unfold storage.quotaBuilt
  split <;> infer_instance

/-- **Concrete WP for the real translated `storage.NewBackendQuota`** (untrusted; does not touch the
trusted axiom `storage.NewBackendQuota.wp_proof`). Proves all three branches (`cfg < 0` passthrough,
`cfg = 0` 2 GiB default, `cfg > 0` configured limit). -/
theorem storage.NewBackendQuota.wp_concrete
    [sync.Assumptions]
    [github_com.dustin.go_humanize.Assumptions]
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hInt64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (lg0 : Loc) (cfg0 : w64) (be0 : GoInterface) (name0 : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗ zapLoggerOk lg0 }}
      (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.NewBackendQuota)) (Val #lg0))
        (Val #cfg0)) (Val #be0)) (Val #name0))
    {{ (q : GoInterface), RET #q; storage.quotaBuilt cfg0 be0 q }} := by
  wp_start as #Hlg
  ihave #Hqi : (go_etcd_io.etcd.server.v3.storage.quotaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hqi with ⟨⟨%g, #Hg, #HgSet⟩, ⟨%ds, #Hds⟩, ⟨%ms, #Hms⟩, #Honce⟩
  iunfold prometheus.metric.gaugeSetSpec at HgSet
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hhum : isPkgInit (PROP := IProp GF) pkg_id.github_com.dustin.go_humanize $$ []
  · iPkgInit
  try wp_auto
  -- Gauge.Set(float64(cfg0))
  wp_apply HgSet $$ []
  try wp_auto
  -- Branch 1: cfg0 < 0 → passthroughQuota
  wp_if_destruct
  · have hlt0 : sint.Z cfg0 < 0 := by simpa using Hif
    try wp_auto
    wp_apply (wp_Once_Do_lend _ iprop(True) iprop(True)
      iprop(lg_ptr ↦ lg0 ∗ name_ptr ↦ name0 ∗ quotaBackendBytesCfg_ptr ↦ cfg0)) $$
      [$Hsync $Honce lg name quotaBackendBytesCfg] as ⟨-, Hlg_p, Hname_p, Hcfg_p⟩
    · isplitl [lg name quotaBackendBytesCfg]
      · iframe
      · imodintro
        iintro %Φ' ⟨-, Hlg_p, Hname_p, Hcfg_p⟩ HΦ'
        try wp_auto
        repeat (any_goals (first
          | (wp_apply (hStr _ _) $$ [$Hzap] as %_ -)
          | (wp_apply (hInt64 _ _) $$ [$Hzap] as %_ -)
          | (wp_apply wp_slice_literal; isplitr; · ipureintro; rfl
             iintro %_ -)
          | (wp_apply (hInfo lg0 _ _) $$ [$Hzap $Hlg])); all_goals (try wp_auto))
        iapply HΦ'
        iframe
    try wp_auto
    wp_alloc pq as Hpq
    try wp_auto
    iapply HΦ
    iunfold storage.quotaBuilt
    simp only [hlt0, ↓reduceIte]
    iexists pq
    ipureintro
    rfl
  have hge0 : ¬ sint.Z cfg0 < 0 := by simpa using Hif
  -- Branch 2: cfg0 == 0 → BackendQuota with DefaultQuotaBytes (2 GiB)
  try wp_auto
  wp_if_destruct
  · try wp_auto
    wp_apply (wp_Once_Do_lend _ iprop(True) iprop(True)
      iprop(lg_ptr ↦ lg0 ∗ name_ptr ↦ name0)) $$
      [$Hsync $Honce lg name] as ⟨-, Hlg_p, Hname_p⟩
    · isplitl [lg name]
      · iframe
      · imodintro
        iintro %Φ' ⟨-, Hlg_p, Hname_p⟩ HΦ'
        try wp_auto
        wp_if_destruct
        · try wp_auto
          iapply HΦ'
          iframe
        · try wp_auto
          repeat (any_goals (first
            | (wp_apply (hStr _ _) $$ [$Hzap] as %_ -)
            | (wp_apply (hInt64 _ _) $$ [$Hzap] as %_ -)
            | (wp_apply wp_slice_literal; isplitr; · ipureintro; rfl
               iintro %_ -)
            | (wp_apply (hInfo lg0 _ _) $$ [$Hzap $Hlg])); all_goals (try wp_auto))
          iapply HΦ'
          iframe
    try wp_auto
    wp_apply HgSet $$ []
    iapply wp_fupd
    try wp_auto
    wp_alloc bq as Hq
    iStructNamed Hq
    ipersist be
    ipersist maxBackendBytes
    try wp_auto
    imodintro
    iapply HΦ
    iunfold storage.quotaBuilt
    simp only [hge0, ↓reduceIte]
    iexists bq
    isplitr
    · ipureintro; rfl
    iframe #
  have hne0 : cfg0 ≠ W64 0 := Hif
  -- Branch 3: cfg0 > 0 → BackendQuota with maxBackendBytes = cfg0
  try wp_auto
  wp_apply (wp_Once_Do_lend _ iprop(True) iprop(True)
    iprop(lg_ptr ↦ lg0 ∗ name_ptr ↦ name0 ∗ quotaBackendBytesCfg_ptr ↦ cfg0)) $$
    [$Hsync $Honce lg name quotaBackendBytesCfg] as ⟨-, Hlg_p, Hname_p, Hcfg_p⟩
  · isplitl [lg name quotaBackendBytesCfg]
    · iframe
    · imodintro
      iintro %Φ' ⟨-, Hlg_p, Hname_p, Hcfg_p⟩ HΦ'
      try wp_auto
      wp_if_destruct
      · try wp_auto
        repeat (any_goals (first
          | (wp_apply (hStr _ _) $$ [$Hzap] as %_ -)
          | (wp_apply (hInt64 _ _) $$ [$Hzap] as %_ -)
          | (wp_apply (hBytes _) $$ [$Hhum] as %_ -)
          | (wp_apply wp_slice_literal; isplitr; · ipureintro; rfl
             iintro %_ -)
          | (wp_apply (hWarn lg0 _ _) $$ [$Hzap $Hlg])
          | (wp_apply (hInfo lg0 _ _) $$ [$Hzap $Hlg])); all_goals (try wp_auto))
        iapply HΦ'
        iframe
      · try wp_auto
        repeat (any_goals (first
          | (wp_apply (hStr _ _) $$ [$Hzap] as %_ -)
          | (wp_apply (hInt64 _ _) $$ [$Hzap] as %_ -)
          | (wp_apply (hBytes _) $$ [$Hhum] as %_ -)
          | (wp_apply wp_slice_literal; isplitr; · ipureintro; rfl
             iintro %_ -)
          | (wp_apply (hInfo lg0 _ _) $$ [$Hzap $Hlg])); all_goals (try wp_auto))
        iapply HΦ'
        iframe
  iapply wp_fupd
  try wp_auto
  wp_alloc bq as Hq
  iStructNamed Hq
  ipersist be
  ipersist maxBackendBytes
  try wp_auto
  imodintro
  iapply HΦ
  iunfold storage.quotaBuilt
  simp only [hge0, hne0, ↓reduceIte]
  iexists bq
  isplitr
  · ipureintro; rfl
  iframe #

end proof

end EtcdGrove
end Perennial
