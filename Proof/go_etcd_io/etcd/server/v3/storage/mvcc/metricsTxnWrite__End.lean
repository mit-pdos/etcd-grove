/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.EndDue

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.metricsTxnWrite__End
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.storeTxnRead__End
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.storeTxnWrite__End

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

theorem mvcc.metricsTxnWrite.End.wp_proofDue (D : Option (IProp GF))
    (hEnd : mvcc.storeTxnRead.End.spec (GF := GF) (hG := hG))
    (hEndW : mvcc.storeTxnWrite.End.specDue (GF := GF) (hG := hG) D) :
    mvcc.metricsTxnWrite.End.specDue (GF := GF) (hG := hG) D := by
  intro trace mw s γ kind crev Z Y G R Tr Zu
  wp_start as ⟨Htx, Hpre, Hx⟩
  ihave Hmi : (mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hmi with ⟨-, -, -, -, ⟨%ct, #Hct, #HctS⟩, ⟨%cr, #Hcr, #HcrS⟩, ⟨%cp, #Hcp, #HcpS⟩,
    ⟨%cdl, #Hcd, #HcdS⟩, ⟨%g, #Hg, #HgS⟩, -⟩
  iunfold counterSpec at HctS HcrS HcpS HcdS
  iunfold gaugeSpec at HgS
  icases HctS with ⟨#HctI, -⟩
  icases HcrS with ⟨-, #HcrA, -⟩
  icases HcpS with ⟨-, #HcpA, -⟩
  icases HcdS with ⟨-, #HcdA, -⟩
  icases HgS with ⟨-, -, #HgA⟩
  cases kind with
  | read log rev =>
    simp only [mvcc.isTxnEndYDue, mvcc.txnEndPostH, mvcc.txnEndXPost]
    iunfold mvcc.isTxnReadT at Htx
    iNamed Htx
    wp_apply wp_with_defer as %defer defer
    (try wp_auto)
    -- `if sum > 1 { txnCounter.Inc() }`
    wp_if_destruct
    all_goals
      (try wp_apply HctI)
      (try wp_auto)
      -- the counters and the gauge
      wp_apply HcrA
      (try wp_auto)
      wp_apply HcpA
      (try wp_auto)
      wp_apply HgA
      (try wp_auto)
      wp_apply HcdA
      (try wp_auto)
      -- the deferred `tw.TxnWrite.End()`: `txnReadWrite`'s promoted `End`, `storeTxnRead.End`
      rw [method_unfold (t := go.GoType.PointerType txnReadWrite.ty) (m := go!"End")]; wp_call
      (try wp_auto)
      ihave #Hs' : mvcc.isStore s (γ.withPhys p) $$ []
      · rw [mvcc.isStore_withPhys]; iexact Hs
      ihave HrevMu : sync.ownRWMutex (mvcc.revMuAddr s) (mvcc.revMuInv s (γ.withPhys p)) $$ [HrevMu]
      · rw [mvcc.revMuInv_withPhys]; iexact HrevMu
      wp_apply (hEnd tr s trace ti rt (γ.withPhys p) log rev crev Z) $$ [$Hs' $Htr $Hrd $Hmu $HrevMu $Hti] as ⟨Hrd, #HZ⟩
      (try wp_auto)
      rw [mvcc.storeReaderC_withPhys]
      iapply HΦ
      iframe Hrd HZ Htrc
      (try itrivial)
  | write ilog pend puts deletes putSize =>
    simp only [mvcc.isTxnEndYDue, mvcc.txnEndPostH, mvcc.txnEndPreHDue, mvcc.txnEndX, mvcc.txnEndXPost]
    icases Hpre with ⟨%P, #Hhook, HP, #Hok, Hq⟩
    icases Hx with ⟨HG, #HFG, Hcb⟩
    icases Htx with ⟨%chs, %ps, %sealed, %ld, Htx⟩
    iunfold mvcc.isTxnWriteCoreYDue at Htx
    iNamed Htx
    wp_apply wp_with_defer as %defer defer
    (try wp_auto)
    wp_if_destruct
    all_goals
      (try wp_apply HctI)
      (try wp_auto)
      wp_apply HcrA
      (try wp_auto)
      wp_apply HcpA
      (try wp_auto)
      wp_apply HgA
      (try wp_auto)
      wp_apply HcdA
      (try wp_auto)
      -- the deferred `tw.TxnWrite.End()`: `storeTxnWrite.End`
      wp_apply (hEndW trace tw s γ ilog pend chs ps sealed P crev Z ld Y G R Zu)
        $$ [$Htw $Hhook $HP $Hok $Hq $HG $HFG $Hcb]
        as ⟨Hrd, #HZ, #Hcert, HqP, HG, HZu⟩
      (try wp_auto)
      iapply HΦ
      iframe Hrd HZ Hcert Htrc HqP HG HZu

theorem mvcc.metricsTxnWrite.End.wp_proof
    (hEnd : mvcc.storeTxnRead.End.spec (GF := GF) (hG := hG))
    (hEndW : mvcc.storeTxnWrite.End.spec (GF := GF) (hG := hG)) :
    mvcc.metricsTxnWrite.End.spec (GF := GF) (hG := hG) :=
  mvcc.metricsTxnWrite.End.wp_proofDue none hEnd hEndW

theorem mvcc.metricsTxnWrite.End.wp_proofBare
    (hEnd : mvcc.storeTxnRead.End.specBare (GF := GF) (hG := hG)) :
    mvcc.metricsTxnWrite.End.specBare (GF := GF) (hG := hG) := by
  intro trace mw s γ log rev crev
  wp_start as Htx
  ihave Hmi : (mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hmi with ⟨-, -, -, -, ⟨%ct, #Hct, #HctS⟩, ⟨%cr, #Hcr, #HcrS⟩, ⟨%cp, #Hcp, #HcpS⟩,
    ⟨%cdl, #Hcd, #HcdS⟩, ⟨%g, #Hg, #HgS⟩, -⟩
  iunfold counterSpec at HctS HcrS HcpS HcdS
  iunfold gaugeSpec at HgS
  icases HctS with ⟨#HctI, -⟩
  icases HcrS with ⟨-, #HcrA, -⟩
  icases HcpS with ⟨-, #HcpA, -⟩
  icases HcdS with ⟨-, #HcdA, -⟩
  icases HgS with ⟨-, -, #HgA⟩
  iunfold mvcc.isTxnBare at Htx
  iNamed Htx
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  -- `if sum > 1 { txnCounter.Inc() }`
  wp_if_destruct
  all_goals
    (try wp_apply HctI)
    (try wp_auto)
    -- the counters and the gauge
    wp_apply HcrA
    (try wp_auto)
    wp_apply HcpA
    (try wp_auto)
    wp_apply HgA
    (try wp_auto)
    wp_apply HcdA
    (try wp_auto)
    -- the deferred `tw.TxnWrite.End()`: `txnReadWrite`'s promoted `End`, `storeTxnRead.End`
    rw [method_unfold (t := go.GoType.PointerType txnReadWrite.ty) (m := go!"End")]; wp_call
    (try wp_auto)
    wp_apply (hEnd tr s trace ti rt (γ.withPhys p) log rev crev H) $$ [$Htr $HH $HRU $Hmu $Hwr]
      as ⟨Hmu, Hl0⟩
    (try wp_auto)
    iapply HΦ
    iframe Hl0
    ihave Hmu : sync.ownRWMutex (mvcc.muAddr s) (mvcc.muInv s γ) $$ [Hmu]
    · rw [← mvcc.muInv_withPhys s γ p]; iexact Hmu
    iunfold mvcc.revSlot
    iframe Hmu HrevMu

end proof

end EtcdGrove
end Perennial
