/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/batchTxBuffered__commit.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__commit
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__unsafeCommit
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__Lock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__Unlock
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.GuardedSpecs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [go_etcd_io.bbolt.Assumptions] [go_uber_org.zap.Assumptions] [_root_.Perennial.time.Assumptions]

theorem backend.batchTxBuffered.commit.wp_proofG
    (hLock : backend.readTx.Lock.spec (GF := GF) (hG := hG))
    (hUC : backend.batchTxBuffered.unsafeCommit.specG (GF := GF) (hG := hG))
    (hUnlock : backend.readTx.Unlock.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.commit.specG (GF := GF) (hG := hG) := by
  intro G γ P W Pk Pkh Sv Pr Hk b t rt st win stop m u X Y L' c Sc Rr E nc Qw hE hm
  wp_start as ⟨#HbS, #Ht, #Hrt, Hl, HG, HWR, HPr, %Hc, Hpre, %Hdlw, %Hhw0, Hpay, HX, #Hrq, %Hsc, HRr, #Hacc, #Hlb, HWc⟩
  ihave #Hb := isBackendSG_isBackendG G γ P W Pk Pkh Sv b Pr $$ HbS
  icases isBackendG_bt G γ P W Pk b t Pr $$ [Hb Ht] with
    ⟨%db0, %lg, %h, %Pkh0, %Sv0, %HkC0, #Hbe, #-⟩
  · iframe #
  icases isBackendG_b G γ P W Pk b Pr $$ Hb with
    ⟨%t', %rt', %db1, %lg', #-, #Hrt', #-, #-, #-, #-, #-, #Hrg, #-⟩
  icombine Hrt Hrt' gives %Heq
  subst Heq
  wp_auto
  wp_apply (hLock γ P rt) $$ [$Hrg] as ⟨Hwl, Hrr⟩
  wp_apply (hUC G γ P W Pk Pkh Sv Pr Hk b t rt st win stop m u X Y L' c Sc Rr E nc Qw hE (fun h hm' => absurd (hm h) hm'))
      $$ [$Hl $HG $HWR $HPr $Hrr $Hpre $Hpay $HX $HRr $Hlb $HWc]
    as ⟨HY, HRr, Hrr, HWR, HPr, Hpo, Hpost, Hcnt⟩
  · iframe HbS Hrq
    iframe #
    ipureintro
    exact ⟨Hc, Hdlw, Hhw0, Hsc⟩
  -- (#92 landing 2a) not a keep-open stop: `readTx.mu`'s resource back
  cases stop
  all_goals (try obtain rfl := hm rfl)
  all_goals simp only [Bool.false_eq_true, ↓reduceIte, reduceIte, if_pos (rfl : (0 : Nat) = 0)]
  all_goals
    wp_apply (hUnlock γ P rt) $$ [$Hwl $Hrr]
    iapply HΦ
    iframe

theorem backend.batchTxBuffered.commit.wp_proof
    (hLock : backend.readTx.Lock.spec (GF := GF) (hG := hG))
    (hUC : backend.batchTxBuffered.unsafeCommit.spec (GF := GF) (hG := hG))
    (hUnlock : backend.readTx.Unlock.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.commit.spec (GF := GF) (hG := hG) := by
  intro γ P W Pk Pkh Sv Pr Hk b t rt st win stop m u X Y L' c Sc Rr E nc Qw hE hm
  wp_start as ⟨#HbS, #Ht, #Hrt, Hl, HWR, HPr, %Hc, Hpre, %Hdlw, %Hhw0, Hpay, HX, #Hrq, %Hsc, HRr, #Hacc, #Hlb, HWc⟩
  ihave #Hb := isBackendS_isBackend γ P W Pk Pkh Sv b Pr $$ HbS
  icases isBackend_bt γ P W Pk b t Pr $$ [Hb Ht] with
    ⟨%db0, %lg, %h, %Pkh0, %Sv0, %HkC0, #Hbe, #-⟩
  · iframe #
  icases isBackend_b γ P W Pk b Pr $$ Hb with
    ⟨%t', %rt', %db1, %lg', #-, #Hrt', #-, #-, #-, #-, #-, #Hrg, #-⟩
  icombine Hrt Hrt' gives %Heq
  subst Heq
  wp_auto
  wp_apply (hLock γ P rt) $$ [$Hrg] as ⟨Hwl, Hrr⟩
  wp_apply (hUC γ P W Pk Pkh Sv Pr Hk b t rt st win stop m u X Y L' c Sc Rr E nc Qw hE (fun h hm' => absurd (hm h) hm'))
      $$ [$Hl $HWR $HPr $Hrr $Hpre $Hpay $HX $HRr $Hlb $HWc]
    as ⟨HY, HRr, Hrr, HWR, HPr, Hpo, Hpost, Hcnt⟩
  · iframe HbS Hrq
    iframe #
    ipureintro
    exact ⟨Hc, Hdlw, Hhw0, Hsc⟩
  -- (#92 landing 2a) not a keep-open stop: `readTx.mu`'s resource back
  cases stop
  all_goals (try obtain rfl := hm rfl)
  all_goals simp only [Bool.false_eq_true, ↓reduceIte, reduceIte, if_pos (rfl : (0 : Nat) = 0)]
  all_goals
    wp_apply (hUnlock γ P rt) $$ [$Hwl $Hrr]
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial
