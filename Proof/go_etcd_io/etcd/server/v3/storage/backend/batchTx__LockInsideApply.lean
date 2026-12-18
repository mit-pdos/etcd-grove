/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/batchTx__LockInsideApply.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__LockInsideApply
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__lock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.ValidateCalledInsideApply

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

theorem backend.batchTx.LockInsideApply.wp_proof
    (hlock : backend.batchTx.lock.spec (GF := GF) (hG := hG))
    (hValidate : backend.ValidateCalledInsideApply.spec (GF := GF) (hG := hG)) :
    backend.batchTx.LockInsideApply.spec (GF := GF) (hG := hG) := by
  intro γ P W Pk Pr b t qo dq f Pre Q
  wp_start as ⟨#Hb, #Ht, Ho, Hpl, Hpre, Hf⟩
  -- (sweep repairs 1, B4) `ETCD_VERIFY` off, the backend's (what the lock check takes)
  ihave #Hvoff := isBackend_etcdVerifyOff γ P W Pk b Pr $$ Hb
  unfold bOpen
  icases Ho with ⟨Ho, Hcls⟩
  icases isBackend_bt γ P W Pk b t Pr $$ [Hb Ht] with
    ⟨%db, %lg, %h, %Pkh, %Sv, %HkC, #Hbe, #Hlg, #Hlgn, #Hlim, #Hh, #Hhs, #-, #Hm, #Hdb, %HP⟩
  · iframe #
  wp_auto
  wp_apply (hlock γ P W Pk Pr b t qo.half) $$ [$Ho] as ⟨%st, Hl, %Hfo, ⟨HWv, HPk, HPr⟩, Ho⟩
  · iframe #
  unfold batchLocked batchLockedAt batchPhys
  icases Hl with ⟨%t', %db', #Ht', Hown, ⟨%hk, Htxf, Hpend, Hdel, HW, Hhkf, Hhk, Hdb', Hwtx, #Htxdb, Hmu⟩, Hg, %Hwf⟩
  icombine Ht Ht' gives %Heq
  subst Heq
  unfold plHookAt
  icombine Hpl Hhk gives % ⟨_, Hhkeq⟩
  subst Hhkeq
  wp_auto
  icases Hf with (⟨%Hfn, Hw⟩ | ⟨%Hfn, #Hwp⟩)
  · subst Hfn
    wp_auto
    ihave HQ := Hw $$ [HPk Hpre]
    · iframe
    iapply HΦ
    iexists st
    isplitl [Hown Htxf Hpend Hdel HW Hhkf Hhk Hdb' Hwtx Hmu Hg]
    · iexists t, db'
      iframe Ht' Hown Hg
      isplitl [Htxf Hpend Hdel HW Hhkf Hhk Hdb' Hwtx Hmu]
      · iexists _
        iframe
        iframe #
      · ipureintro
        exact Hwf
    iframe
    ipureintro
    exact Hfo.1
  · rw [decide_eq_false Hfn]
    wp_auto
    wp_apply hValidate $$ []
    · iframe #
    wp_bind (App (Val #f) (Val #()))
    -- (D67 step 3b) the hook lent the batch lock's view of the shared read transaction (`rtHeldBL`; #92
    -- landing 1: at its names whatever they are, the batch lock's half of `γ.inm` kept, which pins them back)
    icases Hmu with ⟨Hmu, Hbdb, HrB⟩
    icases rtBL_lend γ P b st.nm (st.C, st.R) $$ HrB with ⟨%rtx, HrB, Hinm⟩
    iapply Hwp $$ %rtx %(st.C, st.R) [HPk Hpre HrB]
    · iframe
    inext
    iintro ⟨HQ, HrB⟩
    ihave HrB := rtBL_unlend γ P b rtx st.nm (st.C, st.R) $$ [$HrB $Hinm]
    wp_auto
    iapply HΦ
    iexists st
    isplitl [Hown Htxf Hpend Hdel HW Hhkf Hhk Hdb' Hwtx Hmu Hbdb HrB Hg]
    · iexists t, db'
      iframe Ht' Hown Hg
      isplitl [Htxf Hpend Hdel HW Hhkf Hhk Hdb' Hwtx Hmu Hbdb HrB]
      · iexists _
        iframe
        iframe #
        try iexact HrB
      · ipureintro
        exact Hwf
    iframe
    ipureintro
    exact Hfo.1

end proof

end EtcdGrove
end Perennial
