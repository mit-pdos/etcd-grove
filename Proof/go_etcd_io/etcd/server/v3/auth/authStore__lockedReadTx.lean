/-
Proof of `Spec/go_etcd_io/etcd/server/v3/auth/authStore__lockedReadTx.lean`. Lean-first (no Rocq
counterpart; D22k (A)).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__lockedReadTx

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

theorem auth.authStore.lockedReadTx.wp_proof :
    auth.authStore.lockedReadTx.spec (GF := GF) (hG := hG) := by
  intro st R M
  wp_start as ⟨#Hinv, Hrd, HR, #Hev⟩
  ihave %HMon := enabledVerdict_true_isOn M $$ Hev
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold authInv at Hinv
  icases Hinv with ⟨%Hst, -, -, -, -, -, -⟩
  iunfold beRd at Hrd
  icases Hrd with ⟨Hrd, Htk⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.RWMutex.wp_RLock $$ [$Hrd] as ⟨Hlk, HP⟩
  iunfold beP at HP
  icases HP with ⟨%be, %c, Hbe, Hcl, HP⟩
  ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave ⟨%eS, #HeS⟩ := errStopped_get $$ Herrs
  wp_auto
  rcases c with _ | _
  rotate_left
  · -- closed: no transaction
    simp only [↓reduceIte]
    icases HP with ⟨#Hsh, #Hsci⟩
    (try wp_auto)
    wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hbe Hcl] as Hrd
    · inext; iunfold beP; iexists be, true; simp only [↓reduceIte]; iframe Hbe Hcl Hsh Hsci
    (try wp_auto)
    iapply HΦ
    iunfold beRd
    iframe Hrd Htk
    iright
    iframe HR
    isplitr
    · ipureintro; rfl
    iunfold authStopped
    iframe Hsh Hev Hsci
    iexists eS; iframe HeS; ipureintro; rfl
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases HP with ⟨%γc, #Hbeok, Hcu⟩
  ihave #Hbeok' := beOkM_ok _ _ _ _ HMon $$ Hbeok
  iunfold authBackendOk at Hbeok'
  icases Hbeok' with ⟨%bi, %Hbi, #HRT⟩
  subst Hbi
  wp_auto
  wp_apply HRT as %tx Htx
  ihave Htx := authReadTxOk_rd _ R M γc $$ Htx
  icases Htx with ⟨%ti, %Hti, %Hs, #HRL, -, #Hreads⟩
  subst Hti
  wp_auto
  wp_bind (App (Val #(methods ti.ty go!"RLock" ti.v)) (Val #()))
  -- (R-D2, 2026-11-04) the currency, lent through the store's invariant with the reader's ticket
  imod (beCurM_lend M γc) $$ Hcu Htk Hev with ⟨%q, Hc, Hback⟩
  iapply HRL $$ %q [HR Hc]
  · iframe HR Hc
  inext
  iintro ⟨%sta, Htok, #Hsnap, Hc⟩
  imod Hback $$ Hc with ⟨Hcu, Htk⟩
  (try wp_auto)
  wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hbe Hcl Hcu] as Hrd
  · inext; iunfold beP; iexists _, false; simp only [Bool.false_eq_true, ↓reduceIte]
    iframe Hbe Hcl; iexists γc; iframe Hbeok Hcu
  iapply HΦ
  iunfold beRd
  iframe Hrd Htk
  ileft
  isplitr
  · ipureintro; rfl
  iunfold authReadTxLocked
  iexists ti
  isplitr
  · ipureintro; rfl
  iexists sta, Hs
  iframe Htok
  iframe #

end proof

end EtcdGrove
end Perennial
