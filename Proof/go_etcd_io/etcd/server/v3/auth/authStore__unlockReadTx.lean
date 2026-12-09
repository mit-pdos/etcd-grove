/-
Proof of `Spec/go_etcd_io/etcd/server/v3/auth/authStore__unlockReadTx.lean`. Lean-first (no Rocq
counterpart; readclose, 2026-12-09).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__unlockReadTx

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

theorem auth.authStore.unlockReadTx.wp_proof :
    auth.authStore.unlockReadTx.spec (GF := GF) (hG := hG) := by
  intro st R M tx
  wp_start as ⟨#Hinv, Hh, Htx⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold beHeld at Hh
  icases Hh with ⟨Hlk, HP, Htk⟩
  iunfold authReadTxLocked at Htx
  icases Htx with ⟨%ti, %Hti, %v, %Hs, Htok, -, #Hreads⟩
  subst Hti
  iunfold authTxReadsV at Hreads
  icases Hreads with ⟨-, #HRU⟩
  (try wp_auto)
  wp_apply HRU $$ Htok as HR
  (try wp_auto)
  wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk HP] as Hrd
  · inext; iexact HP
  (try wp_auto)
  iapply HΦ
  iframe HR
  iunfold beRd
  iframe Hrd Htk

end proof

end EtcdGrove
end Perennial
