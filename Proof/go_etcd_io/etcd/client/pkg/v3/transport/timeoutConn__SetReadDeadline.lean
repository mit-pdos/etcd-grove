/-
The proof of `(*timeoutConn).SetReadDeadline`: under the lock.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn__SetReadDeadline

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.client.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]
variable [π : NetProtoGS]

theorem transport.timeoutConn.SetReadDeadline.wp_proof :
    transport.timeoutConn.SetReadDeadline.spec (GF := GF) (hG := hG) := by
  intro γ c ii wt rt cn P Q D S Rd k tm
  wp_start as ⟨#Hc, HD⟩
  iunfold transport.isTimeoutConn at Hc
  icases Hc with ⟨#HConn, -, -, #Hm, -, -, %γm, #Hmu⟩
  iunfold connMethodsOk at Hm
  icases Hm with ⟨-, -, -, -, -, -, #HM, -⟩
  iunfold rdlMethodOk at HM
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  iunfold transport.tcLock at Hinv
  icases Hinv with ⟨%e0, HreadErr, Hinv⟩
  wp_auto
  by_cases h : sint.Z rt ≤ 0
  · simp only [transport.tcD, h, ↓reduceIte]
    wp_bind (App (Val #(methods ii.ty go!"SetReadDeadline" ii.v)) (Val #tm))
    iapply HM $$ %k %tm HD
    iintro !> %err ⟨HD, #He⟩
    wp_auto
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked HreadErr]
    · unfold transport.tcLock
      iexists interface.nil
      iframe HreadErr
      ileft; ipureintro; exact h
    iapply HΦ
    iframe HD He
  · simp only [transport.tcD, h, ↓reduceIte]
    icases Hinv with (%h' | ⟨%m, %n, %g, HDi, Hm, Hg, #Hok⟩)
    · exact h'.elim
    wp_bind (App (Val #(methods ii.ty go!"SetReadDeadline" ii.v)) (Val #tm))
    iapply HM $$ %n %tm HDi
    iintro !> %err ⟨HDi, #He⟩
    iapply fupd_wp
    imod transport.tc_set γ m k (n + 1) g e0 D $$ [$HD $HDi $Hm $Hg $Hok] with ⟨HD, Hinv⟩
    imodintro
    wp_auto
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked HreadErr Hinv]
    · unfold transport.tcLock
      iexists interface.nil
      iframe HreadErr
      iright; iexact Hinv
    iapply HΦ
    iframe HD He

end proof

end EtcdGrove
end Perennial
