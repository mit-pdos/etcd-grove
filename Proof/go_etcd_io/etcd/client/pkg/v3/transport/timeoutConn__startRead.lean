/-
The proof of `(*timeoutConn).startRead`: under the lock.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn__startRead
public import Spec.time.NowLoc
public import Perennial.Proof.time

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

/-- The reader's state after an error that is not `io.EOF`, `m` calls made. -/
theorem transport.tcRel_err {st : RdSt} (k m : Nat) (hk : k ≤ m) :
    (st = .ended → (if st = .ended then RdSt.ended else .failed m) = .ended) ∧
      (st ≠ .ended → ∃ j, k ≤ j ∧ (if st = .ended then RdSt.ended else .failed m) = .failed j) :=
  ⟨fun h => ite_eq_left h, fun h => ⟨m, hk, ite_eq_right h⟩⟩

theorem transport.timeoutConn.startRead.wp_proof
    (hNow : time.Now.specLoc (GF := GF) (hG := hG)) :
    transport.timeoutConn.startRead.spec (GF := GF) (hG := hG) := by
  intro γ c ii wt rt cn P Q D S Rd k st R hpos
  have hnp : ¬ sint.Z rt ≤ 0 := by omega
  simp only [transport.tcS, transport.tcRd, hnp, ↓reduceIte]
  wp_start as ⟨#Hc, #Hk, ⟨%g', %sti, Hg', HRd, %hrel⟩⟩
  iunfold transport.isTimeoutConn at Hc
  icases Hc with ⟨#HConn, -, #Hrt, #Hm, #Hfin, -, %γm, #Hmu⟩
  iunfold connDeadlineFinal at Hfin
  icases Hfin with ⟨-, #HM⟩
  iunfold rdlFinalOk at HM
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  iunfold transport.tcLock at Hinv
  icases Hinv with ⟨%e0, HreadErr, Hinv⟩
  icases Hinv with (%h' | ⟨%m, %n, %g, HDi, Hm, Hg, #Hok⟩)
  · exact absurd h' hnp
  icases ghostVar_agree γ.last _ _ _ _ $$ Hg Hg' with %hgg
  subst hgg
  icases monoNatLbOwn_valid _ _ _ _ $$ Hm Hk with %hkm
  ihave #Hlb := monoNatLbOwn_get _ _ _ $$ Hm
  have hkm := hkm.2
  ihave #Hok' := Hok
  iunfold transport.readErrOk at Hok'
  icases Hok' with (%hn | ⟨%hg, #He⟩ | ⟨%hg, #He⟩)
  · obtain ⟨rfl, hlt⟩ := hn
    wp_auto
    wp_apply hNow as %tm -
    wp_apply _root_.Perennial.time.Time.wp_Add as %tm' -
    wp_bind (App (Val #(methods ii.ty go!"SetReadDeadline" ii.v)) (Val #tm'))
    iapply HM $$ %n %tm' HDi
    iintro !> %err ⟨HDi, #He, #Hd⟩
    wp_auto
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked HreadErr HDi Hm Hg]
    · unfold transport.tcLock
      iexists interface.nil
      iframe HreadErr
      iright
      iexists m, n + 1, g
      iframe HDi Hm Hg Hok
    iapply HΦ
    icases Hd with (%h | #Hd)
    · ileft
      isplitr
      · ipureintro; exact h
      unfold transport.tcReady
      iexists g, sti
      iframe Hg' HRd
      isplitr
      · ipureintro; exact hrel
      iintro %j %hj
      iapply monoNatLbOwn_le (j + 1) ?_ $$ Hlb
      rcases hrel.2.2 j hj.1 with h1 | h1
      · exact hlt j h1
      · exact absurd h1 hj.2
    · iunfold connErrOrNil at He
      icases He with (%h | #He)
      · ileft
        isplitr
        · ipureintro; exact h
        unfold transport.tcReady
        iexists g, sti
        iframe Hg' HRd
        isplitr
        · ipureintro; exact hrel
        iintro %j %hj
        iapply monoNatLbOwn_le (j + 1) ?_ $$ Hlb
        rcases hrel.2.2 j hj.1 with h1 | h1
        · exact hlt j h1
        · exact absurd h1 hj.2
      iright
      ihave HRd := Hd $$ HRd
      iexists (if st = .ended then .ended else .failed m)
      isplitl
      · iexists g, .ended
        iframe Hg' HRd
        ipureintro
        exact ⟨fun h => ite_eq_left (hrel.1 h), fun _ => rfl, fun _ _ => .inr rfl⟩
      ileft
      iframe He
      ipureintro; exact transport.tcRel_err k m hkm
  · ihave #He' := connErrOk_netErrOk _ $$ He
    ihave %hne := netErrOk_ne_nil _ $$ He'
    obtain ⟨ei, rfl⟩ : ∃ ei, e0 = GoInterface.ok ei := by
      cases e0 with
      | nil => exact absurd rfl hne
      | ok ei => exact ⟨ei, rfl⟩
    wp_auto
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked HreadErr HDi Hm Hg]
    · unfold transport.tcLock
      iexists _
      iframe HreadErr
      iright
      iexists m, n, g
      iframe HDi Hm Hg Hok
    iapply HΦ
    iright
    iexists (if st = .ended then .ended else .failed m)
    isplitl
    · iexists g, sti
      iframe Hg' HRd
      ipureintro
      refine ⟨fun h => ite_eq_left (hrel.1 h), fun h => hrel.2.1 ?_, fun j h => ?_⟩
      · by_cases hs : st = .ended
        · exact hs
        · rw [ite_eq_right hs] at h; cases h
      · by_cases hs : st = .ended
        · rw [ite_eq_left hs] at h; cases h
        · rw [ite_eq_right hs] at h
          rcases hg with hg | hg
          · left; rw [hg, h]
          · exact absurd (hrel.1 hg) hs
    ileft
    iframe He
    ipureintro; exact transport.tcRel_err k m hkm
  · ihave #He' := connEOF_netErrOk _ $$ He
    ihave %hne := netErrOk_ne_nil _ $$ He'
    obtain ⟨ei, rfl⟩ : ∃ ei, e0 = GoInterface.ok ei := by
      cases e0 with
      | nil => exact absurd rfl hne
      | ok ei => exact ⟨ei, rfl⟩
    wp_auto
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked HreadErr HDi Hm Hg]
    · unfold transport.tcLock
      iexists _
      iframe HreadErr
      iright
      iexists m, n, g
      iframe HDi Hm Hg Hok
    iapply HΦ
    iright
    iexists .ended
    isplitl
    · iexists g, sti
      iframe Hg' HRd
      ipureintro
      exact ⟨fun _ => rfl, fun _ => hrel.2.1 (hrel.1 hg), fun _ h => by cases h⟩
    iright
    iframe He
    ipureintro; rfl

end proof

end EtcdGrove
end Perennial
