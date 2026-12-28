/-
The proof of `(*timeoutConn).Read`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn__Read
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn__startRead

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

theorem transport.timeoutConn.Read.wp_proof
    (hStart : transport.timeoutConn.startRead.spec (GF := GF) (hG := hG)) :
    transport.timeoutConn.Read.spec (GF := GF) (hG := hG) := by
  intro γ c ii wt rt cn P Q D S Rd k st R p xs
  wp_start as ⟨#Hc, %hpos, Hk, HRd, Hp⟩
  ihave #Hc0 := Hc
  iunfold transport.isTimeoutConn at Hc
  icases Hc with ⟨#HConn, -, #Hrt, #Hm, #Hfin, -, %γm, #Hmu⟩
  iunfold connMethodsOk at Hm
  icases Hm with ⟨#Hlaws, #HR, -⟩
  iunfold connReadOk at HR
  wp_auto
  by_cases h : sint.Z rt ≤ 0
  · have e1 : transport.tcRd γ rt Rd = Rd := by funext st R; simp [transport.tcRd, h]
    have e2 : transport.tcS γ rt S = S := by funext k; simp [transport.tcS, h]
    rw [e1, e2]
    wp_if_destruct
    · wp_bind (App (Val #(methods ii.ty go!"Read" ii.v)) (Val #p))
      iapply HR $$ %k %st %R %p %xs [Hk HRd Hp]
      · iframe Hk HRd Hp
        ipureintro; exact hpos
      iintro !> %n %err H
      wp_auto
      iapply HΦ $$ H
    · word
  ihave #Hk : monoNatLbOwn γ.cnt k $$ [Hk]
  · simp only [transport.tcS, h, ↓reduceIte]
    iexact Hk
  wp_if_destruct
  · exact absurd (by word) h
  wp_apply hStart γ c ii wt rt cn P Q D S Rd k st R (by omega) $$ [HRd] as %e H
  · iframe Hc0 HRd
    simp only [transport.tcS, h, ↓reduceIte]
    iexact Hk
  simp only [transport.tcS, transport.tcRd, h, ↓reduceIte]
  icases H with (⟨%he, H⟩ | ⟨%st1, HRd, H⟩)
  rotate_left
  · ihave #He' : netErrOk e $$ [H]
    · icases H with (⟨-, #He⟩ | ⟨-, #He⟩)
      · iapply connErrOk_netErrOk $$ He
      · iapply connEOF_netErrOk $$ He
    ihave %hne := netErrOk_ne_nil _ $$ He'
    obtain ⟨ei, rfl⟩ : ∃ ei, e = GoInterface.ok ei := by
      cases e with
      | nil => exact absurd rfl hne
      | ok ei => exact ⟨ei, rfl⟩
    wp_auto
    iapply HΦ
    unfold connReadPost
    simp only [transport.tcRd, transport.tcS, h, ↓reduceIte]
    iexists [], st1
    simp only [List.append_nil, List.nil_append, List.length_nil, List.drop_zero]
    iframe Hp HRd
    isplitr
    · ipureintro; exact ⟨rfl, Nat.zero_le _⟩
    iright
    icases H with (⟨%hs, #He⟩ | ⟨%hs, #He⟩)
    · ileft
      iframe He
      ipureintro; exact ⟨trivial, hs⟩
    · iright
      iframe He
      ipureintro; exact ⟨trivial, hs⟩
  subst he
  wp_auto
  iunfold transport.tcReady at H
  icases H with ⟨%g, %sti, Hg, HRd, %hrel, #Hset⟩
  iunfold rdlLaws at Hlaws
  icases Hlaws with ⟨-, -, -, #HS0⟩
  wp_bind (App (Val #(methods ii.ty go!"Read" ii.v)) (Val #p))
  iapply HR $$ %0 %sti %R %p %xs [HRd Hp]
  · iframe HS0 HRd Hp
    ipureintro; exact hpos
  iintro !> %n %err H
  iunfold connReadPost at H
  icases H with ⟨%ys, %st1, %hn, Hp, HRd, H⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  icases H with (⟨%hc, -⟩ | ⟨%hc, #He⟩ | ⟨%hc, #He⟩)
  · obtain ⟨rfl, hys, hsti, rfl⟩ := hc
    wp_auto
    iapply HΦ
    have hst : st ≠ .ended := fun h => hsti (hrel.2.1 h)
    unfold connReadPost
    simp only [transport.tcRd, transport.tcS, h, ↓reduceIte]
    iexists ys, .live
    iframe Hp
    isplitr
    · ipureintro; exact hn
    isplitl
    · iexists g, .live
      iframe Hg HRd
      ipureintro
      exact ⟨fun h => absurd (hrel.1 h) hst, fun h => by (cases h), fun _ h => by cases h⟩
    ileft
    isplitr
    · ipureintro; exact ⟨trivial, hys, hst, rfl⟩
    iintro %j %hj
    iapply Hset
    ipureintro; exact ⟨hj, hsti⟩
  · obtain ⟨rfl, hc⟩ := hc
    have hn := hn.1
    simp only [List.append_nil, List.nil_append, List.length_nil, List.drop_zero]
    ihave #He' := connErrOk_netErrOk _ $$ He
    ihave %hne := netErrOk_ne_nil _ $$ He'
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl hne
      | ok ei => exact ⟨ei, rfl⟩
    wp_auto
    wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
    iunfold transport.tcLock at Hinv
    icases Hinv with ⟨%e0, HreadErr, Hinv⟩
    icases Hinv with (%h' | ⟨%m, %n0, %g', HDi, Hm, Hg', -⟩)
    · exact absurd h' h
    icases monoNatLbOwn_valid _ _ _ _ $$ Hm Hk with %hkm
    have hkm := hkm.2
    wp_auto
    iapply fupd_wp
    imod ghostVar_update_halves (GF := GF) (if st = .ended then RdSt.ended else .failed m) γ.last _ _ $$ Hg Hg' with ⟨Hg, Hg'⟩
    imodintro
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked HreadErr HDi Hm Hg']
    · unfold transport.tcLock
      iexists _
      iframe HreadErr
      iright
      iexists m, n0, _
      iframe HDi Hm Hg'
      unfold transport.readErrOk
      iright
      ileft
      iframe He
      ipureintro
      by_cases hs : st = .ended
      · exact .inr (ite_eq_left hs)
      · exact .inl (ite_eq_right hs)
    iapply HΦ
    unfold connReadPost
    simp only [transport.tcRd, transport.tcS, h, ↓reduceIte]
    iexists [], (if st = .ended then RdSt.ended else .failed m)
    simp only [List.append_nil, List.nil_append, List.length_nil, List.drop_zero]
    iframe Hp
    isplitr
    · ipureintro; exact ⟨hn, Nat.zero_le _⟩
    isplitl
    · iexists _, st1
      iframe Hg HRd
      ipureintro
      by_cases hs : st = .ended
      · simp only [hs, ↓reduceIte]
        exact ⟨fun h => h, fun _ => hc.1 (hrel.2.1 hs), fun _ h => by cases h⟩
      · rw [ite_eq_right hs]
        exact ⟨fun h => h, fun h => absurd h (by simp), fun _ h => .inl h⟩
    iright
    ileft
    iframe He
    ipureintro
    exact ⟨trivial, fun h => ite_eq_left h, fun h => ⟨m, hkm, ite_eq_right h⟩⟩
  · obtain ⟨rfl, hc⟩ := hc
    have hn := hn.1
    simp only [List.append_nil, List.nil_append, List.length_nil, List.drop_zero]
    ihave #He' := connEOF_netErrOk _ $$ He
    ihave %hne := netErrOk_ne_nil _ $$ He'
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl hne
      | ok ei => exact ⟨ei, rfl⟩
    wp_auto
    wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
    iunfold transport.tcLock at Hinv
    icases Hinv with ⟨%e0, HreadErr, Hinv⟩
    icases Hinv with (%h' | ⟨%m, %n0, %g', HDi, Hm, Hg', -⟩)
    · exact absurd h' h
    icases monoNatLbOwn_valid _ _ _ _ $$ Hm Hk with %hkm
    have hkm := hkm.2
    wp_auto
    iapply fupd_wp
    imod ghostVar_update_halves (GF := GF) .ended γ.last _ _ $$ Hg Hg' with ⟨Hg, Hg'⟩
    imodintro
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked HreadErr HDi Hm Hg']
    · unfold transport.tcLock
      iexists _
      iframe HreadErr
      iright
      iexists m, n0, _
      iframe HDi Hm Hg'
      unfold transport.readErrOk
      iright
      iright
      iframe He
      ipureintro; rfl
    iapply HΦ
    unfold connReadPost
    simp only [transport.tcRd, transport.tcS, h, ↓reduceIte]
    iexists [], .ended
    simp only [List.append_nil, List.nil_append, List.length_nil, List.drop_zero]
    iframe Hp
    isplitr
    · ipureintro; exact ⟨hn, Nat.zero_le _⟩
    isplitl
    · iexists _, st1
      iframe Hg HRd
      ipureintro
      exact ⟨fun h => h, fun _ => hc, fun _ h => by cases h⟩
    iright
    iright
    iframe He
    ipureintro; exact ⟨trivial, trivial⟩

end proof

end EtcdGrove
end Perennial
