/-
**The rest resource's alarm bucket and the alarm store's tie** (#89 step 3 P2, a8, 2026-12-10): the server's
rest resource `srvRestOwn` lends the alarm bucket's part (`srvRestOwn_alarmLens`), given back at the bucket of
any set (`apply.restAlarmSet`); and two sets with the same bucket (`alarmBk`) have the same members, so the same
`Get` emptiness and the same bucket after a raise or a clear (what `alarmApplyOk_of` needs to answer of the
caller's set from the store's, `srvAlarmTie`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestAlarm
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section pure
variable [GooseExts]

/-- Sets with the same bucket answer `Get` emptily together. -/
theorem alarmGetOf_nil_congr {S S' : AlarmSet} (h : alarmBk S = alarmBk S') (at' : w32) :
    alarmGetOf S at' = [] ↔ alarmGetOf S' at' = [] := by
  unfold alarmGetOf
  split
  · constructor
    · intro h0; rw [List.eq_nil_iff_forall_not_mem] at h0 ⊢
      intro p hp; exact h0 p ((alarmBk_mem_iff h p).2 hp)
    · intro h0; rw [List.eq_nil_iff_forall_not_mem] at h0 ⊢
      intro p hp; exact h0 p ((alarmBk_mem_iff h p).1 hp)
  · rw [List.filter_eq_nil_iff, List.filter_eq_nil_iff]
    constructor
    · intro h0 p hp; exact h0 p ((alarmBk_mem_iff h p).2 hp)
    · intro h0 p hp; exact h0 p ((alarmBk_mem_iff h p).1 hp)

/-- Sets with the same bucket have the same bucket after a raise. -/
theorem alarmBk_raise_congr {S S' : AlarmSet} (h : alarmBk S = alarmBk S') (p : w64 × w32) :
    alarmBk (alarmRaise S p) = alarmBk (alarmRaise S' p) := by
  rw [alarmBk_raise, alarmBk_raise, h]

/-- Sets with the same bucket have the same bucket after a clear. -/
theorem alarmBk_clear_congr {S S' : AlarmSet} (h : alarmBk S = alarmBk S') (p : w64 × w32) :
    alarmBk (alarmClear S p) = alarmBk (alarmClear S' p) := by
  rw [alarmBk_clear, alarmBk_clear, h]

/-- The alarm bucket is in the rest part's buckets, in every auth mode. -/
theorem restSet_alarm (M : auth.AuthMode) : restSet M go!"alarm" :=
  restSet_of M _ (by unfold membership.clusterBkts membership.memberBkts; decide)
    (by unfold auth.authBkts; decide)

end pure

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- The rest part (the lease bucket's client the ordinary or the crash writer's) lends the alarm bucket's. -/
theorem srvRestPart_alarmLens (secured : Bool) (M : auth.AuthMode) (γB : backend.BNames) (r : apply.RestM) :
    srvRestPart (GF := GF) secured M γB r.bk ⊢
      backend.rbPart γB (· = go!"alarm") r.bk ∗
      (∀ (bk' : GMap GoString backend.BktData) (S : AlarmSet),
        ⌜bk'.lookup go!"alarm" = some (alarmBk S)⌝ -∗
        backend.rbPart γB (· = go!"alarm") bk' -∗ srvRestPart secured M γB (apply.restAlarmSet r S).bk) := by
  have key : ∀ P : GoString → Prop, P go!"alarm" →
      (backend.rbPart (GF := GF) γB P r.bk ⊢ backend.rbPart γB (· = go!"alarm") r.bk ∗
        (∀ (bk' : GMap GoString backend.BktData) (S : AlarmSet),
          ⌜bk'.lookup go!"alarm" = some (alarmBk S)⌝ -∗
          backend.rbPart γB (· = go!"alarm") bk' -∗ backend.rbPart γB P (apply.restAlarmSet r S).bk)) := by
    intro P hP
    have hset : ∀ n, P n ↔ (n = go!"alarm" ∨ (P n ∧ n ≠ go!"alarm")) := by
      intro n
      by_cases hn : n = go!"alarm"
      · subst hn; exact ⟨fun _ => Or.inl rfl, fun _ => hP⟩
      · exact ⟨fun h => Or.inr ⟨h, hn⟩, fun h => h.elim (fun h' => absurd h' hn) And.left⟩
    have hd : ∀ n, n = go!"alarm" → (P n ∧ n ≠ go!"alarm") → False := fun _ h1 h2 => h2.2 h1
    iintro Hp
    ihave Hp := (backend.rbPart_set (GF := GF) γB P
      (fun n => n = go!"alarm" ∨ (P n ∧ n ≠ go!"alarm")) r.bk hset).1 $$ Hp
    icases (backend.rbPart_split (GF := GF) γB (· = go!"alarm")
      (fun n => P n ∧ n ≠ go!"alarm") r.bk hd).1 $$ Hp with ⟨HA, Ho⟩
    iframe HA
    iintro %bk' %S %hbk' HA'
    iapply (backend.rbPart_set (GF := GF) γB P (fun n => n = go!"alarm" ∨ (P n ∧ n ≠ go!"alarm")) _ hset).2
    iapply (backend.rbPart_split (GF := GF) γB (· = go!"alarm") (fun n => P n ∧ n ≠ go!"alarm") _ hd).2
    isplitl [HA']
    · iapply (backend.rbPart_congr (GF := GF) γB (· = go!"alarm") bk' (apply.restAlarmSet r S).bk
        (fun n hn => by subst hn; rw [hbk', apply.restAlarmSet_lookup])).1 $$ HA'
    · iapply (backend.rbPart_congr (GF := GF) γB (fun n => P n ∧ n ≠ go!"alarm") r.bk
        (apply.restAlarmSet r S).bk (fun n hn => (apply.restAlarmSet_lookup_ne r S n hn.2).symm)).1 $$ Ho
  cases secured
  · simp only [srvRestPart, Bool.false_eq_true, ↓reduceIte]
    exact key _ (restSet_alarm M)
  · simp only [srvRestPart, ↓reduceIte]
    iintro ⟨Hc, Hp⟩
    icases key _ ⟨restSet_alarm M, by unfold mvcc.leaseName; decide⟩ $$ Hp with ⟨HA, Ho⟩
    iframe HA
    iintro %bk' %S %hbk' HA'
    isplitl [Hc]
    · iapply (backend.rbCell_congr true γB mvcc.leaseName r.bk (apply.restAlarmSet r S).bk
        (apply.restAlarmSet_lookup_ne r S mvcc.leaseName (by unfold mvcc.leaseName; decide)).symm).1 $$ Hc
    · iapply Ho $$ %bk' %S %hbk' HA'

/-- **The rest resource lends the alarm bucket's part** (present: `restPresent`), given back at a bucket
holding the image of any set `S`, the rest state then `apply.restAlarmSet r S` (the cluster's buckets, the other
parts and the members as they were). The analogue for `srvRestOwn` of the write right's
`srvRestRW_lend`. -/
theorem srvRestOwnAt_alarmLens (secured : Bool) (M : auth.AuthMode) (γB : backend.BNames) (c : Loc) (r : apply.RestM) :
    srvRestOwnAt (GF := GF) secured M γB c r ⊢
      backend.rbPart γB (· = go!"alarm") r.bk ∗ ⌜(r.bk.lookup go!"alarm").isSome⌝ ∗
      (∀ (bk' : GMap GoString backend.BktData) (S : AlarmSet),
        ⌜bk'.lookup go!"alarm" = some (alarmBk S)⌝ -∗
        backend.rbPart γB (· = go!"alarm") bk' -∗ srvRestOwnAt secured M γB c (apply.restAlarmSet r S)) := by
  iintro Hown
  iunfold srvRestOwnAt at Hown
  icases Hown with ⟨HC, Hp, Hmem, %Hok⟩
  icases srvRestPart_alarmLens secured M γB r $$ Hp with ⟨HA, Ho⟩
  iframe HA
  isplitr
  · ipureintro; exact Hok.2 go!"alarm" (by simp [restBootBk])
  iintro %bk' %S %hbk' HA'
  iunfold srvRestOwnAt
  isplitl [HC]
  · iapply (backend.rbOwnIn_congr (GF := GF) γB membership.clusterBkts r.bk (apply.restAlarmSet r S).bk
      (fun n hn => (apply.restAlarmSet_lookup_ne r S n (by
        rintro rfl; revert hn; unfold membership.clusterBkts membership.memberBkts; decide)).symm)).1 $$ HC
  isplitl [HA' Ho]
  · iapply Ho $$ %bk' %S %hbk' HA'
  rw [show (apply.restAlarmSet r S).mem = r.mem from rfl]
  icases Hmem with ⟨Hmem, Hvt⟩
  iunfold membership.clusterVerTie at Hvt
  icases Hvt with ⟨%vp, Hv, %hvp⟩
  iframe Hmem
  isplitl [Hv]
  · iunfold membership.clusterVerTie
    iexists vp
    iframe Hv
    ipureintro
    exact fun h => apply.clusterVerIn_congr (apply.restAlarmSet_lookup_ne r S go!"cluster" (by decide)) (hvp h)
  ipureintro
  refine ⟨Hok.1, fun n hn => ?_⟩
  by_cases e : n = go!"alarm"
  · subst e; rw [apply.restAlarmSet_lookup]; rfl
  · rw [apply.restAlarmSet_lookup_ne r S n e]; exact Hok.2 n hn

/-- The set of a store's user's half has no duplicates. -/
theorem alarmSt_nodup (al be : Loc) (S : AlarmSet) : alarmSt (GF := GF) al be S ⊢ ⌜S.Nodup⌝ := by
  iintro H
  iunfold alarmSt at H
  icases H with ⟨%abl, %lg, %tm, -, -, -, -, -, Hm⟩
  iunfold alarmMapAt at Hm
  icases Hm with ⟨%gm, -, -, %h⟩
  ipureintro; exact h.1

/-- **The tie at a rest state whose bucket is the image of `S`**: the store's set has the same bucket, no
duplicates, and `NOSPACE` alarms only. -/
theorem srvAlarmTie_at (al be : Loc) (r : apply.RestM) (S : AlarmSet)
    (h : r.bk.lookup go!"alarm" = some (alarmBk S)) :
    srvAlarmTie (GF := GF) al be r ⊢ ∃ S0 : AlarmSet, alarmSt al be S0 ∗
      ⌜alarmBk S0 = alarmBk S ∧ S0.Nodup ∧ CorruptionCheck.noSpaceOnly S0⌝ := by
  iintro Ht
  iunfold srvAlarmTie at Ht
  icases Ht with ⟨%S0, HS, %h0⟩
  ihave %hN := alarmSt_nodup _ _ _ $$ HS
  iexists S0
  iframe HS
  ipureintro
  have h1 := h0.2
  rw [h] at h1
  exact ⟨(Option.some.inj h1).symm, hN, h0.1⟩

/-- **The tie at the bucket of a set `S'`**, from the store's set `S0` with the same bucket. -/
theorem srvAlarmTie_restAlarmSet (al be : Loc) (r : apply.RestM) (S0 S' : AlarmSet)
    (h : alarmBk S0 = alarmBk S') (hns : CorruptionCheck.noSpaceOnly S0) :
    alarmSt (GF := GF) al be S0 ⊢ srvAlarmTie al be (apply.restAlarmSet r S') := by
  iintro HS
  iunfold srvAlarmTie
  iexists S0
  iframe HS
  ipureintro
  exact ⟨hns, by rw [apply.restAlarmSet_lookup, h]⟩

end lemmas

end EtcdGrove
end Perennial
