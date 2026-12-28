/-
**The server's alarm store at the applied log, and `applyEntryNormal`'s test of it** (#89 piece E, 2026-12-24). The rest
resource ties the server's alarm store to its alarm bucket (`srvAlarmTie`), which is the image of the applied log's
alarms (`restModelAt_alarm`), so the store's `Get(NOSPACE)` answers for the log (`wp_alarmGet_log`). A write the capped
applier refused fails with `ErrNoSpace` only while the log has a `NOSPACE` alarm, so
`applyEntryNormal`'s test (`server.go:2048`: `!errors.Is(ar.Err, ErrNoSpace) || len(s.alarmStore.Get(NOSPACE)) > 0`)
holds and the waiter is triggered (`wp_noSpace_cond`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AlarmGet
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AppliedOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestAlarm
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestLeased
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.UberLemmas
public import Spec.errors.Is
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AlarmTieLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The rest resource's alarm store, lent**: the store the server's field holds, at the set whose image the rest
state's alarm bucket is. -/
theorem srvLeaseSite_alarm (s : Loc) (E : apply.AEnv GF) (al : Loc) :
    srvLeaseSite s E ∗ srvAlarmStoreAddr s ↦□ al ⊢ ∃ be : Loc, □ ∀ rs : apply.RestM, E.RO rs -∗
      ∃ S : AlarmSet, alarmSt al be S ∗ ⌜rs.bk.lookup go!"alarm" = some (alarmBk S)⌝ ∗ (alarmSt al be S -∗ E.RO rs) := by
  iintro ⟨#Hs, #Hal⟩
  iunfold srvLeaseSite at Hs
  icases Hs with ⟨%d, %al', %ast, %lp, %cl, %u, %h, #Hal', -⟩
  icombine Hal Hal' gives %he
  subst he
  obtain ⟨-, -, secured, hro, -⟩ := h
  iexists d.be
  iintro !> %rs H
  rw [hro]
  iunfold srvRestOwnAtH at H
  icases H with ⟨Hr, Ho⟩
  iunfold srvObjsOn at Ho
  icases Ho with ⟨Ht, Ho⟩
  iunfold srvAlarmTie at Ht
  icases Ht with ⟨%S, HS, %hS⟩
  iexists S
  iframe HS
  isplitr
  · ipureintro; exact hS.2
  iintro HS
  iunfold srvRestOwnAtH
  iframe Hr
  iunfold srvObjsOn
  iframe Ho
  iunfold srvAlarmTie
  iexists S; iframe HS; ipureintro; exact hS

/-- Sets with the same bucket have the same types raised. -/
theorem alarmHas_congr {S S' : AlarmSet} (h : alarmBk S = alarmBk S') (at' : w32) : alarmHas S at' = alarmHas S' at' := by
  have key : ∀ {A B : AlarmSet}, alarmBk A = alarmBk B → alarmHas A at' = true → alarmHas B at' = true := by
    intro A B hAB hA
    unfold alarmHas at hA ⊢
    rw [List.any_eq_true] at hA ⊢
    obtain ⟨p, hp, he⟩ := hA
    exact ⟨p, (alarmBk_mem_iff hAB p).1 hp, he⟩
  cases h1 : alarmHas S at' <;> cases h2 : alarmHas S' at' <;> try rfl
  · rw [key h.symm h2] at h1; cases h1
  · rw [key h h1] at h2; cases h2

/-- **`s.alarmStore.Get(at)` at the applied log `B`**: some slice. -/
theorem wp_alarmGet_log (hAG : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG)) (s al : Loc) (E : apply.AEnv GF)
    (γr : ReadNames) (k0 : Nat) (B : List EntryModel) (PA : AlarmSet → Prop) (at' : w32) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm ∗ isAlarmStore al PA ∗
        srvLeaseSite s E ∗ srvAlarmStoreAddr s ↦□ al ∗ srvRestM E γr k0 B }}
      (App (Val (al @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore.ty @!! go!"Get"))
        (Val #at'))
    {{ (sl : GoSlice), RET #sl; srvRestM E γr k0 B }} := by
  iintro %Φ ⟨#Hpkg, #Hst, #Hsite, #Hal, HRS⟩ HΦ
  ihave ⟨%be, #Hl⟩ := srvLeaseSite_alarm s E al $$ [$Hsite $Hal]
  iunfold srvRestM at HRS
  icases HRS with ⟨HRS, Hc, Ht⟩
  ihave ⟨HRS, HEv⟩ := (srvRestMB_eq_at E γr B).1 $$ HRS
  ihave ⟨%f, %Hf, HRO, H2, H3, H4⟩ := (srvRestAt_open E _ _).1 $$ HRS
  icases Hl $$ %_ HRO with ⟨%S, HS, -, Hback⟩
  ihave #HG := alarmGetIs_st hAG al be S PA $$ [$Hpkg $Hst]
  iunfold apply.alarmGetIs at HG
  iapply HG $$ %at' HS
  inext
  iintro %sl ⟨HS, -⟩
  iapply HΦ
  ihave HRO := Hback $$ HS
  iunfold srvRestM
  iframe Hc Ht
  iapply (srvRestMB_eq_at E γr B).2
  iframe HEv
  iapply (srvRestAt_open E _ _).2
  iexists f
  iframe HRO H2 H3 H4
  ipureintro; exact Hf

/-- `errors.Is(err, ErrNoSpace)` of an error the apply thread answers: some boolean. -/
theorem wp_Is_noSpace (hIs : errors.Is.spec (GF := GF) (hG := hG)) (err : GoInterface)
    (eN : GoInterfaceOk) (hpt : _root_.Perennial.errors.IsPointerError eN) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.errors ∗ applyErrIs err }}
      (App (App (Val (@! _root_.Perennial.errors.Is)) (Val #err)) (Val #(GoInterface.ok eN)))
    {{ (b : Bool), RET #b; True }} := by
  iintro %Φ ⟨#Hp, #HeI⟩ HΦ
  ihave #HT := applyErrIs_tree err $$ HeI
  ihave ⟨%S, %M, #Htree, %HS⟩ := HT $$ %(GoInterface.ok eN)
  iapply hIs S M err (GoInterface.ok eN) (fun tii h => by cases h; exact hpt)
    (HS.2 (fun tii h => by cases h; exact hpt)) $$ []
  · iframe Hp Htree; ipureintro; exact HS.1
  inext
  iintro %b -
  iapply HΦ
  itrivial

/-- **`applyEntryNormal`'s test for triggering the waiter at once** (`server.go:2048`), after `Apply` left the error `err`
and the rest resource at the applied log `B`: some boolean (#89 piece F, 2026-12-24; until then `true`). It is `false` when
the quota applier refused (or applied and still answered `ErrNoSpace`, `apply/quota.go`) and no `NOSPACE` alarm is raised
yet: then the caller raises it, before the waiter is told. Nothing in the proof depends on which. -/
theorem wp_noSpace_cond (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hAG : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG)) (s s_ptr al : Loc) (E : apply.AEnv GF)
    (γr : ReadNames) (k0 : Nat) (B : List EntryModel) (PA : AlarmSet → Prop) (err : GoInterface)
    (eN : GoInterfaceOk) (hpt : _root_.Perennial.errors.IsPointerError eN) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.errors ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm ∗ applyErrIs err ∗
        globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace ↦□ GoInterface.ok eN ∗
        isAlarmStore al PA ∗ srvLeaseSite s E ∗ srvAlarmStoreAddr s ↦□ al ∗ s_ptr ↦ s ∗ srvRestM E γr k0 B }}
      (If (App (Val (GoInstruction (GoUnOp GoNot go.bool)))
          (App (App (Val (@! _root_.Perennial.errors.Is)) (Val #err)) (Val #(GoInterface.ok eN)))) (Val #true)
        (App (Val (GoInstruction (GoOp GoGt go.int))) (Pair (Let "$a0" (Let "$a0" (Val #(W32 1))
          (App (App (Val (GoInstruction (MethodResolve (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore.ty) go!"Get"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore.ty)))) (App (Val (GoInstruction (StructFieldRef EtcdServer.ty go!"alarmStore"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType EtcdServer.ty)))) (Val #s_ptr))))) (Var "$a0")))
          (App (App (Val (GoInstruction (FuncResolve go.len [(go.GoType.SliceType (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmMember.ty))]))) (Val #())) (Var "$a0"))) (Val #(W64 0)))))
    {{ (b : Bool), RET #b; s_ptr ↦ s ∗ srvRestM E γr k0 B }} := by
  iintro %Φ ⟨#Herr, #Halm, #HeI, #HN, #Hst, #Hsite, #Hal, s, HRS⟩ HΦ
  wp_apply wp_Is_noSpace hIs err eN hpt $$ [] as %b -
  · iframe HeI
  cases b
  · wp_auto
    iapply HΦ
    iframe s HRS
  · wp_auto
    wp_apply wp_alarmGet_log hAG s al E γr k0 B PA (W32 1) $$ [HRS] as %sl HRS
    · iframe Hst Hsite Hal HRS
    (try wp_auto)
    iapply HΦ
    iframe s HRS

end proof

end EtcdGrove
end Perennial
