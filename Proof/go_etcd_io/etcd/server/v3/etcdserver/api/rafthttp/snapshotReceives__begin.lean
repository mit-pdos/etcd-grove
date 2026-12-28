/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/snapshotReceives__begin.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.snapshotReceives__begin

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode sync go_etcd_io.etcd.server.v3.etcdserver.api

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions]

theorem rafthttp.snapshotReceives.begin.wp_proof :
    rafthttp.snapshotReceives.begin.spec (GF := GF) (hG := hG) := by
  intro s γv γf Sh q0 w
  wp_start as ⟨#Hs, #Hw, Htick⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold snapRecvOk at Hs
  icases Hs with ⟨⟨%γm, #Hmu⟩, #Hlaw⟩
  iunfold recvShareLaw at Hlaw
  icases Hlaw with ⟨#Hsp, #Hjn⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlk, HP⟩
  iunfold recvLockP at HP
  icases HP with ⟨%st, stopped, Hrun, Hf, Hrest⟩
  (try wp_auto)
  cases st with
  | true =>
    (try wp_auto)
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlk stopped Hrun Hf Hrest]
    · inext; iunfold recvLockP; iexists true; iframe
    (try wp_auto)
    iapply HΦ
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Htick
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hrest with ⟨%n, %q, %P, Had, Hsh, Himp⟩
    icases Hsp $$ Hsh with ⟨Hsh1, Hsh2⟩
    -- the map, made if this is the first receive
    (try wp_auto)
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ s_ptr ↦ s ∗ ∃ (m : Loc) (M : GMap Loc Unit), ⌜m ≠ null⌝ ∗
        s.[rafthttp.snapshotReceives, go!"running"] ↦□ m ∗ m ↦$ M ∗
        □ ∀ rc : Loc, ⌜(M !! rc).isSome⌝ -∗ ∃ w : GoInterface,
          rc.[_root_.Perennial.net.http.ResponseController, go!"rw"] ↦□ w ∗ http.readDeadlineOk w))) $$ [Hrun s]
    · iapply wp_fupd
      iunfold recvRunning at Hrun
      icases Hrun with (running | ⟨%m, %M, %Hm, #running, HM, #Hks⟩)
      · wp_auto
        wp_apply (wp_map_make1 (K := Loc) (V := Unit) _ _) as %m HM
        (try wp_auto)
        ihave %Hm := ownMap_not_nil m _ _ $$ HM
        ipersist running
        imodintro
        iframe s
        isplitr
        · ipureintro; rfl
        iexists m, ∅
        iframe HM running
        isplitr
        · ipureintro; exact Hm
        iintro !> %rc %h
        simp at h
      · wp_auto
        rw [_root_.decide_eq_false (show ¬ m = map.nil from Hm)]
        (try wp_auto)
        imodintro
        iframe s
        isplitr
        · ipureintro; rfl
        iexists m, M
        iframe HM running Hks
        ipureintro; exact Hm
    iintro %v ⟨%Hv, s, %m, %M, %Hm, #running, HM, #Hks⟩
    subst Hv
    (try wp_auto)
    -- `rc := http.NewResponseController(w)`
    wp_func_call
    (try wp_call)
    (try wp_auto)
    obtain ⟨rcl, hrcl⟩ : ∃ rcl : Loc, rcl = «$r0_ptr» := ⟨_, rfl⟩
    subst hrcl
    iStructNamedSuffix «$r0» "_rc"
    ipersist rw_rc
    (try wp_auto)
    wp_apply (wp_mapInsert (K := Loc) (V := Unit)) $$ [$HM] as HM
    (try wp_auto)
    wp_apply recvJoin.wp_Add (Sh q.half) γv _ n P $$ [$Had $Htick] as ⟨Had, Hdone⟩
    (try wp_auto)
    ipersist s; ipersist rc
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlk stopped HM Hf Had Hsh1 Himp]
    · inext; iunfold recvLockP; iexists false
      iframe stopped Hf
      isplitl [HM]
      · iunfold recvRunning; iright
        iexists m, _
        iframe HM running
        isplitr
        · ipureintro; exact Hm
        iintro !> %rc' %h
        by_cases he : rc' = rcl
        · subst he
          iexists w
          iframe #
        · rw [GMap.lookup_insert_ne _ _ (Ne.symm he)] at h
          iapply Hks $$ %rc' %h
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexists n + 1, q.half, iprop(P ∗ Sh q.half)
      iframe Had Hsh1
      iintro ⟨HP, H1⟩ H2
      iapply ncfupd_bind
      isplitl [H1 H2]
      · iapply Hjn $$ H1 H2
      iintro H
      iapply Himp $$ HP H
    (try wp_auto)
    iapply HΦ
    simp only [↓reduceIte]
    iexists q.half
    iframe Hsh2
    -- the returned function
    iunfold recvEndOk
    iintro %Ψ Hsh HΨ
    wp_auto
    wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlk, HP⟩
    iunfold recvLockP at HP
    icases HP with ⟨%st, stopped, Hrun, Hf, Hrest⟩
    iunfold recvRunning at Hrun
    icases Hrun with (Hrun | ⟨%m', %M', %Hm', #running', HM, #Hks'⟩)
    · ihave %Heq := typedPointsto_agree_wand _ _ _ _ _ $$ Hrun running
      exact absurd Heq.symm Hm
    ihave %Heq := typedPointsto_agree_wand _ _ _ _ _ $$ running' running
    subst Heq
    (try wp_auto)
    wp_apply (wp_mapDelete (K := Loc) (V := Unit)) $$ [$HM] as HM
    (try wp_auto)
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlk stopped HM Hf Hrest]
    · inext; iunfold recvLockP; iexists st
      iframe stopped Hf Hrest
      iunfold recvRunning; iright
      iexists _, _
      iframe HM running
      isplitr
      · ipureintro; exact Hm
      iintro !> %rc' %h
      by_cases he : rc' = rcl
      · subst he
        rw [GMap.lookup_delete_eq] at h
        simp at h
      · rw [GMap.lookup_delete_ne _ (Ne.symm he)] at h
        iapply Hks' $$ %rc' %h
    (try wp_auto)
    wp_apply recvJoin.wp_Done γv _ _ $$ [$Hdone $Hsh] as Htick
    (try wp_auto)
    iapply HΨ $$ Htick

end proof

end EtcdGrove
end Perennial
