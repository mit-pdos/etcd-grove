/-
Proof of `Spec/go_uber_org/zap/Logger__checkAny.lean` over zap's code (`logger.go:322-430`): the level test, the core's
`Check`, the terminal hooks, then the entry's caller and stack trace.
-/
module

public import Spec.go_uber_org.zap.LoggerAt
public import Spec.go_uber_org.zap.Logger__checkAny
public import Spec.go_uber_org.zap.CallerReportLaw
public import Spec.go_uber_org.zap.internal.stacktrace.Capture
public import Spec.go_uber_org.zap.internal.stacktrace.Stack__Count
public import Spec.go_uber_org.zap.internal.stacktrace.Stack__Next
public import Spec.go_uber_org.zap.internal.stacktrace.Stack__Free
public import Spec.go_uber_org.zap.internal.stacktrace.Formatter__FormatFrame
public import Spec.go_uber_org.zap.internal.stacktrace.Formatter__FormatStack
public import Spec.go_uber_org.zap.buffer.Buffer__String
public import Spec.go_uber_org.zap.buffer.Buffer__Free
public import Proof.go_uber_org.zap.zapcore.AddCore
public import Batteries.Tactic.PermuteGoals
public import Perennial.Spec.time.Time__UTC
public import Perennial.Proof.time.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_uber_org.zap.Assumptions]

set_option maxHeartbeats 1000000 in
theorem zap.Logger.check.wp_proofAny [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (wp_Get : zap.internal.pool.Pool.Get.spec (GF := GF) (hG := hG))
    (wp_Capture : zap.stacktrace.Capture.spec (GF := GF) (hG := hG))
    (wp_Count : zap.stacktrace.Stack.Count.spec (GF := GF) (hG := hG))
    (wp_Next : zap.stacktrace.Stack.Next.spec (GF := GF) (hG := hG))
    (wp_Free : zap.stacktrace.Stack.Free.spec (GF := GF) (hG := hG))
    (wp_FormatFrame : zap.stacktrace.Formatter.FormatFrame.spec (GF := GF) (hG := hG))
    (wp_FormatStack : zap.stacktrace.Formatter.FormatStack.spec (GF := GF) (hG := hG))
    (wp_String : zap.buffer.Buffer.String.spec (GF := GF) (hG := hG))
    (wp_BFree : zap.buffer.Buffer.Free.spec (GF := GF) (hG := hG))
    (wp_report : zap.callerReport.law (GF := GF) (hG := hG))
    (wp_UTC : time.Time.UTC.spec (GF := GF) (hG := hG)) :
    zap.Logger.check.specAny (GF := GF) (hG := hG) := by
  intro m B l w msg hw
  wp_start as ⟨%Hnn, #Hok⟩
  obtain ⟨H, hH⟩ : ∃ H, H = zap.levelHook w := ⟨_, rfl⟩
  rw [← hH]
  unfold zap.loggerW
  icases Hok with ⟨⟨%co, %mc, #Hcore, #Hcok, -, #Hwr⟩, #Hdev, ⟨%ac, #Hac⟩, #Hpan, #Hfat,
    ⟨%nm, #Hname, -⟩, ⟨%c, #Hclk⟩, -, -, ⟨%k, #Hk⟩⟩
  ihave %Hci : (iprop(⌜∃ ci : GoInterfaceOk, co = GoInterface.ok ci⌝) : IProp GF) $$ []
  · unfold zapcore.coreOk
    icases Hcok with ⟨%ci, %hci, -⟩
    ipureintro; exact ⟨ci, hci⟩
  obtain ⟨ci, rfl⟩ := Hci
  ihave #Hzc : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.zapcore $$ []
  · iPkgInit
  imod machineClockLb_min with #Hmclk
  wp_auto
  wp_bind (App (Val wrapDefer) _)
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  -- below `DPanicLevel` the core may be disabled
  by_cases hlt : sint.Z w < sint.Z (W8 3)
  on_goal 1 =>
    rw [decide_eq_true hlt]
    wp_auto
    icases zapcore.core_wp $$ Hcok with ⟨#HE, -⟩
    wp_apply HE as %en %hen
    iclear HE
    cases en
    · wp_auto
      iapply HΦ
      ileft; ipureintro
      exact ⟨rfl, hlt⟩
    clear hen
  on_goal 2 => rw [decide_eq_false hlt]
  all_goals
    wp_auto
    wp_method_call
    wp_call
    wp_auto
    wp_apply (time.wp_Now _) $$ [$Hmclk] as %t -
    icases zapcore.core_wp $$ Hcok with ⟨-, #HC⟩
    wp_apply HC as %ce Hce
    iclear HC
    icases Hce with (%hce | ⟨%hlev, Hce⟩)
    · -- the core does not write: at a terminal level the entry is a fresh one with the level's hook
      subst hce
      rcases hw with hw | rfl | rfl
      · have hw4 : ¬ w = W8 4 := by intro h; subst h; revert hw; decide
        have hw5 : ¬ w = W8 5 := by intro h; subst h; revert hw; decide
        have hw3 : ¬ w = W8 3 := by intro h; subst h; revert hw; decide
        rw [decide_eq_false hw4]
        wp_auto
        rw [decide_eq_false hw5]
        wp_auto
        rw [decide_eq_false hw3]
        wp_auto
        iapply HΦ
        ileft; ipureintro
        exact ⟨rfl, hw⟩
      all_goals
        try wp_auto
        wp_func_call
        wp_call
        try wp_auto
        wp_method_call
        wp_call
        try wp_auto
        wp_apply zapcore.wp_getCheckedEntry wp_Get $$ Hzc as %ce ⟨%Hcnn, Hce⟩
        unfold zapcore.freshEntry
        icases Hce with ⟨%v, Hv, %hv, Hb, Hc, Hcap⟩
        try wp_auto
        iapply HΦ
        iright
        isplitr
        · ipureintro; exact Hcnn
        ihave Hv : (∃ v' : zap.zapcore.CheckedEntry, ce ↦ v' ∗ ⌜v'.dirty' = false ∧ v'.after' = H ∧
            v'.ErrorOutput' = GoInterface.nil ∧ v'.Entry'.Message' = msg ∧ v'.before' = v.before' ∧
            v'.cores' = v.cores'⌝ : IProp GF) $$ [Hv]
        · iexists _
          iframe Hv
          ipureintro
          exact ⟨hv.1, by rw [hH]; rfl, hv.2.2, rfl, rfl, rfl⟩
        icases Hv with ⟨%v', Hv, %hv'⟩
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv'
        iapply zapcore.loggedEntry_intro ce msg H v' [] h1 h2 (by simp) h4
        rw [h5, h6]
        iframe
        isplitr
        · ileft; ipureintro; exact h3
        iapply BigSepL.bigSepL_nil.2
        itrivial
    icases Hwr with (%h128 | #Hwr)
    · exfalso
      have hlev' : mc ≤ sint.Z w := hlev
      rcases hw with hw | rfl | rfl
      · omega
      · revert hlev'; have : sint.Z (W8 4) = 4 := rfl
        omega
      · revert hlev'; have : sint.Z (W8 5) = 5 := rfl
        omega
    unfold zap.writerOk
    icases Hwr with ⟨⟨%e, #Heo, #Hsink⟩, ⟨%a, %ka, #Hast, #Hen⟩⟩
    icases zapcore.loggedEntry_open $$ Hce with ⟨%v0, %cs, Hv, %hv, -, Hb, Hc, Hcap, Hcs⟩
    ihave %Hcnn := typedPointsto_not_null _ _ _ $$ Hv
    rcases hw with hw | rfl | rfl
    on_goal 1 =>
      have hw4 : ¬ w = W8 4 := by intro h; subst h; revert hw; decide
      have hw5 : ¬ w = W8 5 := by intro h; subst h; revert hw; decide
      have hw3 : ¬ w = W8 3 := by intro h; subst h; revert hw; decide
      rw [decide_eq_false hw4]
      wp_auto
      rw [decide_eq_false hw5]
      wp_auto
      rw [decide_eq_false hw3]
      wp_auto
      rw [decide_eq_false Hcnn]
      wp_auto
      ihave Hv : (∃ v : zap.zapcore.CheckedEntry, ce ↦ v ∗ ⌜v.dirty' = false ∧ v.after' = H ∧ v.Entry'.Message' = msg ∧
        v.before' = v0.before' ∧ v.cores' = v0.cores' ∧ v.ErrorOutput' = e⌝ : IProp GF) $$ [Hv]
      · iexists _
        iframe Hv
        ipureintro
        exact ⟨hv.1, by rw [hv.2.1, hH, zap.levelHook, ite_eq_right hw4, ite_eq_right hw5], hv.2.2.2, rfl, rfl, rfl⟩
    on_goal 2 =>
      try wp_auto
      wp_func_call
      wp_call
      try wp_auto
      wp_method_call
      wp_call
      wp_auto
      rw [decide_eq_false Hcnn]
      wp_auto
      ihave Hv : (∃ v : zap.zapcore.CheckedEntry, ce ↦ v ∗ ⌜v.dirty' = false ∧ v.after' = H ∧ v.Entry'.Message' = msg ∧
        v.before' = v0.before' ∧ v.cores' = v0.cores' ∧ v.ErrorOutput' = e⌝ : IProp GF) $$ [Hv]
      · iexists _
        iframe Hv
        ipureintro
        exact ⟨hv.1, by rw [hH]; rfl, hv.2.2.2, rfl, rfl, rfl⟩
    on_goal 3 =>
      try wp_auto
      wp_func_call
      wp_call
      try wp_auto
      wp_method_call
      wp_call
      wp_auto
      rw [decide_eq_false Hcnn]
      wp_auto
      ihave Hv : (∃ v : zap.zapcore.CheckedEntry, ce ↦ v ∗ ⌜v.dirty' = false ∧ v.after' = H ∧ v.Entry'.Message' = msg ∧
        v.before' = v0.before' ∧ v.cores' = v0.cores' ∧ v.ErrorOutput' = e⌝ : IProp GF) $$ [Hv]
      · iexists _
        iframe Hv
        ipureintro
        exact ⟨hv.1, by rw [hH]; rfl, hv.2.2.2, rfl, rfl, rfl⟩
    all_goals
      have hlen := hv.2.2.1
      clear hv
      icases Hv with ⟨%v, Hv, %hv⟩
      obtain ⟨hdirty, hafter, hmsg, hbef, hcor, herr⟩ := hv
      rw [← hbef, ← hcor]
      ihave %Hei : (iprop(⌜∃ ei : GoInterfaceOk, a = GoInterface.ok ei⌝) : IProp GF) $$ []
      · unfold zapcore.enablerOk
        icases Hen with ⟨%ei, %hei, -⟩
        ipureintro; exact ⟨ei, hei⟩
      obtain ⟨ei, rfl⟩ := Hei
      wp_auto
      icases zapcore.enabler_wp $$ Hen with #Hen'
      wp_apply Hen' as %st -
      iclear Hen'
      ihave #Hst : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.internal.stacktrace $$ []
      · iPkgInit
      ihave Hfin : (∀ (x : zap.zapcore.CheckedEntry), ⌜x.dirty' = false ∧ x.after' = H ∧ x.ErrorOutput' = e ∧
          x.before' = v.before' ∧ x.cores' = v.cores' ∧ x.Entry'.Message' = msg⌝ -∗ ce ↦ x -∗
          ⌜ce ≠ null⌝ ∗ zapcore.loggedEntry ce msg H : IProp GF) $$ [Hb Hc Hcap Hcs]
      · iintro %x %hx Hx
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
        isplitr
        · ipureintro; exact Hcnn
        iapply zapcore.loggedEntry_intro ce msg H x cs h1 h2 hlen h6
        rw [h3, h4, h5]
        iframe
        iright; iexact Hsink
      by_cases hnone : ac = false ∧ st = false
      · obtain ⟨rfl, rfl⟩ := hnone
        wp_auto
        iapply HΦ
        iright
        iapply Hfin $$ [] Hv
        ipureintro
        exact ⟨hdirty, hafter, herr, rfl, rfl, hmsg⟩
      ihave %He : (iprop(⌜∃ e' : GoInterfaceOk, e = GoInterface.ok e'⌝) : IProp GF) $$ []
      · unfold zapcore.errSinkOk
        icases Hsink with ⟨%e', %he', -⟩
        ipureintro; exact ⟨e', he'⟩
      obtain ⟨e', rfl⟩ := He
      icases zapcore.errSink_Sync $$ Hsink with #HSync
      cases ac <;> cases st
      · exact absurd ⟨rfl, rfl⟩ hnone
      · wp_auto
        wp_apply wp_Capture _ _ (Or.inr rfl) $$ [$Hst] as %sk Hsk
        try wp_auto
        wp_apply wp_Count $$ [$Hsk] as %n Hsk
        try wp_auto
        by_cases hn : n = W64 0
        · subst hn
          wp_auto
          wp_apply wp_Free $$ [$Hsk]
          iapply HΦ
          iright
          iapply Hfin $$ [] Hv
          ipureintro
          exact ⟨hdirty, hafter, herr, rfl, rfl, hmsg⟩
        rw [decide_eq_false hn]
        wp_auto
        wp_apply wp_Next $$ [$Hsk] as %fr %more Hsk
        try wp_auto
        ihave #Hbi : (isPkgInit pkg_id.go_uber_org.zap.internal.bufferpool : IProp GF) $$ []
        · iPkgInit
        ihave #Hbp : (∃ f : GoFunc, typedPointsto (globalAddr zap.internal.bufferpool.Get) f DFrac.discard ∗
            zap.internal.pool.fnSpec f zap.ownBuffer : IProp GF) $$ []
        · iapply isPkgInit_access $$ Hbi
        icases Hbp with ⟨%gf, #Hgf, #Hget⟩
        unfold zap.internal.pool.fnSpec
        wp_auto
        wp_apply Hget as %bf Hbf
        try wp_auto
        wp_func_call
        wp_call
        wp_auto
        wp_apply wp_FormatFrame $$ [$stackfmt $Hbf] as ⟨⟨%ne, stackfmt⟩, Hbf⟩
        try wp_auto
        cases more
        · try wp_auto
          wp_apply wp_String $$ [$Hbf] as %str Hbf
          try wp_auto
          wp_apply wp_BFree $$ [$Hbf]
          try wp_auto
          wp_apply wp_Free $$ [$Hsk]
          iapply HΦ
          iright
          iapply Hfin $$ [] Hv
          ipureintro
          exact ⟨hdirty, hafter, herr, rfl, rfl, hmsg⟩
        · wp_auto
          wp_apply wp_FormatStack $$ [$stackfmt $Hbf $Hsk] as ⟨⟨%ne', stackfmt⟩, Hbf, Hsk⟩
          try wp_auto
          wp_apply wp_String $$ [$Hbf] as %str Hbf
          try wp_auto
          wp_apply wp_BFree $$ [$Hbf]
          try wp_auto
          wp_apply wp_Free $$ [$Hsk]
          iapply HΦ
          iright
          iapply Hfin $$ [] Hv
          ipureintro
          exact ⟨hdirty, hafter, herr, rfl, rfl, hmsg⟩
      · wp_auto
        wp_apply wp_Capture _ _ (Or.inl rfl) $$ [$Hst] as %sk Hsk
        try wp_auto
        wp_apply wp_Count $$ [$Hsk] as %n Hsk
        try wp_auto
        by_cases hn : n = W64 0
        · subst hn
          wp_auto
          isimp only
          wp_apply wp_UTC as %t' -
          try wp_auto
          wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk time.Time.ty #t']
          · isplitr
            · ipureintro; rfl
            iintro %sl ⟨Hsl, -⟩
            wp_auto
            wp_apply wp_report $$ [$Hsl $Hsink] as %n' %err' -
            try wp_auto
            wp_apply HSync as %err'' -
            try wp_auto
            wp_apply wp_Free $$ [$Hsk]
            iapply HΦ
            iright
            iapply Hfin $$ [] Hv
            ipureintro
            exact ⟨hdirty, hafter, herr, rfl, rfl, hmsg⟩
        rw [decide_eq_false hn]
        wp_auto
        wp_apply wp_Next $$ [$Hsk] as %fr %more Hsk
        try wp_auto
        wp_apply wp_Free $$ [$Hsk]
        iapply HΦ
        iright
        iapply Hfin $$ [] Hv
        ipureintro
        exact ⟨hdirty, hafter, herr, rfl, rfl, hmsg⟩
      · wp_auto
        wp_apply wp_Capture _ _ (Or.inr rfl) $$ [$Hst] as %sk Hsk
        try wp_auto
        wp_apply wp_Count $$ [$Hsk] as %n Hsk
        try wp_auto
        by_cases hn : n = W64 0
        · subst hn
          wp_auto
          isimp only
          wp_apply wp_UTC as %t' -
          try wp_auto
          wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk time.Time.ty #t']
          · isplitr
            · ipureintro; rfl
            iintro %sl ⟨Hsl, -⟩
            wp_auto
            wp_apply wp_report $$ [$Hsl $Hsink] as %n' %err' -
            try wp_auto
            wp_apply HSync as %err'' -
            try wp_auto
            wp_apply wp_Free $$ [$Hsk]
            iapply HΦ
            iright
            iapply Hfin $$ [] Hv
            ipureintro
            exact ⟨hdirty, hafter, herr, rfl, rfl, hmsg⟩
        rw [decide_eq_false hn]
        wp_auto
        wp_apply wp_Next $$ [$Hsk] as %fr %more Hsk
        try wp_auto
        ihave #Hbi : (isPkgInit pkg_id.go_uber_org.zap.internal.bufferpool : IProp GF) $$ []
        · iPkgInit
        ihave #Hbp : (∃ f : GoFunc, typedPointsto (globalAddr zap.internal.bufferpool.Get) f DFrac.discard ∗
            zap.internal.pool.fnSpec f zap.ownBuffer : IProp GF) $$ []
        · iapply isPkgInit_access $$ Hbi
        icases Hbp with ⟨%gf, #Hgf, #Hget⟩
        unfold zap.internal.pool.fnSpec
        wp_auto
        wp_apply Hget as %bf Hbf
        try wp_auto
        wp_func_call
        wp_call
        wp_auto
        wp_apply wp_FormatFrame $$ [$stackfmt $Hbf] as ⟨⟨%ne, stackfmt⟩, Hbf⟩
        try wp_auto
        cases more
        · try wp_auto
          wp_apply wp_String $$ [$Hbf] as %str Hbf
          try wp_auto
          wp_apply wp_BFree $$ [$Hbf]
          try wp_auto
          wp_apply wp_Free $$ [$Hsk]
          iapply HΦ
          iright
          iapply Hfin $$ [] Hv
          ipureintro
          exact ⟨hdirty, hafter, herr, rfl, rfl, hmsg⟩
        · wp_auto
          wp_apply wp_FormatStack $$ [$stackfmt $Hbf $Hsk] as ⟨⟨%ne', stackfmt⟩, Hbf, Hsk⟩
          try wp_auto
          wp_apply wp_String $$ [$Hbf] as %str Hbf
          try wp_auto
          wp_apply wp_BFree $$ [$Hbf]
          try wp_auto
          wp_apply wp_Free $$ [$Hsk]
          iapply HΦ
          iright
          iapply Hfin $$ [] Hv
          ipureintro
          exact ⟨hdirty, hafter, herr, rfl, rfl, hmsg⟩

end proof

end EtcdGrove
end Perennial
