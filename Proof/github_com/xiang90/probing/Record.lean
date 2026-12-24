/-
Both outcomes update all mutable measurements under the status mutex.
Neither needs the prober map lock or the right to close the stop channel.
-/
module

public import Spec.github_com.xiang90.probing.Record
public import Perennial.Proof.sync.Results
public import Perennial.Spec.time.Now
public import Perennial.Spec.time.Time__Sub
import Perennial.Golang.Theory.FloatRound

@[expose] public section
noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.xiang90.probing.Assumptions]

theorem probing.status.recordFailure.wp_proof :
    probing.status.recordFailure.spec (GF := GF) (hG := hG) := by
  intro s e
  wp_start as ⟨#Hs, #Hstr⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold probing.observed at Hs
  icases Hs with ⟨%_, %_, -, -, -, %γ, #Hmu⟩
  wp_apply wp_with_defer as %defer defer
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold probing.measurements at HR
  icases HR with ⟨%rtt, %total, %lost, %ok, %err, %diff, Hrtt, Htotal, Hlost, Hok, Herr, Hdiff, -⟩
  wp_auto
  wp_apply sync.Mutex.wp_Unlock _ _ (probing.measurements s) $$ [$Hmu $Hlk Hrtt Htotal Hlost Hok Herr Hdiff]
  · inext; iunfold probing.measurements
    iexists _, _, _, _, _, _
    iframe; iexact Hstr
  iapply HΦ; itrivial

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

theorem probing.status.record.wp_proof
    (hNow : time.Now.spec (GF := GF) (hG := hG))
    (hSub : time.Time.Sub.spec (GF := GF) (hG := hG)) :
    probing.status.record.spec (GF := GF) (hG := hG) := by
  intro s rtt stamp
  wp_start as #Hs
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave Hf : (github_com.xiang90.probing.proberInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  iunfold github_com.xiang90.probing.proberInit at Hf
  icases Hf with ⟨%_, %_, -, -, -, %a, #Ha⟩
  iunfold probing.observed at Hs
  icases Hs with ⟨%_, %_, -, -, -, %γ, #Hmu⟩
  wp_apply wp_with_defer as %defer defer
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold probing.measurements at HR
  icases HR with ⟨%prev, %total, %lost, %ok, %err, %diff, Hrtt, Htotal, Hlost, Hok, Herr, Hdiff, -⟩
  wp_auto
  wp_if_destruct
  all_goals
    try wp_auto
    wp_apply wp_float64_sub as %weight -
    wp_apply wp_float64_mul as %prevWeighted -
    wp_apply wp_float64_mul as %rttWeighted -
    wp_apply wp_float64_add as %result -
    wp_apply wp_float64_to_int64 as %newRTT -
    imod machineClockLb_min with #Hmclk
    wp_apply (hNow _) $$ [$Hmclk] as %now -
    wp_apply (hSub now stamp) as %elapsed -
    wp_apply sync.Mutex.wp_Unlock _ _ (probing.measurements s) $$ [$Hmu $Hlk Hrtt Htotal Hlost Hok Herr Hdiff]
    · inext; iunfold probing.measurements
      iexists _, _, _, _, _, _
      iframe; iapply http.errStrOk_nil
    iapply HΦ; itrivial

end proof
end EtcdGrove
end Perennial
