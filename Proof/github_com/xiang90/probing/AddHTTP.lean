/-
AddHTTP keeps the map mutex through insertion and spawning. The new target
owns its close right in the map, and the worker can observe its cancellation.
-/
module

public import Spec.github_com.xiang90.probing.AddHTTP
public import Perennial.Proof.sync.Results
public import Perennial.Spec.time.NewTicker

@[expose] public section
noncomputable section

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.xiang90.probing.Assumptions]

local notation "st" => github_com.xiang90.probing.status

theorem probing.prober.AddHTTP.wp_proof
    (hNew : time.NewTicker.spec (GF := GF) (hG := hG))
    (hWorker : probing.prober.workerSpec (GF := GF) (hG := hG)) :
    probing.prober.AddHTTP.spec (GF := GF) (hG := hG) := by
  intro p id endpoints ss rt hne hplain
  wp_start as ⟨#Hdirect, #Haddrs, #Htr, #Hrt, ⟨%γ, #Hmu⟩, Heps⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Hi : isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing $$ []
  · iPkgInit
  ihave Hf : (github_com.xiang90.probing.proberInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hi
  iunfold github_com.xiang90.probing.proberInit at Hf
  icases Hf with ⟨%_, %err, -, #Herr, -⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold probing.targets at HR
  icases HR with ⟨%m, %M, Hrec, Hm, Hchs⟩
  wp_auto
  wp_apply wp_map_lookup2 $$ [$Hm] as Hm
  cases hM : M !! id with
  | some old =>
    simp only [Option.isSome_some, decide_true]
    wp_auto
    wp_apply sync.Mutex.wp_Unlock _ _ (probing.targets p) $$ [$Hmu $Hlk Hrec Hm Hchs]
    · inext; iunfold probing.targets; iexists _, _; iframe
    iapply HΦ; itrivial
  | none =>
    wp_auto
    wp_apply chan.wp_make1 (V := Unit) as %sc %γs ⟨#Hsch, %_, Hsoc⟩
    irename «$r0» => Hstatus
    generalize «$r0_ptr» = s at *
    ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hstatus
    iStructNamed Hstatus
    ipersist stopC
    imod alloc_broadcast_chan (E := ⊤) (iprop(True) : IProp GF) γs sc $$ Hsch Hsoc with Hpend
    ihave #Hunk := ownBroadcastChan_Unknown _ _ _ _ $$ Hpend
    imod sync.init_Mutex (probing.measurements s) ⊤ (structFieldRef st go!"mu" s) $$ mu
      [srtt total loss health err clockdiff] with #Hmeasure
    · inext; iunfold probing.measurements; iexists _, _, _, _, _, _; iframe
      iapply http.errStrOk_nil
    wp_apply wp_mapInsert $$ [$Hm] as Hm
    wp_apply hNew as %t %tch %γt #Ht
    · ipureintro; decide
    wp_apply wp_fork $$ [p s endpoints ticker Heps]
    · change Iris.ProofMode.Entails' _
        (WP (probing.prober.worker p_ptr endpoints_ptr s_ptr ticker_ptr) {{ v, ⌜val.isPanic v = false⌝ }})
      iapply hWorker p_ptr endpoints_ptr s_ptr ticker_ptr p s t tch γt endpoints ss rt hne hplain
      iframe p endpoints s ticker Heps
      iframe Hdirect Haddrs Htr Hrt Hi Ht
      iunfold probing.observed
      iexists sc, γs
      iframe #
      ipureintro; exact Hnn
    wp_apply sync.Mutex.wp_Unlock _ _ (probing.targets p) $$ [$Hmu $Hlk Hrec Hm Hchs Hpend]
    · inext
      iunfold probing.targets
      iexists _, _
      iframe Hrec Hm
      iapply (BigSepM.bigSepM_insert hM).2
      iframe Hchs
      iunfold probing.target
      iexists sc, γs
      iframe Hpend
      iframe #
      ipureintro; exact Hnn
    iapply HΦ; itrivial

end proof
end EtcdGrove
end Perennial
