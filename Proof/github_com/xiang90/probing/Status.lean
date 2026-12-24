/-
The map lock serializes Status with insertion and removal. The status mutex
protects a separate set of fields, which remain readable after removal.
-/
module

public import Spec.github_com.xiang90.probing.Status
public import Perennial.Proof.sync.Results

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

omit package_sem in
private theorem observed_lookup {M : GMap GoString Loc} {id : GoString} {s : Loc} (hM : M !! id = some s) :
    ([∗map] _id ↦ t ∈ M, probing.target (GF := GF) t) ⊢ probing.observed s := by
  iintro Hchs
  ihave Hs := BigSepM.bigSepM_lookup (Φ := fun _ s => probing.target s) hM $$ Hchs
  iunfold probing.target at Hs
  icases Hs with ⟨%c, %γ, #Hfield, Hch, %hne, #Hlock⟩
  ihave #Hunk := ownBroadcastChan_Unknown _ _ _ _ $$ Hch
  iunfold probing.observed
  iexists c, γ
  iframe #
  ipureintro; exact hne

theorem probing.prober.Status.wp_proof : probing.prober.Status.spec (GF := GF) (hG := hG) := by
  intro p id
  wp_start as ⟨%γ, #Hmu⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hi : isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing $$ []
  · iPkgInit
  ihave Hf : (github_com.xiang90.probing.proberInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hi
  iunfold github_com.xiang90.probing.proberInit at Hf
  icases Hf with ⟨%err, %_, #Herr, -, %hne, -⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold probing.targets at HR
  icases HR with ⟨%m, %M, Hrec, Hm, Hchs⟩
  wp_auto
  wp_apply wp_map_lookup2 $$ [$Hm] as Hm
  cases hM : M !! id with
  | some s =>
    ihave #Hs := observed_lookup hM $$ Hchs
    simp only [Option.isSome_some, Option.getD_some, decide_true]
    wp_auto
    wp_apply sync.Mutex.wp_Unlock _ _ (probing.targets p) $$ [$Hmu $Hlk Hrec Hm Hchs]
    · inext; iunfold probing.targets; iexists _, _; iframe
    iapply HΦ
    iright
    iexists s
    iframe #
    ipureintro; exact ⟨rfl, rfl⟩
  | none =>
    wp_auto
    wp_apply sync.Mutex.wp_Unlock _ _ (probing.targets p) $$ [$Hmu $Hlk Hrec Hm Hchs]
    · inext; iunfold probing.targets; iexists _, _; iframe
    iapply HΦ
    ileft
    ipureintro; exact hne

-- All four getters acquire and defer the release of the same measurement
-- mutex. Each read observes the field under that lock. Err also retains the
-- persistent permission to call Error on the value that was read.
local macro "read_measurement" post:pmTerm : tactic => `(tactic| (
  intro s
  wp_start as #Hs
  ihave #Hsync : isPkgInit (PROP := IProp _) pkg_id.sync $$ []
  · iPkgInit
  iunfold probing.observed at Hs
  icases Hs with ⟨%_, %_, -, -, -, %γ, #Hmu⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply sync.Mutex.wp_Lock $$ [Hmu] as ⟨Hlk, HR⟩
  · iexact Hmu
  iunfold probing.measurements at HR
  icases HR with ⟨%rtt, %total, %lost, %ok, %err, %diff, Hrtt, Htotal, Hlost, Hok, Herr, Hdiff, #Hstr⟩
  wp_auto
  wp_apply sync.Mutex.wp_Unlock _ _ (probing.measurements s) $$ [Hmu Hlk Hrtt Htotal Hlost Hok Herr Hdiff]
  · iframe Hmu Hlk
    inext
    iunfold probing.measurements
    iexists rtt, total, lost, ok, err, diff
    iframe
    iexact Hstr
  iapply $post
  first | itrivial | iexact Hstr))

theorem probing.status.Health.wp_proof : probing.status.Health.spec (GF := GF) (hG := hG) := by
  read_measurement HΦ

theorem probing.status.SRTT.wp_proof : probing.status.SRTT.spec (GF := GF) (hG := hG) := by
  read_measurement HΦ

theorem probing.status.Err.wp_proof : probing.status.Err.spec (GF := GF) (hG := hG) := by
  read_measurement HΦ

theorem probing.status.ClockDiff.wp_proof : probing.status.ClockDiff.spec (GF := GF) (hG := hG) := by
  read_measurement HΦ

theorem probing.status.StopNotify.wp_proof : probing.status.StopNotify.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start as #Hs
  iunfold probing.observed at Hs
  icases Hs with ⟨%c, %γ, #Hfield, #Hch, -⟩
  wp_auto
  iapply HΦ
  iexists γ
  iexact Hch

end proof
end EtcdGrove
end Perennial
