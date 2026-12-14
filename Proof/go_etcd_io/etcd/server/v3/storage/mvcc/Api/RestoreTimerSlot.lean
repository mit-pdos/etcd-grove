/- The restored store keeps its logical MVCC name. Its new backend's
pending registration is already enough to make the timer usable. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.NewStoreTimerDefs
import all Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.NewStoreTimerDefs
import all Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.SnapLaws
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.mvcc.api.TimerSlot

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

private theorem restore_curAt_split :
    callerShare.half.half.half + quarter.half.half.half = (1 : Qp).half.half.half := by
  rw [Qp.ext_iff]
  simp only [callerShare, quarter, Qp.val_add, Qp.val_half, Qp.val_one]
  grind

/-- Restore can activate the timer before resuming compaction. The caller
keeps three quarters of both resources. To recover the last quarter it
must retire the live reader using the matching observation key. -/
theorem activateRestore (s : Loc) (γ : StoreNames) (p' : PhysNames) (d : KBReal)
    (E₀ : CoPset) (hk : (γ.withPhys p').kb = some d) (hcm : d.cm = true) :
    writerInv (GF := GF) s γ ∗ writerReg s (γ.withPhys p') ∗
      slotFr γ ∗ writerFrag (γ.withPhys p') ={E₀}=∗
    ∃ (o : StoreObjs) (r g : GName),
      shareTok γ.api callerShare ∗ curAt (γ.withPhys p') (.own callerShare.half.half.half) o ∗
      observing (mvccNameOf γ) d g ∗ live r ∗ □ readRule (mvccNameOf γ) d r ∗
      □ (∀ E : CoPset, ⌜↑mvccN ⊆ E⌝ -∗ live r -∗ observing (mvccNameOf γ) d g ={E}=∗
        shareTok γ.api quarter ∗ curAt (γ.withPhys p') (.own quarter.half.half.half) o) := by
  iintro ⟨#Hwi, #Hrg, Ht, Hfrag⟩
  iunfold writerFrag at Hfrag
  icases Hfrag with ⟨%o, Hcur⟩
  icases shareTok_split γ.api callerShare quarter $$ [Ht] with ⟨Htc, Ht⟩
  · rw [shares_add]; iunfold slotFr at Ht; iexact Ht
  have hcf := (curAt_fractional (GF := GF) (γ.withPhys p') o).fractional
    callerShare.half.half.half quarter.half.half.half
  rw [restore_curAt_split] at hcf
  icases hcf.1 $$ Hcur with ⟨HcurC, Hcur⟩
  let C := handles (GF := GF) s s γ p'
  have hu : usable C γ.api d (active γ p' o) := active_usable s s γ p' o d hk hcm
  imod startSlot C (resources γ p' o d) γ.api d none hu E₀ $$ [Ht Hcur]
    with ⟨%r, %g, #Hi, Hlive, Hkey⟩
  · simp only [resources, active]; iframe Ht Hcur
  imodintro
  iexists o, r, g
  iframe Htc HcurC
  isplitl [Hkey]
  · iunfold observing
    unfold mvccNameOf
    iexists p', o, r, C
    isplitr; · ipureintro; exact hu
    iframe Hi Hkey
  isplitl [Hlive]; · iexact Hlive
  isplitr
  · iunfold readRule
    unfold mvccNameOf
    iintro !> %σ %P %S %X %E %he ⟨Hr, Hσ, Ho⟩
    iunfold mvccState at Hσ
    iunfold mvccState
    iapply readSlot C (resources γ p' o d) γ.api d r g σ P S X E he
    iframe Hi Hr Hσ Ho
    imodintro
    unfold C handles
    rw [writerInv_withPhys]
    iframe Hwi Hrg
  iintro !> %E %he Hlive Hobs
  iunfold observing at Hobs
  isimp only [mvccNameOf] at Hobs
  icases Hobs with ⟨%_, %_, %_, %_, -, -, Hkey⟩
  imod openSlot C (resources γ p' o d) γ.api d r g none E (nclose_subseteq' "timer" he)
    $$ [$Hi $Hkey] with ⟨Ha, ⟨-, Hcancel⟩⟩
  imod Hcancel $$ Hlive with -
  isimp only [resources, active] at Ha
  imodintro; iexact Ha

end Perennial.EtcdGrove.mvcc.api.TimerSlot
