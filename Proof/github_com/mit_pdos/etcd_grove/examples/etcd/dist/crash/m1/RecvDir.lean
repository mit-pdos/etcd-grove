/- Lean-first. Live receive observations under the store invariant, I-S. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBorn
import all Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
import all Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirRaw

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.raft.v3
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

private theorem recv_snap_mask : (↑snapDirN : CoPset) ⊆ (⊤ : CoPset) \ ↑dataBN := by
  have h : (↑dataBN : CoPset) ## ↑snapDirN := by
    unfold dataBN snapDirN; exact ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h q ⟨hn, hq⟩⟩

/-- I-S. The directory tells the store which evidence to read. Defer the
credit until then, since a file being installed needs the image registry. -/
theorem recv_dir_later (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : w64 → IProp GF) (i : w64) :
    ⊢ snapDirInvB sd γd img Rm -∗ snapSaved γd i -∗
      |NC={⊤ \ ↑dataBN}=> ▷ ((∃ D : backend.Data, □ img i D) ∨ □ Rm i) := by
  iintro #Hh #Hsv Hnc
  iunfold snapDirInvB at Hh
  icases Hh with ⟨%γk, %γl, %γh, #Hinv⟩
  imod snapDirInv_acc γh recv_snap_mask $$ Hinv with ⟨Hi, Hclose⟩
  iunfold snapDirInvK at Hi
  icases Hi with ⟨Hdi, Hb⟩
  icases Hb with (Hb | ⟨>Hc, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hc
  iunfold snapDirBody at Hb
  icases Hb with ⟨%M, %Es, %F, >Ha, HF, HM, HFr, #HEs, #HRm⟩
  iunfold snapSaved at Hsv
  ihave %HEi := ghost_map_lookup $$ Ha Hsv
  have hEi : Es.lookup i ≠ none := by simp [HEi]
  ihave Hread : ▷ (([∗map] j ↦ D ∈ M, snapFileAt sd Es j D ∗ □ img j D) ∗
      ((∃ D : backend.Data, □ img i D) ∨ □ Rm i)) $$ [HM]
  · inext
    cases hMi : M.lookup i with
    | none =>
      iframe HM
      iright; iintro !>
      have hp : Es.lookup i ≠ none ∧ M.lookup i = none := ⟨hEi, hMi⟩
      iapply HRm $$ %i %hp
    | some D =>
      icases (BigSepM.bigSepM_lookup_acc
        (Φ := fun (k : w64) (V : backend.Data) => iprop(snapFileAt sd Es k V ∗ □ img k V)) hMi).1
        $$ HM with ⟨⟨Hfile, #Himg⟩, Hback⟩
      isplitl [Hfile Hback]
      · iapply Hback; iframe Hfile Himg
      ileft; iexists D; iexact Himg
  icases Hread with ⟨HM, Hres⟩
  imod Hclose $$ [Hdi Ha HF HM HFr] with -
  · inext
    iunfold snapDirInvK
    iframe Hdi
    ileft
    iunfold snapDirBody
    iexists M, Es, F
    iframe Ha HF HM HFr HEs HRm
  imodintro
  iframe Hnc Hres

/-- I-S. The live directory owns the saved-index authority. Its bare
handle rules out a pre-installation store still owning a raw directory. -/
theorem recv_dir_excl (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : w64 → IProp GF) (E : GMap w64 Unit) :
    ⊢ snapDirInvB sd γd img Rm -∗ ghostMapAuth γd 1 E -∗ |NC={⊤ \ ↑dataBN}=> False := by
  iintro #Hh Hraw Hnc
  iunfold snapDirInvB at Hh
  icases Hh with ⟨%γk, %γl, %γh, #Hinv⟩
  imod snapDirInv_acc γh recv_snap_mask $$ Hinv with ⟨Hi, -⟩
  iunfold snapDirInvK at Hi
  icases Hi with ⟨-, Hb⟩
  icases Hb with (Hb | ⟨>Hc, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hc
  iunfold snapDirBody at Hb
  icases Hb with ⟨%M, %Es, %F, >Ha, -⟩
  ihave %h := ghostMapAuth_valid_2 _ 1 1 _ _ $$ Ha Hraw
  exfalso
  have h1 : ((1 : Qp) + 1).val ≤ 1 := h.1
  simp at h1
  grind

theorem recv_raw_auth (R : Roots) (sd : GoString) (γd : GName)
    (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF)
    (M : GMap w64 backend.Data) (E : GMap w64 Unit) :
    snapCrash.snapDirRawM R sd γd img Rm M E ⊢ ghostMapAuth γd 1 E := by
  unfold snapCrash.snapDirRawM
  iintro ⟨%J, %h, %F, -, -, Hauth, -⟩
  iexact Hauth

end Perennial.EtcdGrove.etcd_dist.Skel
