/- Lean-first. Inspect a saved index without taking its file (I-S). -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
import all Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- I-S. A received snapshot may already have been taken or released. Read the
current image certificate or the removal evidence under the live directory
invariant. Leave every file and the saved-index authority in place. -/
theorem snapDir_peek (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : w64 → IProp GF) (i : w64) :
    ⊢ £ 1 -∗ snapDirInvB sd γd img Rm -∗ snapSaved γd i -∗
      |NC={⊤}=> ((∃ D : backend.Data, □ img i D) ∨ □ Rm i) := by
  iintro Hlc #Hh #Hsv Hnc
  iunfold snapDirInvB at Hh
  icases Hh with ⟨%γk, %γl, %γh, #Hinv⟩
  iinv Hinv with Hi Hclose
  imod (lc_fupd_elim_later (P := snapDirInvK sd γd γk γl γh img Rm)) $$ Hlc Hi with Hi
  iunfold snapDirInvK at Hi
  icases Hi with ⟨Hdi, Hb⟩
  icases Hb with (Hb | ⟨Hc, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hc
  iunfold snapDirBody at Hb
  icases Hb with ⟨%M, %Es, %F, Ha, %HF, HM, HFr, #HEs, #HRm⟩
  iunfold snapSaved at Hsv
  ihave %HEi := ghost_map_lookup $$ Ha Hsv
  have hEi : Es.lookup i ≠ none := by simp [HEi]
  ihave Hread : ([∗map] j ↦ D ∈ M, snapFileAt sd Es j D ∗ □ img j D) ∗
      ((∃ D : backend.Data, □ img i D) ∨ □ Rm i) $$ [HM]
  · cases hMi : M.lookup i with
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
  imod Hclose $$ [Hdi Ha HM HFr] with -
  · inext
    iunfold snapDirInvK
    iframe Hdi
    ileft
    iunfold snapDirBody
    iexists M, Es, F
    iframe Ha HM HFr HEs HRm
    ipureintro; exact HF
  imodintro
  iframe Hnc Hres

end EtcdGrove
end Perennial
