/- The temporary-name ticket crosses from the crash member to the backend
without withdrawing the names from their crash invariant. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvDfCell
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirKeepR

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Fs backend

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

theorem tmpRowB_eq (j : Ino) (γ : GName) :
    tmpRowB (GF := GF) j γ = tmpRow hG.goose_localGS j γ := by
  have he : tmpContentsB (GF := GF) j = tmpContents hG.goose_localGS j := by
    funext st
    rcases st with _ | ⟨b, h⟩ <;> rfl
  unfold tmpRowB tmpRow
  rw [he]

variable [FsNoErrAll] [go.BasicIntoValInj]

/-- In crash mode only the idle ticket and directory access leave the cell.
The name claim is always in the same row read by recovery. -/
theorem tmpCell_lend (sd : GoString) :
    tmpCell hG.goose_localGS sd ⊣⊢
      ∃ j : Ino, dfgDirC (GF := GF) (child sd go!"db") j := by
  unfold tmpCell dfgDirC
  simp only [onFs_eq, tmpRowB_eq, show tmpN = defragTmpN from rfl]
  constructor
  · iintro ⟨%R, %q, %qc, %J, %γ, #Hos, #Hsi, Hp, Hc, #Hi, Hg⟩
    iexists J, R, sd, go!"db", q, qc, γ
    iframe Hos Hsi Hp Hc Hi Hg
    ipureintro; exact ⟨rfl, by unfold NameOk; decide⟩
  · iintro ⟨%J, %R, %d, %b, %q, %qc, %γ, %he, #Hos, #Hsi, Hp, Hc, #Hi, Hg⟩
    obtain ⟨rfl, rfl⟩ := Fs.child_eq (show NameOk go!"db" by unfold NameOk; decide) he.2 he.1
    iexists R, q, qc, J, γ
    iframe Hos Hsi Hp Hc Hi Hg

end Perennial.EtcdGrove.etcd_dist.Skel

end
