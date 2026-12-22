/- Lean-first (no Rocq counterpart).

The proof of `os.RemoveAll.specAbsentSNE` (`Spec/os/RemoveAllNE.lean`): `os.RemoveAll.wp_proofAbsentS`
where the file system does not fail on `d/b` (`FsNoErrAt`, from `FsNoErr` and `PathFits (child d b)`):
the `unlink` and the `rmdir` of the absent `d/b` both answer `ENOENT` (`RemoveAllAbsentNE.lean`), which
the model takes for success. Untrusted.
-/
module

public import Proof.os.RemoveAllAbsentNE
public import Proof.os.RemoveAllTop
public import Spec.os.RemoveAllNE

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

theorem os.RemoveAll.wp_proofAbsentSNE : os.RemoveAll.specAbsentSNE (GF := GF) (hG := hG) := by
  intro d b j R qd dqn h qc hb hn hfs _ hfb
  have hat : FsNoErrAt (child d b) := ⟨hfs.on, hfb⟩
  wp_start as ⟨#Hos, #Hsi, Hp, Hn, Hperm⟩
  icases os.osPathS_facts R d _ j b hb $$ Hp with %hpf
  obtain ⟨hd, hp⟩ := hpf
  try wp_auto
  try rw [decide_eq_false (show child d b ≠ [] by simp [child])]
  try wp_auto
  wp_apply os.endsWithDot.wp_proofChild d b hb
  imod osLogLb_0 with #Hlb
  icases (os.osCallPerm_halves _ qc).2 $$ Hperm with ⟨Hg, Hperm⟩
  icases osCallPerm_child R d b _ _ _ $$ Hp Hg with ⟨Hp, Hg⟩
  try wp_auto
  wp_stub os.fsWithCall.impl
  wp_apply +noauto wp_osCallBeginGuardS R _ qc.half 0 CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hg Hlb as %t %sg %- Hg #Hlsg
  try wp_auto
  wp_apply os.model.wp_unlinkLoop_absentW d b R j (.only [b]) (DFrac.own qd) dqn h qc.half hb
    (by simp [NameSet.Mem]) hn
    $$ [Hp Hn Hperm] as %e ⟨%he, Hp, Hn, Hperm⟩
  · iframe; iframe #
  obtain rfl := he.2 hat
  rw [decide_eq_false (show ENOENT ≠ W64 0 by decide)]
  try wp_auto
  wp_apply os.model.wp_rmdirLoop_absentW d b R j (.only [b]) (DFrac.own qd) dqn h qc.half hb
    (by simp [NameSet.Mem]) hn
    $$ [Hp Hn Hperm] as %e1 ⟨%he1, Hp, Hn, Hperm⟩
  · iframe; iframe #
  obtain rfl := he1.2 hat
  rw [decide_eq_false (show ENOENT ≠ W64 0 by decide)]
  try wp_auto
  wp_apply wp_osLstatDirGuardS R (child d b) t sg qc.half hp CoPset.subseteq_top
    CoPset.subseteq_top $$ Hos Hsi Hg as %isDir %e5 %- Hg
  icases osCallPerm_unchild R d b _ _ _ $$ Hp Hg with ⟨Hp, Hg⟩
  iapply HΦ
  iframe
  iapply (os.osCallPerm_halves _ qc).1; iframe

end proof

end EtcdGrove
end Perennial
