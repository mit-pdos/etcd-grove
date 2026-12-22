/-
The proof of `Spec/os/OpenFileDirS.lean`: the model's `EINTR` loop by Löb induction, each attempt a
`CallBegin` (the log's length at least the claim's last change, `osNames_next`) and the extension's `Open`
of a name holding a directory (or a path that does not fit, without `O_TRUNC`) with `O_CREAT`, which fails with
no effect (`wp_osOpenCreateSN_dir`). An
`EINTR` retries; any other errno builds the `PathError`. The existing-name loop of
`Proof/os/OpenFileExclS.lean`, without the atomic update.
-/
module

public import Proof.os.ErrorOk
public import Spec.os.OpenFileDirS
public import Proof.os.OpenCreateDirN
public import Proof.os.IgnoringEINTR
public import Proof.os.ForLoeb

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

theorem os.OpenFile.wp_proofCreateDirS : os.OpenFile.specCreateDirS (GF := GF) (hG := hG) := by
  intro d b flag perm R j J dq dqn h qc hfl hcr hpm hb hJ
  generalize hfl' : flag ||| W64 0x80000 = fl at hfl hcr hJ ⊢
  have hbN : (NameSet.only [b]).Mem b := by simp [NameSet.Mem]
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm, Hn⟩
  wp_create_perm (os.CreatePermOk_of_perm _ hpm)
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  imod osNames_next R j _ _ h CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, #Hlb⟩
  wp_for_bind
  iloeb as IH generalizing Hperm Hp Hn HΦ
  wp_for_step
  icases osCallPerm_child R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_open_stub
  wp_apply wp_osCallBeginS R _ qc h.next CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  try rw [os.file_ty_eq]
  try rw [os.File_ty_eq]
  try rw [show flag ||| W64 524288 = fl from hfl']
  (try wp_auto)
  wp_apply +noauto wp_osOpenCreateSN_dir R d b j J (.only [b]) dq dqn h t s0 qc fl hfl hcr hb hbN hJ
    CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp Hn Hk as %e %he0 Hperm Hp Hn
  try wp_auto
  rw [decide_eq_false (show e ≠ W64 0 from he0)]
  try wp_auto
  by_cases he4 : e = W64 4
  · rw [decide_eq_true he4]
    try wp_auto
    try rw [os.file_ty_eq]
    try rw [os.File_ty_eq]
    wp_for_post
    inext
    iapply IH $$ Hperm Hp Hn HΦ [$] [$] [$] [$] [$]
  rw [decide_eq_false (show e ≠ W64 4 from he4)]
  try wp_auto
  wp_apply os.modelErrno.wp_proof
  try wp_auto
  wp_apply os.modelPathError.wp_proofOk _ _ e he0 $$ Hsys as %pe #Hok
  try wp_auto
  wp_for_post
  iapply HΦ
  iframe Hp Hperm Hn
  isplitr
  · ipureintro; exact ⟨(fun h => by cases h), rfl⟩
  iapply (EtcdGrove.fmtErrorOkOrNil_of _) $$ Hok

end proof

end EtcdGrove
end Perennial
