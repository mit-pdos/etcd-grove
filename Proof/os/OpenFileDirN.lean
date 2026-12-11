/-
The proof of `Spec/os/OpenFileDirN.lean`: `os.OpenFile`'s loop (`IgnoringEINTR`), each attempt a `CallBegin` and the
`Open` step, which on a name holding a directory with `O_CREAT` only fails with no effect (`Fs.wp_osOpenCreateSN_dir`);
an `EINTR` retries, any other errno is returned as a `*PathError` (`os.wp_modelPathError_ok`). As the directory arm of
`os.OpenFile.wp_snapTouch` (`SnapDirTouch.lean`), with the claim held by the caller. Lean-first.
-/
module

public import Spec.os.OpenFileDirN
public import Proof.os.OpenCreateDirN
public import Proof.os.OpenFileTruncLemmas
public import Proof.os.ErrorOk
public import Proof.os.IgnoringEINTR
public import Proof.os.ForLoeb
public import Proof.os.SharedExt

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

theorem os.OpenFile.wp_proofCreateDirN : os.OpenFile.specCreateDirN (GF := GF) (hG := hG) := by
  intro d b flag perm R j J N dq dqn h qc hfl hcr hpm hb hN hJ
  generalize hfl' : flag ||| W64 0x80000 = fl at hfl hcr ⊢
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm, Hn⟩
  wp_create_perm (os.CreatePermOk_of_perm _ hpm)
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  imod osLogLb_0 with #Hlb
  wp_for_bind
  iloeb as IH generalizing Hperm Hp Hn HΦ
  wp_for_step
  icases osCallPerm_child R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_open_stub
  wp_apply wp_osCallBeginS R _ qc 0 CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  try rw [os.file_ty_eq]
  try rw [os.File_ty_eq]
  try rw [show flag ||| W64 524288 = fl from hfl']
  (try wp_auto)
  wp_apply wp_osOpenCreateSN_dir R d b j J N dq dqn h t s0 qc fl hfl hcr hb hN (.inl hJ)
    CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp Hn Hk
    as %e %he0 Hperm Hp Hn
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
  wp_apply os.wp_modelErrno
  try wp_auto
  wp_apply os.wp_modelPathError_ok _ _ e he0 $$ Hsys as %pe #Hok
  try wp_auto
  wp_for_post
  iapply HΦ
  iframe Hp Hperm Hn
  isplitr
  · ipureintro; exact ⟨(fun h => by cases h), rfl⟩
  iexact Hok

end proof

end EtcdGrove
end Perennial
