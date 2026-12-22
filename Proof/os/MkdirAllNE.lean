/- Lean-first (no Rocq counterpart).

The proof of `Spec/os/MkdirAllNE.lean`: `Proof/os/MkdirAll.lean`'s `wp_proofS` where the file system
cannot fail: `MkdirAll(d)` of the existing parent returns `nil` (`os.MkdirAll.wp_proofDirNE`), and `Mkdir`
answers `nil` (`os.Mkdir.specSncW`'s witness), so neither error arm is reached.
-/
module

public import Spec.os.MkdirAllNE
public import Spec.os.MkdirW
public import Proof.os.MkdirAllNEParts
public import GooseLang.Ext.Fs.NoErrSpecsOpenDir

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

theorem os.MkdirAll.wp_proofSNE (wp_Mkdir : os.Mkdir.specSncW (GF := GF) (hG := hG)) :
    os.MkdirAll.specSNE (GF := GF) (hG := hG) := by
  intro d b perm R j qd h q r Q hb hn hq hmo hNE hfit
  have hbN : (NameSet.only [b]).Mem b := by simp [NameSet.Mem]
  have hneC : FsNoErrAt (child d b) := ⟨hNE.on, hfit⟩
  have hneD : FsNoErrAt d := ⟨hNE.on, pathFits_of_child hfit⟩
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm, Hn, Hau⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  icases osPathS_pathIn_keep R d _ j $$ Hp with ⟨%hpd, Hp⟩
  iunfold osPathS at Hp
  icases Hp with ⟨%r0, %j0, %cs, %hp, Hs⟩
  obtain ⟨hR, hm, hcs, rfl⟩ := hp
  have hkr : callKey R (joinPath r0 cs) = callKey R r0 := callKey_joinPath hR hm cs
  rw [hkr]
  try wp_auto
  try rw [show (go!"os.Stat" : GoString) = os.Stat from rfl]
  ihave Hp := (os.osPathS_joinPath R r0 j0 cs _ j hR hm hcs).2 $$ Hs
  wp_apply os.Stat.wp_proofAbsentS (joinPath r0 cs) b R j (.only [b]) _ (DFrac.own q) h 1 hb hbN hn
    $$ [Hp Hn Hperm] as %fi %err ⟨Hp, Hn, Hperm, %herr⟩
  · (try rw [hkr]); iframe; iframe #
  (try rw [hkr])
  cases err with
  | nil => exact absurd rfl herr
  | ok ie =>
  try wp_auto
  have hrne : 0 < r0.length := by
    obtain ⟨rc, hne, -, hrf⟩ := (hR.2.2 (r0, j0) hm).1
    rcases rc with _ | ⟨x, rc⟩
    · exact absurd rfl hne
    · simp only at hrf; rw [hrf]; simp [joinPath]
  have hplen : 0 < (joinPath r0 cs).length := by
    simp only [joinPath, List.length_append]; omega
  have hPne : (child (joinPath r0 cs) b) ≠ [] := by simp [child]
  have hpl := os.parentModel_length _ hPne
  rw [os.parentModel_child _ b hb] at hpl
  mkdirall_parent (child (joinPath r0 cs) b) (
    rw [os.parentModel_child _ b hb]
    try wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    try wp_auto
    wp_apply filepathlite.VolumeName.wp_proofLex
    try wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    try wp_auto
    have hpb : (joinPath r0 cs).length < 2 ^ 63 := by omega
    rw [decide_eq_true (show sint.Z (W64 (([] : GoString).length : Int)) <
        sint.Z (W64 ((joinPath r0 cs).length : Int)) by simp only [List.length_nil]; word)]
    try wp_auto
    wp_apply os.MkdirAll.wp_proofDirNE (joinPath r0 cs) perm R j _ 1 hneD $$ [Hp Hperm] as ⟨Hp, Hperm⟩
    · rw [hkr]; iframe; iframe #
    rw [hkr]
    try wp_auto
    try rw [show (go!"os.Mkdir" : GoString) = os.Mkdir from rfl]
    wp_apply wp_Mkdir (joinPath r0 cs) b perm R j (.only [b]) (DFrac.own qd) h q r Q hb hbN hn hq
      hmo $$ [Hp Hperm Hn Hau] as %e ⟨#Hfe, Hp, Hperm, %hw, %o, %ho, HQ, Hout⟩
    · (try rw [hkr]); iframe; iframe #
    (try rw [hkr])
    have he : e = interface.nil := hw hneC
    subst he
    try wp_auto
    iapply HΦ
    iframe
    ipureintro; exact ho rfl)

end proof

end EtcdGrove
end Perennial
