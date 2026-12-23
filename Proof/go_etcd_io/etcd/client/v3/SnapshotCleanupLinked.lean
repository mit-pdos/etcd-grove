/- Deferred cleanup of a partial snapshot after a failed save. -/
module

public import Proof.go_etcd_io.etcd.client.v3.SnapshotRenameLinked
public import Proof.os.RemoveAllSubNE

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [os.Assumptions] [go.BasicIntoValInj]

/-- The first unlink succeeds on the partial file. Only the name claim is
needed, independently of the bytes written or the inode's sync state. -/
theorem wp_cleanup_part_file_ok (d b : GoString) (R : Roots) (j i : Ino) (qd qc : Qp)
    (hs : NamesH) (hb : NameOk b) (hsrc : hs.cur !! (b ++ go!".part") = some (.file i))
    (hne : FsNoErrOn (· = child d b ++ go!".part")) (hpart : PathFits (child d b ++ go!".part")) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗
     osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
     osNames j (.only [b ++ go!".part"]) (DFrac.own 1) hs }}
    (App (Val (@! _root_.Perennial.os.RemoveAll)) (Val #(child d b ++ go!".part")))
  {{ RET #interface.nil; osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
     ∃ hs', osNames j (.only [b ++ go!".part"]) (DFrac.own 1) hs' ∗
       ⌜hs'.cur !! (b ++ go!".part") = none⌝ }} := by
  rw [part_path] at hpart hne ⊢
  have hbs := part_name_ok b hb
  generalize b ++ go!".part" = c at hsrc hbs hne hpart ⊢
  have hat : FsNoErrAt (child d c) := ⟨hne, hpart⟩
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm, Hn⟩
  icases os.osPathS_facts R d _ j c hbs $$ Hp with %hpf
  obtain ⟨_, hp⟩ := hpf
  try wp_auto
  try rw [decide_eq_false (show child d c ≠ [] by simp [child])]
  try wp_auto
  wp_apply os.endsWithDot.wp_proofChild d c hbs
  imod osLogLb_0 with #Hlb
  icases (os.osCallPerm_halves _ qc).2 $$ Hperm with ⟨Hg, Hperm⟩
  icases osCallPerm_child R d c _ _ _ $$ Hp Hg with ⟨Hp, Hg⟩
  try wp_auto
  wp_stub os.fsWithCall.impl
  wp_apply +noauto wp_osCallBeginGuardS R _ qc.half 0 CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hg Hlb as %t %sg %- Hg #Hlsg
  try wp_auto
  wp_apply os.model.wp_unlinkLoop_fileNE d c R j i (DFrac.own qd) hs qc.half hbs hsrc hat
    $$ [Hp Hn Hperm] as ⟨Hp, Hperm, %hs', Hn, %hlo⟩
  · iframe; iframe #
  try rw [decide_eq_true (rfl : W64 0 = W64 0)]
  try wp_auto
  wp_apply wp_osLstatDirGuardS R (child d c) t sg qc.half hp CoPset.subseteq_top
    CoPset.subseteq_top $$ Hos Hsi Hg as %isDir %e5 %- Hg
  icases osCallPerm_unchild R d c _ _ _ $$ Hp Hg with ⟨Hp, Hg⟩
  iapply HΦ
  iframe Hp
  isplitl [Hperm Hg]
  · iapply (os.osCallPerm_halves _ qc).1; iframe
  iexists hs'
  iframe Hn
  ipureintro; exact hlo.2

end Perennial.EtcdGrove.backend.SnapshotPipe
