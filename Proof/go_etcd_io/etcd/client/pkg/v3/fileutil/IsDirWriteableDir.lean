/-
The proof of `Spec/go_etcd_io/etcd/client/pkg/v3/fileutil/IsDirWriteableDir.lean`, over `filepath.Join`/`Abs` and
`os.WriteFile.specDirN`: `IsDirWriteable.lean`'s proof up to the write, whose error is returned. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteableDir
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PipeLemmas
public import Spec.path.filepath.Join
public import Spec.path.filepath.Abs
public import Spec.os.WriteFileDirN
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteableLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [os_sem : os.Assumptions]

theorem go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.wp_proofDir
    (wp_Join : filepath.Join.spec (GF := GF) (hG := hG))
    (wp_Abs : filepath.Abs.spec (GF := GF) (hG := hG))
    (wp_WriteFileD : os.WriteFile.specDirN (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.specDir (GF := GF) (hG := hG) := by
  intro dir R J J' dq N dqn qc hJ hlen hN hd
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm, Hn⟩
  ihave #Hospkg : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  icases osPathS_cleanAbs_keep R dir dq J $$ Hp with ⟨Hp, %hclean⟩
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoString) [dir, go!".touch"]
  isplitr
  · ipureintro; rfl
  iintro %jsl ⟨Hjsl, -⟩
  (try wp_auto)
  wp_apply wp_Join _ [dir, go!".touch"] _ (by simp [_root_.Perennial.strings.joinMax]; omega) $$ [$Hjsl] as %pth ⟨%hpth, -⟩
  rw [join_child hclean touch_nameOk] at hpth
  subst hpth
  (try wp_auto)
  wp_apply wp_Abs (child dir go!".touch") (child_head hclean)
  rw [abs_child hclean touch_nameOk]
  (try wp_auto)
  wp_apply wp_string_to_bytes ([] : GoString) as %sl ⟨Hsl, -⟩
  (try wp_auto)
  wp_apply wp_WriteFileD dir go!".touch" sl (DFrac.own 1) _ (W32 384) R J J' N dq dqn hJ qc touch_nameOk hN hd
      (by decide) $$ [Hp Hperm Hn Hsl] as %err ⟨%herr, #Hfe, Hp, Hperm, Hn, -⟩
  · iframe; iframe #
  cases err with
  | nil => exact absurd rfl herr
  | ok e =>
    (try wp_auto)
    iapply HΦ
    iframe Hp Hperm Hn
    isplitr
    · ipureintro; exact herr
    iexact Hfe

end proof

end EtcdGrove
end Perennial
