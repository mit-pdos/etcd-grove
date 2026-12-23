/- Both default restore paths use filepath.Join(root, "member", name). -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PipeLemmas

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open Iris Iris.BI Iris.ProofMode Fs

private theorem joinMember (root b : GoString) (hc : filepath.CleanAbs root) (hb : NameOk b) :
    path.joinModel [root, go!"member", b] = child (child root go!"member") b := by
  have hm := WalFs.cleanSeg_of_nameOk (by decide : NameOk go!"member")
  have hc' := filepath.cleanAbs_append _ _ (filepath.cleanAbs_append _ _ hc hm)
    (WalFs.cleanSeg_of_nameOk hb)
  have hr : root.length > 0 := by
    obtain ⟨segs, hne, hp, rfl⟩ := hc
    have := path.segsPath_length_two segs hne hp
    omega
  have hne : root ≠ [] := List.ne_nil_of_length_pos hr
  have hsum : ([root, go!"member", b].map List.length).sum ≠ 0 := by simp
  unfold path.joinModel
  rw [ite_eq_right hsum]
  have hbuf : path.joinBuf [root, go!"member", b] [] =
      root ++ [path.slash] ++ go!"member" ++ [path.slash] ++ b := by
    simp [path.joinBuf, hne, hr]
  rw [hbuf, filepath.cleanModel_cleanAbs _ hc']
  simp [child]
  rfl

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go.BasicIntoValInj] [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

theorem wp_joinMember (root b : GoString) (hc : filepath.CleanAbs root) (hb : NameOk b)
    (hlen : (child (child root go!"member") b).length < 2 ^ 60) (sl : GoSlice) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.path.filepath ∗ sl ↦* [root, go!"member", b] }}
      (App (Val (@! _root_.Perennial.path.filepath.Join)) (Val #sl))
    {{ RET #(child (child root go!"member") b); True }} := by
  iintro %Φ ⟨#Hpkg, Hsl⟩ HΦ
  wp_apply walfs.filepath.wp_Join sl [root, go!"member", b] (DFrac.own 1)
    (by simp [child] at hlen; simp [_root_.Perennial.strings.joinMax]; omega)
    $$ [$Hsl] as %p ⟨%hp, -⟩
  rw [joinMember root b hc hb] at hp
  subst p
  iapply HΦ
  ipureintro; trivial

end Perennial.EtcdGrove.restore
