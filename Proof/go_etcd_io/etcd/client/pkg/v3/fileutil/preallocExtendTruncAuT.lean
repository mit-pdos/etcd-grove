/-
`preallocExtendTrunc.specAuT` (`Spec/go_etcd_io/etcd/client/pkg/v3/fileutil/preallocExtendTruncAuT.lean`): the proof of
`preallocExtendTrunc.specAu` (`preallocExtendTruncAu.lean`) with the errors' trees (`Seek.wp_endOffT`, `Truncate.specAuT`).
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.preallocExtendTruncAuT
public import Proof.os.OffT
public import Spec.os.File__TruncateAuT

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

theorem go_etcd_io.etcd.client.pkg.v3.fileutil.preallocExtendTrunc.wp_proofAuT
    (wp_Truncate : os.File.Truncate.specAuT (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.client.pkg.v3.fileutil.preallocExtendTrunc.specAuT (GF := GF) (hG := hG) := by
  intro f fd name dqf dq d m o sz K P hfd hwr hmaps ho0 ho1 hsz0 hsz1 hle hP
  wp_start as ⟨#Hinv, Hf, Ho, Hfd, Hm, HK, #Hsup⟩
  wp_auto
  wp_apply os.File.Seek.wp_cur f fd name dqf o hfd ho0 ho1 $$ [Hf Ho] as ⟨Hf, Ho⟩
  · iframe
  have hszN : (sz.toNat : Int) = sz.toInt := by
    have := BitVec.toInt_eq_toNat_cond sz; split at this <;> omega
  have hmsz : m.size ≤ 0xffffffff000 := by omega
  wp_apply os.File.Seek.wp_endOffT f fd name dqf o sz dq (DFrac.own (1 : Qp).half) d m hfd hmsz hsz0
    hsz1 $$ [Hf Ho Hfd Hm] as %n %err ⟨Hf, Hfd, Hm, Hr⟩
  · iframe; iexact Hinv
  icases Hr with (⟨%hn, Ho⟩ | ⟨%herr, Ho, #Hk⟩)
  rotate_left
  · cases err with
    | nil => exact absurd rfl herr
    | ok ie =>
    wp_auto
    iapply HΦ
    iframe Hf Ho Hfd HK
    iexists m.size
    iframe Hk
    isplitr
    · ipureintro; exact ⟨Nat.le_refl _, hle, fun h => by cases h⟩
    iapply preGrownH_same _ _ _ (fun h => absurd h.1 herr) $$ Hm
  obtain ⟨rfl, hfit, rfl⟩ := hn
  wp_auto
  wp_apply os.File.Seek.wp_start f fd name dqf _ o hfd ho0 ho1 $$ [Hf Ho] as ⟨Hf, Ho⟩
  · iframe
  have hn : sint.Z (W64 (m.size : Int) + sz) = m.size + sz.toInt := by
    have : sz.toInt ≤ 0xffffffff000 := hsz1
    word
  rw [decide_eq_false (show ¬ sint.Z (W64 (m.size : Int) + sz) < sint.Z sz by
    rw [hn, show sint.Z sz = sz.toInt from rfl]; omega)]
  wp_auto
  ihave Hb0 : osBytes (GF := GF) d.ino (min m.size sz.toNat) (DFrac.own (1 : Qp).half) [] $$ []
  · unfold osBytes; iapply (bytesG_nil _ _ _ _).2; iempintro
  wp_apply wp_Truncate f fd name dqf sz dq d m [] K P hfd hwr hsz0 hmaps (by simp; omega)
      (hP m (Nat.le_refl _) hle) (fun m' h h' => hP m' (by omega) (by omega))
    $$ [Hf Hfd Hm Hb0 HK] as %err ⟨Hf, Hfd, HK, Hr, -, #Hk⟩
  · iframe; iframe Hinv; iexact Hsup
  iapply HΦ
  iframe Hf Ho Hfd HK
  icases Hr with (⟨%he, %zs, Hd⟩ | ⟨%he, (⟨%zs, Hd⟩ | ⟨%xs', -, Hd⟩)⟩)
  · iexists sz.toNat
    iframe Hk
    isplitr
    · ipureintro; exact ⟨hle, Nat.le_refl _, fun _ => rfl⟩
    iapply ftDoneH_preGrownH _ _ _ _ _ (fun h => h.2) $$ Hd
  · iexists sz.toNat
    iframe Hk
    isplitr
    · ipureintro; exact ⟨hle, Nat.le_refl _, fun _ => rfl⟩
    iapply ftDoneH_preGrownH _ _ _ _ _ (fun h => h.2) $$ Hd
  · iexists m.size
    iframe Hk
    isplitr
    · ipureintro; exact ⟨Nat.le_refl _, hle, fun h => absurd h he.1⟩
    unfold os.ftUndoneH preGrownH
    icases Hd with ⟨⟨%tc, %rz, %htc, Hm⟩, -⟩
    iexists _
    iframe Hm
    isplitr
    · ipureintro
      exact ⟨announce_size' m (min m.size sz.toNat) (rsHi true m.size sz.toNat) sz.toNat,
        announce_maps' m (min m.size sz.toNat) (rsHi true m.size sz.toNat) sz.toNat,
        Nat.le_of_eq (announce_cz' m (min m.size sz.toNat) (rsHi true m.size sz.toNat) sz.toNat).symm,
        growMeta_announce m (min m.size sz.toNat) (rsHi true m.size sz.toNat) sz.toNat,
        PcKeep.of_tc (tr := true) (announce_size' m (min m.size sz.toNat) (rsHi true m.size sz.toNat) sz.toNat)
          rfl htc.1, by simp only [OsMeta.withTc_lo, OsMeta.announce]; omega, fun h => absurd h.1 he.1⟩
    rw [Nat.sub_self]
    iapply osZerosA_nil

end proof

end EtcdGrove
end Perennial
