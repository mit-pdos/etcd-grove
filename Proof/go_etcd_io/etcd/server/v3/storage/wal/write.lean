/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/write.lean`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.write
public import Spec.go_etcd_io.etcd.pkg.v3.ioutil.PageWriter__Write
public import Perennial.Spec.time.Duration__Seconds
public import Perennial.Spec.time.Now
public import Perennial.Spec.time.Since
public import Perennial.Proof.encoding.binary.Results

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open WalEnc WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

theorem go_etcd_io.etcd.server.v3.storage.wal.write.wp_proofNE
    (wp_PWrite : go_etcd_io.etcd.pkg.v3.ioutil.PageWriter.Write.specNE (GF := GF) (hG := hG))
    (wp_Put : encoding.binary.littleEndian.PutUint64.spec (GF := GF) (hG := hG))
    (wp_Now : time.Now.spec (GF := GF) (hG := hG))
    (wp_Since : time.Since.spec (GF := GF) (hG := hG))
    (wp_Seconds : time.Duration.Seconds.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.write.specNE (GF := GF) (hG := hG) := by
  intro pw wi W B ok out pend u us d ds dq lenField hus hds hpc hok
  iintro #Hw
  wp_start as ⟨#Henv, Hpw, Hout, Hu, Hd⟩
  imod machineClockLb_min with #Hmclk
  iunfold encEnv at Henv
  icases Henv with ⟨#Hproto, #Hbin, #Hsync, #Htime, #Hmet⟩
  ihave #Hbinit := encoding.binary.isInit_access $$ Hbin
  icases Hbinit with ⟨#Hle, -⟩
  iunfold wal.metricsInit at Hmet
  icases Hmet with ⟨-, ⟨%hs, #Hhs, #Hhspec⟩, ⟨%g, #Hg, #Hgspec⟩⟩
  wp_auto
  wp_apply (wp_Put _ u us [] lenField hus) $$ [Hu] as Hu
  · rw [List.append_nil]; iexact Hu
  rw [List.append_nil]
  wp_apply (wp_Now _) $$ [$Hmclk] as %t -
  have h8 : (u64Le lenField).length < 2 ^ 62 := by rw [u64Le_length]; decide
  wp_apply (wp_PWrite pw wi W B ok out pend u (u64Le lenField) (DFrac.own 1) h8 hpc
    (hpc _ _ ⟨ds, rfl⟩ hok)) $$ [Hw] [Hpw Hout Hu]
    as %n %err ⟨%pend1, Hpw, Hu, Hres⟩
  · iexact Hw
  · iframe
  iunfold wal.gaugeAddSpec at Hgspec
  icases Hgspec with ⟨#Hgspec, -⟩
  iunfold wal.histSpec at Hhspec
  icases Hhspec with ⟨#Hhspec, -⟩
  wp_apply Hgspec
  icases Hres with (⟨%ys, ⟨%Herr, %hr1, -⟩, Hout⟩ | ⟨%a, %b, ⟨%Herr, %hp1, %hab⟩, #Hrd, Hbad⟩)
  rotate_left
  · -- the length word's write failed
    rcases err with ei | _
    rotate_left
    · exact absurd rfl Herr
    wp_auto
    iapply HΦ
    iexists pend1
    iframe Hpw Hu Hd
    iright
    iexists a, b
    iframe Hrd Hbad
    ipureintro
    exact ⟨fun h => (nomatch h), hp1, hab.trans (List.prefix_append _ _)⟩
  subst Herr
  wp_auto
  wp_apply (wp_PWrite pw wi W B ok (out ++ ys) pend1 d ds dq hds hpc (by
    rw [show out ++ ys ++ pend1 ++ ds = out ++ (ys ++ pend1) ++ ds by simp only [List.append_assoc],
      hr1, ← List.append_assoc out pend (u64Le lenField)]
    exact hok)) $$ [Hw] [Hpw Hout Hd]
    as %n2 %err2 ⟨%pend2, Hpw, Hd, Hres2⟩
  · iexact Hw
  · iframe
  wp_apply (wp_Since _) $$ [$Hmclk] as %dur -
  haveI : go.NotInterface go.int64 := ⟨by unfold go.int64; trivial⟩
  try wp_auto
  wp_apply wp_Seconds as %fl -
  try wp_auto
  wp_apply Hhspec
  try wp_auto
  wp_apply Hgspec
  try wp_auto
  iapply HΦ
  iexists pend2
  iframe Hpw Hu Hd
  icases Hres2 with (⟨%ys2, ⟨%Herr2, %hr2, -⟩, Hout⟩ | ⟨%a, %b, ⟨%Herr2, %hp2, %hab⟩, #Hrd, Hbad⟩)
  · ileft
    iexists ys ++ ys2
    rw [← List.append_assoc]
    iframe Hout
    ipureintro
    refine ⟨Herr2, ?_⟩
    rw [List.append_assoc, hr2, ← List.append_assoc, hr1, List.append_assoc]
  · iright
    iexists ys ++ a, b
    rw [← List.append_assoc]
    iframe Hrd Hbad
    ipureintro
    refine ⟨fun h => Herr2 h, hp2, ?_⟩
    have : ys ++ (a ++ b) <+: (ys ++ pend1) ++ ds := by
      rw [List.append_assoc]; exact (List.prefix_append_right_inj _).2 hab
    rw [hr1] at this
    simpa only [List.append_assoc] using this

/-- `write.spec`: `specNE`'s instance (`io.writerStreamP_NE`). -/
theorem go_etcd_io.etcd.server.v3.storage.wal.write.wp_proof
    (wp_PWrite : go_etcd_io.etcd.pkg.v3.ioutil.PageWriter.Write.specNE (GF := GF) (hG := hG))
    (wp_Put : encoding.binary.littleEndian.PutUint64.spec (GF := GF) (hG := hG))
    (wp_Now : time.Now.spec (GF := GF) (hG := hG))
    (wp_Since : time.Since.spec (GF := GF) (hG := hG))
    (wp_Seconds : time.Duration.Seconds.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.write.spec (GF := GF) (hG := hG) := by
  intro pw wi W B ok out pend u us d ds dq lenField hus hds hpc hok
  iintro #Hw
  iapply (go_etcd_io.etcd.server.v3.storage.wal.write.wp_proofNE wp_PWrite wp_Put wp_Now wp_Since
    wp_Seconds pw wi W B ok out pend u us d ds dq lenField hus hds hpc hok)
  iapply io.writerStreamP_NE
  iexact Hw

end proof

end EtcdGrove
end Perennial
