/- Copy the saved snapshot for inspection. Seek measures the file itself,
even when io.Copy falls back after a partial kernel transfer. -/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup
public import Proof.go_etcd_io.etcd.client.v3.SnapshotRenameLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotTruncateLinked
public import Proof.os.File__Close

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode Fs backend backend.SnapshotPipe
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [backup.Assumptions] [go.BasicIntoValInj]
variable [ExtSemantics Fs.fsExt] [FsSemOk] [HasExt Fs.fsExt]

/-- The source remains available to Restore, including its checksum. The
private copy holds the image after removing exactly the 32-byte checksum. -/
theorem backup.copyImage.wp_proof (d b before : GoString) (R : Roots) (j i : Ino) (qd qc : Qp)
    (ht hc : NamesH) (m : OsMeta) (file : List w8)
    (hb : NameOk b) (hi : ht.cur !! b = some (.file i)) (hlen : m.synced.size = file.length)
    (hne : FsNoErr) (hdb : PathFits (child d b)) (hbefore : NameOk before)
    (D : Data) (T : Nat) (digest : List w8 → List w8) (him : RestoreInput D T digest file)
    (hfresh : hc.cur !! before = none) (hfit : PathFits (child d before)) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv ∗ osSharedInv R ∗ ⧖ T ∗
     osPathS R d (.own qd) j ∗ osCallPerm (callKey R d) qc ∗
     osNames j (.only [b]) (.own 1) ht ∗ osMeta i (.own 1) m.synced ∗
     osBytes i 0 (.own 1) (file.map durB) ∗ osNames j (.only [before]) (.own 1) hc }}
    (App (App (Val (@! backup.copyImage)) (Val #(child d b))) (Val #(child d before)))
  {{ (ok : Bool), RET #ok;
     osPathS R d (.own qd) j ∗ osCallPerm (callKey R d) qc ∗
     osNames j (.only [b]) (.own 1) ht ∗ osMeta i (.own 1) m.synced ∗
     osBytes i 0 (.own 1) (file.map durB) ∗
     ⌜ok = true⌝ ∗ ∃ (i' : Ino) (hc' : NamesH),
       ⌜hc'.cur !! before = some (.file i') ∧ PathFits (child d before)⌝ ∗
       osNames j (.only [before]) (.own 1) hc' ∗ bbolt.fileHoldsM i' D }} := by
  iintro %Φ ⟨#Hos, #Hi, #Hsi, HT, Hd, Hc, Hn, Hm, Hb, Hbefore⟩ HΦ
  iapply Fs.wp_osMeta_size _ _ rfl i _ m.synced $$ Hm
  iintro %hmax Hm
  have hmap : file.length - 32 ≤ bbolt.boltMaxMapSize := by
    rw [← hlen]
    exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hmax (by decide))
  wp_func_call
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply wp_reopen_snapshot d b R j i qd qc ht m file hb hi hlen hne.on hdb
    $$ [$Hos $Hi $Hsi $Hd $Hc $Hn $Hm $Hb] as %src ⟨Hd, Hc, Hn, Hm, Hb, %sf, %hf, Hsrc, Hso, Hsf⟩
  rw [show W64 2 ||| W64 64 = W64 66 by decide]
  wp_apply wp_openFreshImage d before R j (.own qd) qc hc hbefore hfresh hne hfit
    $$ [$Hos $Hi $Hsi $Hd $Hc $Hbefore]
    as %db %de ⟨Hd, Hc, %oc, Hout, %fd, %dest, %hopen, Hdb, Hdo, Hfd, Htr⟩
  obtain ⟨rfl, hfd, hino⟩ := hopen
  rcases oc with _ | ⟨x, t, i'⟩
  · simp only [crIno, hfresh] at hino; cases hino
  simp only [crIno] at hino
  subst i'
  isimp only [crOut] at Hout
  icases Hout with ⟨-, -, Hname⟩
  have he : (file.map durB).map Prod.fst = file := by simp [List.map_map, Function.comp_def]
  let df : OsFd := ⟨dest, true, true, none, none⟩
  try wp_auto
  wp_apply (him.wp_copySeekTruncate db fd (child d before) df src sf (child d b) (openFd i flRO)
    (.own 1) (.own 1) m.synced (file.map durB) rfl rfl hfd hf.1 (by rw [List.length_map, hlen]) he hne)
    $$ [Hdb Hfd Hdo Htr Hsrc Hsf Hso Hm Hb]
    as %nc %ec ⟨Hsrc, Hsf, Hm, Hb, %od, %o, Hso, %hcopy, Hseek⟩
  · iframe; iframe #
  obtain ⟨rfl, -, -⟩ := hcopy
  try wp_auto
  wp_apply Hseek as %n %es Hseeked
  iunfold seekImageResult at Hseeked
  icases Hseeked with ⟨%hseek, Hdo, Htrunc⟩
  obtain ⟨rfl, hn, hrem⟩ := hseek
  try wp_auto
  have hsize := him.hasImage
  rw [decide_eq_false (show ¬ sint.Z n ≤ sint.Z (W64 32) by rw [hn]; change ¬ (_ : Int) ≤ 32; omega)]
  try wp_auto
  simp only [decide_eq_true hrem]
  wp_auto
  iunfold truncateImageAt at Htrunc
  wp_apply Htrunc as %et ⟨Hdb, Hfd, -, %ht, Himg⟩
  subst et
  wp_apply os.File.Close.wp_proof db fd (child d before) df $$ [$Hi $Hdb $Hfd] as %e ⟨-, %he, -⟩
  · iapply lockToks_unlocked <;> rfl
  have heq := he.resolve_right (fun bad => bad hne)
  subst e
  try wp_auto
  wp_apply os.File.Close.wp_proof src sf (child d b) (openFd i flRO) $$ [$Hi $Hsrc $Hsf] as %ignored -
  · iapply lockToks_unlocked <;> rfl
  iapply HΦ
  iframe Hd Hc Hn Hm Hb
  isplitr
  · ipureintro; rfl
  iexists dest, _
  iframe Hname
  isplitr
  · ipureintro; exact ⟨GMap.lookup_insert _ _ _, hfit⟩
  iapply him.fileHoldsM dest hmap $$ [Himg $HT]
  iExactEq Himg; rfl

end Perennial.EtcdGrove.etcd_dist
