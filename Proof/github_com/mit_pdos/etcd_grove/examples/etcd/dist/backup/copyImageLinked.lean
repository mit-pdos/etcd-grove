/- Copy the saved snapshot for inspection. Seek measures the file itself,
even when io.Copy falls back after a partial kernel transfer. -/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup
public import Proof.go_etcd_io.etcd.client.v3.SnapshotRenameLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotTruncateLinked
public import Proof.os.OpenFileExclS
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

/-- The source remains available to Restore, including its checksum. Only
a successful check gives the caller the new name and its bbolt image. -/
theorem backup.copyImage.wp_proof (d b before : GoString) (R : Roots) (j i : Ino) (qd qc : Qp)
    (ht hc : NamesH) (m : OsMeta) (file : List w8)
    (hb : NameOk b) (hi : ht.cur !! b = some (.file i)) (hlen : m.synced.size = file.length)
    (hne : FsNoErr) (hdb : PathFits (child d b)) (hbefore : NameOk before)
    (D : Data) (T : Nat) (digest : List w8 → List w8) (him : RestoreInput D T digest file) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv ∗ osSharedInv R ∗ ⧖ T ∗
     osPathS R d (.own qd) j ∗ osCallPerm (callKey R d) qc ∗
     osNames j (.only [b]) (.own 1) ht ∗ osMeta i (.own 1) m.synced ∗
     osBytes i 0 (.own 1) (file.map durB) ∗ osNames j (.only [before]) (.own 1) hc }}
    (App (App (Val (@! backup.copyImage)) (Val #(child d b))) (Val #(child d before)))
  {{ (ok : Bool), RET #ok;
     osPathS R d (.own qd) j ∗ osCallPerm (callKey R d) qc ∗
     osNames j (.only [b]) (.own 1) ht ∗ osMeta i (.own 1) m.synced ∗
     osBytes i 0 (.own 1) (file.map durB) ∗
     (⌜ok = false⌝ ∨ (⌜ok = true⌝ ∗ ∃ (i' : Ino) (hc' : NamesH),
       ⌜hc'.cur !! before = some (.file i') ∧ PathFits (child d before)⌝ ∗
       osNames j (.only [before]) (.own 1) hc' ∗ bbolt.fileHoldsM i' D)) }} := by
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
  icases (osNames_join j _ _ _ hc (Qp.half_add_half 1)).2 $$ Hbefore with ⟨Hq, Hr⟩
  let Q := fun o => iprop(crOut (GF := GF) j (.only [before]) before hc (.own (1 : Qp).half) o ∗ crMeta o)
  ihave Hau := os.osAU_triv (osNames j (.only [before]) (.own (1 : Qp).half) hc) Q $$ Hr
  wp_apply os.OpenFile.wp_proofCreateExclS d before (W64 64 ||| W64 128 ||| W64 1) (W32 0o600)
    R j (.own qd) hc (1 : Qp).half (1 : Qp).half qc Q
    (by simp only [OpenExclOk, O_CREAT, O_EXCL, O_CLOEXEC]; decide) hbefore (Qp.half_add_half 1) (by decide)
    $$ [$Hos $Hi $Hsi $Hd $Hc $Hq $Hau] as %db %de ⟨Hd, Hc, %oc, HQ, Hout, -, Hr⟩
  icases Hr with (⟨%fd, %x, %s, %dest, %hopen, Hdb, Hdo, Hfd⟩ | ⟨%hbad, -⟩)
  · obtain ⟨rfl, hfd, rfl, hpath⟩ := hopen
    iunfold Q at HQ
    icases HQ with ⟨HQ, Hnew⟩
    ihave Hout := os.crOut_join j before hc _ $$ [$HQ $Hout]
    isimp only [crOut] at Hout
    icases Hout with ⟨-, -, Hname⟩
    isimp only [crMeta] at Hnew
    ihave Htr := trFile_new dest True $$ Hnew
    have he : (file.map durB).map Prod.fst = file := by simp [List.map_map, Function.comp_def]
    let df := openFd dest (W64 64 ||| W64 128 ||| W64 1 ||| W64 0x80000)
    try wp_auto
    wp_apply (wp_copyImage db fd (child d before) df src sf (child d b) (openFd i flRO)
      (.own 1) (.own 1) m.synced (file.map durB) rfl rfl hfd hf.1 (by rw [List.length_map, hlen]) he)
      $$ [Hdb Hfd Hdo Htr Hsrc Hsf Hso Hm Hb]
      as %nc %ec ⟨Hdb, Hfd, Hsrc, Hsf, Hm, Hb, %od, %o, Hdo, Hso, Hr⟩
    · iframe; iframe #
    icases Hr with (⟨%herr, -⟩ | ⟨%hcopy, Himg⟩)
    · cases ec
      case nil => exact absurd rfl herr
      try wp_auto
      wp_apply os.File.Close.wp_proof db fd (child d before) df $$ [$Hi $Hdb $Hfd] as %e -
      · iapply lockToks_unlocked <;> rfl
      try wp_auto
      wp_apply os.File.Close.wp_proof src sf (child d b) (openFd i flRO) $$ [$Hi $Hsrc $Hsf] as %ignored -
      · iapply lockToks_unlocked <;> rfl
      iapply HΦ
      iframe Hd Hc Hn Hm Hb
      ileft
      ipureintro; rfl
    obtain ⟨rfl, -, -⟩ := hcopy
    try wp_auto
    wp_apply (him.wp_seekEnd db fd (child d before) df od hfd) $$ [$Hi $Hdb $Hdo $Hfd $Himg]
      as %n %es ⟨Hdb, Hfd, Himg, Hr⟩
    icases Hr with (⟨%herr, -, -⟩ | ⟨%hseek, -⟩)
    · cases es
      case nil => exact absurd rfl herr
      try wp_auto
      wp_apply os.File.Close.wp_proof db fd (child d before) df $$ [$Hi $Hdb $Hfd] as %e -
      · iapply lockToks_unlocked <;> rfl
      try wp_auto
      wp_apply os.File.Close.wp_proof src sf (child d b) (openFd i flRO) $$ [$Hi $Hsrc $Hsf] as %ignored -
      · iapply lockToks_unlocked <;> rfl
      iapply HΦ
      iframe Hd Hc Hn Hm Hb
      ileft
      ipureintro; rfl
    obtain ⟨rfl, hn, -⟩ := hseek
    try wp_auto
    wp_if_destruct
    · try wp_auto
      wp_apply os.File.Close.wp_proof db fd (child d before) df $$ [$Hi $Hdb $Hfd] as %e -
      · iapply lockToks_unlocked <;> rfl
      try wp_auto
      wp_apply os.File.Close.wp_proof src sf (child d b) (openFd i flRO) $$ [$Hi $Hsrc $Hsf] as %ignored -
      · iapply lockToks_unlocked <;> rfl
      iapply HΦ
      iframe Hd Hc Hn Hm Hb
      ileft
      ipureintro; rfl
    have hrem := him.hasChecksum_srem n hn
    simp only [decide_eq_true hrem]
    wp_auto
    wp_apply (him.wp_truncate db fd (child d before) (.own 1) n (.own 1) df hfd rfl hn)
      $$ [$Hi $Hdb $Hfd $Himg] as %et ⟨Hdb, Hfd, -, Htr⟩
    wp_apply os.File.Close.wp_proof db fd (child d before) df $$ [$Hi $Hdb $Hfd] as %e ⟨-, %he, -⟩
    · iapply lockToks_unlocked <;> rfl
    have heq := he.resolve_right (fun bad => bad hne)
    subst e
    icases Htr with (%herr | ⟨%ht, Himg⟩)
    · cases et
      case nil => exact absurd rfl herr
      try wp_auto
      wp_apply os.File.Close.wp_proof src sf (child d b) (openFd i flRO) $$ [$Hi $Hsrc $Hsf] as %ignored -
      · iapply lockToks_unlocked <;> rfl
      iapply HΦ
      iframe Hd Hc Hn Hm Hb
      ileft
      ipureintro; rfl
    subst et
    try wp_auto
    wp_apply os.File.Close.wp_proof src sf (child d b) (openFd i flRO) $$ [$Hi $Hsrc $Hsf] as %ignored -
    · iapply lockToks_unlocked <;> rfl
    iapply HΦ
    iframe Hd Hc Hn Hm Hb
    iright
    isplitr
    · ipureintro; rfl
    iexists dest, _
    iframe Hname
    isplitr
    · ipureintro; exact ⟨GMap.lookup_insert _ _ _, hpath⟩
    iapply him.fileHoldsM dest hmap $$ [Himg $HT]
    iExactEq Himg; rfl
  · cases de
    case nil => exact absurd rfl hbad.1
    try wp_auto
    wp_apply os.File.Close.wp_proof src sf (child d b) (openFd i flRO) $$ [$Hi $Hsrc $Hsf] as %ignored -
    · iapply lockToks_unlocked <;> rfl
    iapply HΦ
    iframe Hd Hc Hn Hm Hb
    ileft
    ipureintro; rfl

end Perennial.EtcdGrove.etcd_dist
