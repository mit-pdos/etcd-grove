/- The first pipeline temporary on the offline restore path. The newly
created directory supplies a full, absent name. It need not belong to a
running server's WAL invariant. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreatePre
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PipeLemmas

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalEnc

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- Take the first pipeline name out of the remainder after splitting
off the initial WAL segment. Keep the rest of the directory separate. -/
theorem splitTmpOffline (R : Roots) (J : Ino) (w0 : GoString) (hJ : NamesH)
    (hJe : hJ.cur = ∅) (hw0 : walNameP w0 = true) :
    let N := (NameSet.except []).diff [w0]
    osSharedInv (GF := GF) R -∗ osNames J N (DFrac.own 1) (hJ.restrict J N) ={⊤}=∗
      osNames J (N.diff [pipeTmp 0]) (DFrac.own 1) ((hJ.restrict J N).restrict J (N.diff [pipeTmp 0])) ∗
      ∃ h : NamesH, osNames J (.only [pipeTmp 0]) (DFrac.own 1) h ∗ ⌜h.cur !! pipeTmp 0 = none⌝ := by
  let N := (NameSet.except []).diff [w0]
  have hn : N.Mem (pipeTmp 0) :=
    (NameSet.mem_diff _ _ _).2 ⟨by simp [NameSet.Mem], by
      rw [List.mem_singleton]
      exact walTmps_ne_wal hw0 (pipeTmp_mem 0)⟩
  have ht : (N.inter [pipeTmp 0]).Mem (pipeTmp 0) := (NameSet.mem_inter _ _ _).2 ⟨hn, by simp⟩
  have hs : ∀ b, (N.inter [pipeTmp 0]).Mem b ↔ (NameSet.only [pipeTmp 0]).Mem b := by
    intro b
    rw [NameSet.mem_inter]
    exact ⟨And.right, fun h => ⟨by rw [List.mem_singleton.mp h]; exact hn, h⟩⟩
  iintro #Hsi Hn
  imod osNames_split R J N [pipeTmp 0] _ CoPset.subseteq_top $$ Hsi Hn with ⟨Ht, Hd⟩
  imod osNames_rekey R J _ (.only [pipeTmp 0]) _ hs CoPset.subseteq_top $$ Hsi Ht with Ht
  imodintro
  iframe Hd
  iexists _
  iframe Ht
  ipureintro
  change restrictN (N.inter [pipeTmp 0]) (restrictN N hJ.cur) !! pipeTmp 0 = none
  rw [restrictN_lookup _ _ _ ht, restrictN_lookup _ _ _ hn, hJe, GMap.lookup_empty]

variable [go.BasicIntoValInj] [go.Semantics]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- A fresh pipeline file opened with truncation and locked. The two
halves of the name claim rejoin after the atomic open. -/
theorem wp_createTmpOffline
    (R : Roots) (dir : GoString) (dq : DFrac) (j : Ino) (b : GoString) (h : NamesH) (qc : Qp)
    (hb : NameOk b) (hcur : h.cur !! b = none) (hfs : FsNoErr) (hpf : PathFits (child dir b)) :
    {{ osInv (GF := GF) ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
        osSharedInv R ∗ osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗
        osNames j (.only [b]) (DFrac.own 1) h }}
      (App (App (Val #(functions go_etcd_io.etcd.server.v3.storage.wal.createNewWALFile
          [go.GoType.PointerType go_etcd_io.etcd.client.pkg.v3.fileutil.LockedFile.ty]))
          (Val #(child dir b))) (Val #true))
    {{ (lf : Loc), RET (PairV #lf #interface.nil);
        osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗
        ∃ (f : Loc) (fd : w64) (i : Ino) (h' : NamesH) (lo lk : Option Bool),
          fileutil.lockedFile lf f ∗ os.ownFile f fd (child dir b) (DFrac.own 1) ∗
          os.ownOff f (W64 0) ∗ osFd fd (DFrac.own 1) ⟨i, false, true, lo, lk⟩ ∗
          fdLocks fd ⟨i, false, true, lo, lk⟩ ∗ trFile i True ∗
          osNames j (.only [b]) (DFrac.own 1) h' ∗ ⌜0 ≤ fd.toInt ∧ h'.cur !! b = some (.file i)⌝ }} := by
  iintro %Φ ⟨#Hos, #Hpkg, #Hsi, Hp, Hperm, Hn⟩ HΦ
  obtain ⟨hfl, hcr, htr⟩ := walOpenFlag_ok
  let A : Option (Nat × Nat × Ino) → Bool → IProp GF := fun o ok =>
    iprop(osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗
      crOut j (.only [b]) b h (DFrac.own 1) o ∗
      crTr (ok = true) o ∗ ⌜ok = false → ¬ (FsNoErrOn (· = child dir b) ∧ PathFits (child dir b))⌝)
  have hT : fileutil.OpenTriple
      iprop(isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗
        osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗ osNames j (.only [b]) (DFrac.own 1) h)
      (child dir b) (wal.walOpenFlag true) (W32 384) A (crIno b h) := by
    unfold fileutil.OpenTriple
    iintro %Ψ ⟨#Hosp, #Hos, #Hsi, Hp, Hperm, Hn⟩ HΨ
    icases (osNames_join j _ _ _ h (Qp.half_add_half 1)).2 $$ Hn with ⟨Hn, Hr⟩
    ihave Hau := osAUnc_triv (A := Option (Nat × Nat × Ino))
      (osNames (GF := GF) j (.only [b]) (DFrac.own (1 : Qp).half) h)
      (crOut j (.only [b]) b h (DFrac.own (1 : Qp).half)) $$ Hr
    iapply walfs.os.wp_OpenFileCreateTruncSnc dir b (wal.walOpenFlag true) (W32 384) R j dq h
      (1 : Qp).half (1 : Qp).half qc (crOut j (.only [b]) b h (DFrac.own (1 : Qp).half))
      hfl hcr htr (by decide) hb hcur (Qp.half_add_half 1) $$ [$Hosp $Hos $Hsi $Hp $Hperm $Hn $Hau]
    inext
    iintro %f %err ⟨Hp, Hperm, %o, Ho1, Ho2, Htr, Hr⟩
    iapply HΨ
    unfold fileutil.openPost
    iexists o
    ihave Ho := crOut_join j b h o $$ [$Ho1 $Ho2]
    icases Hr with (⟨%fd, %i, %hres, Hf, Hoff, Hfd⟩ | ⟨%herr, Hok, %hWo⟩)
    · obtain ⟨rfl, hfd, hi⟩ := hres
      ileft
      isplitr
      · ipureintro; rfl
      isplitl [Hp Hperm Ho Htr]
      · simp only [A]
        iframe
        ipureintro; nofun
      iexists fd, i
      iframe
      ipureintro; exact ⟨hfd, hi⟩
    · iright
      isplitr
      · ipureintro; exact herr
      iframe Hok
      simp only [A]
      iframe
      have : (false = true) = (err = interface.nil) := by
        simp only [Bool.false_eq_true, false_iff, eq_iff_iff]; exact herr.1
      rw [this]
      iframe Htr
      ipureintro; exact fun _ => hWo
  ihave #Hosp : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  wp_apply walfs.go_etcd_io.etcd.server.v3.storage.wal.wp_createNewWALFileLocked
    (child dir b) true _ _ A (crIno b h) hT $$ [$Hosp $Hos $Hpkg $Hsi $Hp $Hperm $Hn]
    as %lf %err Hpost
  unfold fileutil.lockPostW
  icases Hpost with ⟨%o, (⟨%he, HA, %f, %fd, %i, %k, %hc, Hlf, Hf, Hoff, Hfd, Hlk, #Hkind⟩ | ⟨%he, -, %ok, HA, %hWk⟩)⟩
  · subst err
    simp only [A]
    icases HA with ⟨Hp, Hperm, Ho, Htr, -⟩
    iapply HΦ
    iframe Hp Hperm
    cases o with
    | none =>
      simp only [crIno] at hc; rw [hcur] at hc; cases hc.2
    | some xsi =>
      obtain ⟨x, s, i'⟩ := xsi
      obtain ⟨hfd, hc⟩ := hc
      simp only [crIno] at hc; subst hc
      simp only [crOut, crTr]
      icases Ho with ⟨-, -, Hn⟩
      iexists f, fd, i, _
      ihave Hfd := lkFd_open k i _ fd false true rfl rfl $$ [$Hfd $Hlk $Hkind]
      icases Hfd with ⟨%lo, %lk, Hfd, Hlks⟩
      iexists lo, lk
      iframe
      ipureintro; exact ⟨hfd, by simp [NamesH.log]⟩
  · simp only [A]
    icases HA with ⟨-, -, -, -, %hWo⟩
    cases ok
    · exact absurd ⟨hfs.on, hpf⟩ (hWo rfl)
    · exact absurd hfs.on (hWk rfl)

end Perennial.EtcdGrove.WalFs
