/- SaveWithVersion publishes the synced file by renaming its .part entry.
The inode keeps its bytes. The directory change is current, without a
directory fsync or any claim that the name survives a crash. -/
module
public import Proof.os.RenameS
public import Proof.os.WriteFileLemmas
public import Proof.os.RemoveAll
public import Proof.os.RemoveAllAbsentNNE
public import Proof.os.NsS

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode Fs

theorem part_name_ok (b : GoString) (hb : NameOk b) : NameOk (b ++ go!".part") := by
  have hlen : 2 < (b ++ go!".part").length := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e; simp [e] at hlen
  · intro e; rw [e] at hlen; simp at hlen
  · intro e; rw [e] at hlen; simp at hlen
  · rw [List.mem_append]; exact not_or_intro hb.2.2.2.1 (by decide)
  · rw [List.mem_append]; exact not_or_intro hb.2.2.2.2 (by decide)

theorem part_path (d b : GoString) : child d b ++ go!".part" = child d (b ++ go!".part") := by
  simp [child]

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [os.Assumptions] [go.BasicIntoValInj]

/-- A fresh destination and its sibling partial file use distinct singleton
claims. Keep both claims so deferred cleanup and a later open can use them. -/
theorem wp_rename_part (d b : GoString) (R : Roots) (j i : Ino) (qd qc : Qp)
    (hs ht : NamesH) (m : OsMeta) (file : List w8)
    (hb : NameOk b) (hsrc : hs.cur !! (b ++ go!".part") = some (.file i))
    (hdst : ht.cur !! b = none) (hlen : file.length = m.size)
    (hne : FsNoErrOn (· = child d b)) (hpart : PathFits (child d b ++ go!".part"))
    (hdb : PathFits (child d b)) :
  {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗
     osCallPerm (callKey R d) qc ∗
     osNames j (.only [b ++ go!".part"]) (DFrac.own 1) hs ∗
     osNames j (.only [b]) (DFrac.own 1) ht ∗
     osMeta i (DFrac.own 1) m.synced ∗ osBytes i 0 (DFrac.own 1) (file.map durB) }}
    (App (App (Val (@! _root_.Perennial.os.Rename)) (Val #(child d b ++ go!".part"))) (Val #(child d b)))
  {{ RET #interface.nil; osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
     osMeta i (DFrac.own 1) m.synced ∗ osBytes i 0 (DFrac.own 1) (file.map durB) ∗
     ∃ (hs' ht' : NamesH), osNames j (.only [b ++ go!".part"]) (DFrac.own 1) hs' ∗
       osNames j (.only [b]) (DFrac.own 1) ht' ∗
       ⌜hs'.cur !! (b ++ go!".part") = none ∧ ht'.cur !! b = some (.file i) ∧
          m.synced.size = file.length⌝ }} := by
  rw [part_path] at hpart ⊢
  let bs := b ++ go!".part"
  have hbs := part_name_ok b hb
  have hkey : (j, NameSet.only [bs]) ≠ (j, NameSet.only [b]) := by
    intro h
    have eq : bs = b := by simpa using congrArg Prod.snd h
    have := congrArg List.length eq
    simp [bs] at this
  have hq := Qp.half_add_half (1 : Qp)
  iintro %Φ ⟨#Hos, #Hsh, Hp, Hperm, Hs, Ht, Hm, Hbytes⟩ HΦ
  ihave Hpp := (osPathS_frac R d qd.half qd.half j).1 $$ [Hp]
  · rw [Qp.half_add_half]; iexact Hp
  icases Hpp with ⟨Hp1, Hp2⟩
  icases osPathS_sameRoot R d bs b _ j $$ Hp1 with ⟨Hp1, %hsr⟩
  icases (osNames_join j (.only [bs]) _ _ hs hq).2 $$ Hs with ⟨Hs1, Hs2⟩
  icases (osNames_join j (.only [b]) _ _ ht hq).2 $$ Ht with ⟨Ht1, Ht2⟩
  wp_apply os.Rename.wp_proofFileS d bs d b j j i (.only [bs]) (.only [b]) R _ _ hs ht
    _ _ _ _ qc (renFileOut j j i (.only [bs]) (.only [b]) bs b hs ht
      (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half))
    hbs hb (by simp [NameSet.Mem]) (by simp [NameSet.Mem]) hkey hsrc
    (by intro J; rw [hdst]; simp) hq hq hsr
    $$ [$Hos $Hsh $Hp1 $Hp2 $Hperm $Hs1 $Ht1 Hs2 Ht2]
      as %err ⟨Hp1, Hp2, Hperm, %o, %ho, Hout2, Hout1⟩
  · iapply os.osAU_triv
    iframe Hs2 Ht2
  have he : err = interface.nil := Classical.byContradiction fun h => ho.2 h ⟨hne, hpart, hdb⟩
  subst err
  obtain ⟨⟨x, s⟩, rfl⟩ := Option.isSome_iff_exists.1 (ho.1 rfl)
  isimp only [renFileOut, claimOut] at Hout1 Hout2
  icases Hout1 with ⟨-, Hs1, Ht1⟩
  icases Hout2 with ⟨-, Hs2, Ht2⟩
  ihave Hs := (osNames_join j (.only [bs]) _ _ _ hq).1 $$ [Hs1 Hs2]
  · iframe
  ihave Ht := (osNames_join j (.only [b]) _ _ _ hq).1 $$ [Ht1 Ht2]
  · iframe
  ihave Hp := (osPathS_frac R d qd.half qd.half j).2 $$ [Hp1 Hp2]
  · iframe
  rw [Qp.half_add_half]
  iapply HΦ
  iframe Hp Hperm Hm Hbytes
  iexists _, _
  iframe Hs Ht
  ipureintro
  exact ⟨GMap.lookup_delete _ _, GMap.lookup_insert _ _ _, hlen.symm⟩

/-- The cleanup of the absent source preserves its name claim even on error.
The destination's claim and inode can be framed throughout. -/
theorem wp_cleanup_part (d b : GoString) (R : Roots) (j : Ino) (qd qc : Qp)
    (hs : NamesH) (hb : NameOk b) (ha : hs.cur !! (b ++ go!".part") = none) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗
     osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
     osNames j (.only [b ++ go!".part"]) (DFrac.own 1) hs }}
    (App (Val (@! _root_.Perennial.os.RemoveAll)) (Val #(child d b ++ go!".part")))
  {{ (err : GoInterface), RET #err; osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
     osNames j (.only [b ++ go!".part"]) (DFrac.own 1) hs ∗ fmtErrorOkOrNil err }} := by
  rw [part_path]
  iintro %Φ ⟨#Hpkg, #Hos, #Hsh, Hp, Hperm, Hs⟩ HΦ
  wp_apply os.RemoveAll.wp_proofAbsentS d _ j R qd _ hs qc (part_name_ok b hb) ha
    $$ [$Hpkg $Hos $Hsh $Hp $Hs $Hperm] as %err ⟨Hp, Hs, Hperm, Herr⟩
  iapply HΦ
  iframe Hp Hperm Hs Herr

/-- In the error-free filesystem the deferred cleanup returns nil. -/
theorem wp_cleanup_part_ok (d b : GoString) (R : Roots) (j : Ino) (qd qc : Qp)
    (hs : NamesH) (hb : NameOk b) (ha : hs.cur !! (b ++ go!".part") = none)
    (hne : FsNoErr) (hd : PathFits d) (hpart : PathFits (child d b ++ go!".part")) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗
     osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
     osNames j (.only [b ++ go!".part"]) (DFrac.own 1) hs }}
    (App (Val (@! _root_.Perennial.os.RemoveAll)) (Val #(child d b ++ go!".part")))
  {{ RET #interface.nil; osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
     osNames j (.only [b ++ go!".part"]) (DFrac.own 1) hs }} := by
  rw [part_path] at hpart ⊢
  iintro %Φ ⟨#Hpkg, #Hos, #Hsh, Hp, Hperm, Hs⟩ HΦ
  wp_apply os.RemoveAll.wp_proofAbsentNNE d _ j R qd (.only [b ++ go!".part"]) _ hs qc
    (part_name_ok b hb) (by simp [NameSet.Mem]) ha hne hd hpart
    $$ [$Hpkg $Hos $Hsh $Hp $Hs $Hperm] as ⟨Hp, Hs, Hperm⟩
  iapply HΦ
  iframe Hp Hperm Hs

/-- Open the published snapshot for reading. The returned descriptor points
at the renamed inode at offset zero, with ownership of the whole synced file. -/
theorem wp_reopen_snapshot (d b : GoString) (R : Roots) (j i : Ino) (qd qc : Qp)
    (ht : NamesH) (m : OsMeta) (file : List w8)
    (hb : NameOk b) (hi : ht.cur !! b = some (.file i)) (hlen : m.synced.size = file.length)
    (hne : FsNoErrOn (· = child d b)) (hdb : PathFits (child d b)) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗
     osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
     osNames j (.only [b]) (DFrac.own 1) ht ∗
     osMeta i (DFrac.own 1) m.synced ∗ osBytes i 0 (DFrac.own 1) (file.map durB) }}
    (App (Val (@! _root_.Perennial.os.Open)) (Val #(child d b)))
  {{ (f : Loc), RET (PairV #f #interface.nil);
     osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
     osNames j (.only [b]) (DFrac.own 1) ht ∗
     osMeta i (DFrac.own 1) m.synced ∗ osBytes i 0 (DFrac.own 1) (file.map durB) ∗
     ∃ fd : w64, ⌜0 ≤ fd.toInt ∧ m.synced.size = file.length⌝ ∗
       os.ownFile f fd (child d b) (DFrac.own 1) ∗ os.ownOff f (W64 0) ∗
       osFd fd (DFrac.own 1) (openFd i flRO) }} := by
  wp_start as ⟨#Hos, #Hsh, Hp, Hperm, Ht, Hm, Hbytes⟩
  have e : W64 0 ||| W64 0x80000 = flRO := by decide
  try wp_auto
  wp_apply os.OpenFile.wp_proofFileS d b (W64 0) (W32 0) R j i (.only [b]) _ _ ht qc
    (by rw [e]; exact flRO_ok) (by rw [e]; decide) (os.CreatePermOk_of_noCreat _ (by decide))
    hb (by simp [NameSet.Mem]) hi
    $$ [$Hpkg $Hos $Hsh $Hp $Ht $Hperm] as %f %err ⟨Hp, Ht, Hperm, Hres⟩
  icases Hres with (⟨%fd, %hfd, Hf, Hoff, Hfd⟩ | ⟨-, -, %eno, -, -, %hbad⟩)
  · obtain ⟨rfl, hfd⟩ := hfd
    rw [e]
    try wp_auto
    iapply HΦ
    iframe Hp Hperm Ht Hm Hbytes
    iexists fd
    iframe Hf Hoff Hfd
    ipureintro; exact ⟨hfd, hlen⟩
  exact False.elim (hbad ⟨hne, hdb⟩)

end Perennial.EtcdGrove.backend.SnapshotPipe
