/- Publish the offline WAL directory after renameWAL removes the empty destination. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PipeLemmas

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalFs

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- Rename a temporary directory onto the vacated name, retaining its
exact directory inode and the log position that the parent sync must cover.
The caller still owns the contents of the temporary directory. -/
theorem wal.wp_publishDirectory (R : Roots) (d tmp b : GoString) (j J : Ino) (qd : Qp)
    (ht hb : NamesH) (htmp : NameOk tmp) (hname : NameOk b) (hne : tmp ≠ b)
    (hsrc : ht.cur !! tmp = some (.dir J)) (hdst : hb.cur !! b = none)
    (hfs : FsNoErr) (hpt : PathFits (child d tmp)) (hpb : PathFits (child d b)) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗
       osCallPerm (callKey R d) 1 ∗ osNames j (.only [tmp]) (DFrac.own 1) ht ∗
       osNames j (.only [b]) (DFrac.own 1) hb }}
      (App (App (Val (@! os.Rename)) (Val #(child d tmp))) (Val #(child d b)))
    {{ RET #interface.nil; osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) 1 ∗
       ∃ (h : NamesH) (x s : Nat), osNames j (.only [tmp,b]) (DFrac.own 1) h ∗
         osLogged x (renDirEnt j tmp b J s) ∗
         ⌜h.cur !! tmp = none ∧ h.cur !! b = some (.dir J) ∧ h.next = x + 1 ∧
            max ht.next hb.next ≤ s⌝ }} := by
  let N := NameSet.only [tmp,b]
  have hu : ∀ n, N.Mem n ↔ (NameSet.only [tmp]).Mem n ∨ (NameSet.only [b]).Mem n := by
    simp [N, NameSet.Mem]
  have htN : N.Mem tmp := by simp [N, NameSet.Mem]
  have hbN : N.Mem b := by simp [N, NameSet.Mem]
  have hq := Qp.half_add_half (1 : Qp)
  iintro %Φ ⟨#Hi, #Hsi, Hp, Hperm, Ht, Hb⟩ HΦ
  imod osNames_merge R j _ _ N ht hb hu CoPset.subseteq_top $$ Hsi Ht Hb with ⟨%h, Hn, %hm⟩
  have htmp' : h.cur !! tmp = some (.dir J) := by
    have he := congrArg (fun t : NamesH => t.cur !! tmp) hm.1
    simp only [NamesH.restrict] at he
    rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem]), restrictN_lookup _ _ _ (by simp [NameSet.Mem]),
      hsrc] at he
    exact he
  have hb' : h.cur !! b = none := by
    have he := congrArg (fun t : NamesH => t.cur !! b) hm.2.1
    simp only [NamesH.restrict] at he
    rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem]), restrictN_lookup _ _ _ (by simp [NameSet.Mem]),
      hdst] at he
    exact he
  imod osNames_next R j N _ h CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, #Hlb⟩
  icases (osNames_join j N _ _ h hq).2 $$ Hn with ⟨Hn1, Hn2⟩
  wp_apply walfs.os.wp_RenameDirSnc d tmp b j J N R qd h _ _ h.next
    (renDirOut j J N tmp b h (DFrac.own (1 : Qp).half) h.next)
    htmp hname htN hbN hne htmp' hb' hq $$ [$Hi $Hsi $Hp $Hperm $Hlb $Hn1 Hn2]
    as %err ⟨Hp, Hperm, %o, %ho, Hout2, Hout1⟩
  · iapply osAUnc_triv
    iexact Hn2
  have he : err = interface.nil := Classical.byContradiction fun h => ho.2.2 h ⟨hfs.on, hpt, hpb⟩
  subst err
  obtain ⟨⟨x, s⟩, rfl⟩ := Option.isSome_iff_exists.1 (ho.1 rfl)
  isimp only [renDirOut, logOut, claimOut] at Hout1 Hout2
  icases Hout1 with ⟨⟨%hle, Hlogged⟩, Hn1⟩
  icases Hout2 with ⟨-, Hn2⟩
  ihave Hn := (osNames_join j N _ _ _ hq).1 $$ [Hn1 Hn2]
  · iframe
  iapply HΦ
  iframe Hp Hperm
  iexists _, x, s
  iframe Hn Hlogged
  ipureintro
  simp only [NamesH.log, restrictN_lookup _ _ _ htN, restrictN_lookup _ _ _ hbN]
  rw [GMap.lookup_insert_ne _ _ hne.symm, GMap.lookup_delete, GMap.lookup_insert]
  exact ⟨rfl, rfl, by simp [NamesH.next], hm.2.2 ▸ hle⟩

end Perennial.EtcdGrove
