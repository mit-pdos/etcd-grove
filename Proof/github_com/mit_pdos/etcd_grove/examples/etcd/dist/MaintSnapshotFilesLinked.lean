/- The backup and the empty Restore target live under one work root.
All three names are disjoint. Save can return the call permission to
Restore without borrowing it from a second root. -/
module
public import Net.Statement.DistCrashAdequacy
public import GooseLang.Ext.Fs.TreeShared
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.DataLeftCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.WalAreas
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberCrash

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore

open Iris Iris.BI Iris.ProofMode Fs

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]

/-- Split one client's initial filesystem resources into the exact file
claims used by wp_save_restore. Only the two backup names must be absent
from the work directory. The child must already exist and be empty. -/
theorem snapshotFiles_start (st : OsState) (d b out : GoString) (j jr : Ino)
    (hi : FsInit st) (hd : (d, j) ∈ st.fs.roots)
    (hout : st.fs.treeDur.entry j out = some (.dir jr))
    (hempty : ∀ x, st.fs.treeDur.entry jr x = none)
    (hpart : st.fs.treeDur.entry j (b ++ go!".part") = none)
    (hdb : st.fs.treeDur.entry j b = none) :
    ⊢ Net.fsStartResG hG.goose_localGS st ={⊤}=∗
      ∃ hs ht hr : NamesH,
        ⌜hs.cur !! (b ++ go!".part") = none ∧ ht.cur !! b = none ∧ hr.cur = ∅ ∧
          child d out ≠ [] ∧ callKey st.fs.roots d = callKey st.fs.roots (child d out)⌝ ∗
        osInv ∗ osSharedInv st.fs.roots ∗ osPathS st.fs.roots d (.own 1) j ∗
        osCallPerm (callKey st.fs.roots d) 1 ∗
        osNames j (.only [b ++ go!".part"]) (.own 1) hs ∗ osNames j (.only [b]) (.own 1) ht ∗
        osAboveInv ∗ osPathS st.fs.roots (child d out) (.own 1) jr ∗ osNames jr (.except []) (.own 1) hr := by
  let R := st.fs.roots
  let V : Hist := (st.fs.treeDur, [])
  have hR : RootsOk R := hi.2.2.2.1
  have ht : TreeWf R V.now := hi.2.2.2.2.1
  have hj := memberCrash.mem_dirsOf (V := V) (ht.1 j (.root d j hd))
  obtain ⟨hok, hreach⟩ := ht.2.2.1 j out _ hout
  have hjr := memberCrash.mem_dirsOf (V := V) (hreach jr (by simp [Node.dirIno]))
  have hne : jr ≠ j := by
    rintro rfl
    exact ht.2.2.2.1 _ _ _ hout d hd
  have hp : b ++ go!".part" ≠ b := by
    intro e
    have := congrArg List.length e
    simp at this
  have hob : out ≠ b := by rintro rfl; rw [hdb] at hout; contradiction
  have hop : out ≠ b ++ go!".part" := by rintro rfl; rw [hpart] at hout; contradiction
  let H := namesOf V j (.except [])
  let H1 := H.restrict j (.except [b])
  let H2 := H1.restrict j (.except [b, b ++ go!".part"])
  have hpartI : (NameSet.except [b]).inter [b ++ go!".part"] = .only [b ++ go!".part"] := by
    simp [NameSet.inter, hp]
  have houtI : (NameSet.except [b, b ++ go!".part"]).inter [out] = .only [out] := by
    simp [NameSet.inter, hob, hop]
  have hdir : (H2.restrict j (.only [out])).cur !! out = some (.dir jr) := by
    unfold H2 H1 NamesH.restrict
    simp only
    rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem]),
      restrictN_lookup _ _ _ (by simp [NameSet.Mem, hob, hop]),
      restrictN_lookup _ _ _ (by simp [NameSet.Mem, hob]), namesOf_except_cur]
    exact hout
  iintro Hstart
  iunfold Net.fsStartResG at Hstart
  icases Hstart with ⟨#Hi, -, Hshared⟩
  iunfold osShared at Hshared
  icases Hshared with ⟨#Hsi, #Habove, Hperms, -, Hdirs⟩
  icases bigSepL_take hj $$ Hdirs with ⟨Hj, Hdirs⟩
  icases bigSepL_take ((List.mem_erase_of_ne hne).2 hjr) $$ Hdirs with ⟨Hjr, -⟩
  icases osCallPerms_root R d j hR hd $$ Hperms with ⟨Hperm, -⟩
  imod osPathS_root R d j (.own 1) hd CoPset.subseteq_top $$ Hsi with Hd
  imod osPathS_root R d j (.own 1) hd CoPset.subseteq_top $$ Hsi with Hroot
  imod osNames_splitAt R j b H CoPset.subseteq_top $$ Hsi Hj with ⟨Hdb, Hj⟩
  imod osNames_split R j (.except [b]) [b ++ go!".part"] H1 CoPset.subseteq_top $$ Hsi Hj
    with ⟨Hpart, Hj⟩
  isimp only [hpartI] at Hpart
  isimp only [NameSet.diff, List.cons_append, List.nil_append] at Hj
  imod osNames_split R j (.except [b, b ++ go!".part"]) [out] H2 CoPset.subseteq_top $$ Hsi Hj
    with ⟨Hout, -⟩
  isimp only [houtI] at Hout
  ihave Hpath := osPathS_child R d out (.own 1) j jr _ hok hdir $$ Hroot Hout
  imodintro
  iexists H1.restrict j (.only [b ++ go!".part"]), H.restrict j (.only [b]), namesOf V jr (.except [])
  iframe Hi Hsi Hd Hperm Hpart Hdb Habove Hpath Hjr
  ipureintro
  refine ⟨?_, ?_, ?_, by simp [child], ?_⟩
  · unfold H1 NamesH.restrict
    simp only
    rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem]),
      restrictN_lookup _ _ _ (by simp [NameSet.Mem, hp]), namesOf_except_cur]
    exact hpart
  · unfold NamesH.restrict
    simp only
    rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem]), namesOf_except_cur]
    exact hdb
  · apply GMap.ext
    intro x
    rw [namesOf_except_cur, GMap.lookup_empty]
    exact hempty x
  · simpa [joinPath, child] using (callKey_joinPath hR hd [out]).symm

end Perennial.EtcdGrove.restore
