/- The backup checker copies the downloaded file to a fresh sibling
before Restore. All four names share the work directory's call permission. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintSnapshotDisk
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

/-- Reserve a fresh name for copyImage alongside Save's two names and
Restore's empty target. The copy needs no second call permission. -/
theorem snapshotFilesBefore_start (st : OsState) (d b out before : GoString) (j jr : Ino)
    (hi : FsInit st) (hd : (d, j) ∈ st.fs.roots)
    (hout : st.fs.treeDur.entry j out = some (.dir jr))
    (hempty : ∀ x, st.fs.treeDur.entry jr x = none)
    (hpart : st.fs.treeDur.entry j (b ++ go!".part") = none)
    (hdb : st.fs.treeDur.entry j b = none)
    (hbefore : st.fs.treeDur.entry j before = none)
    (hcb : before ≠ b) (hcp : before ≠ b ++ go!".part") :
    ⊢ Net.fsStartResG hG.goose_localGS st ={⊤}=∗
      ∃ hs ht hr hc : NamesH,
        ⌜hs.cur !! (b ++ go!".part") = none ∧ ht.cur !! b = none ∧ hr.cur = ∅ ∧
          child d out ≠ [] ∧ callKey st.fs.roots d = callKey st.fs.roots (child d out)⌝ ∗
        osInv ∗ osSharedInv st.fs.roots ∗ osPathS st.fs.roots d (.own 1) j ∗
        osCallPerm (callKey st.fs.roots d) 1 ∗
        osNames j (.only [b ++ go!".part"]) (.own 1) hs ∗ osNames j (.only [b]) (.own 1) ht ∗
        osAboveInv ∗ osPathS st.fs.roots (child d out) (.own 1) jr ∗ osNames jr (.except []) (.own 1) hr ∗
        ⌜hc.cur !! before = none⌝ ∗ osNames j (.only [before]) (.own 1) hc := by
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
  have hco : before ≠ out := by rintro rfl; rw [hbefore] at hout; contradiction
  let H := namesOf V j (.except [])
  let H1 := H.restrict j (.except [b])
  let H2 := H1.restrict j (.except [b, b ++ go!".part"])
  let H3 := H2.restrict j (.except [b, b ++ go!".part", out])
  have hcopyI : (NameSet.except [b, b ++ go!".part", out]).inter [before] = .only [before] := by
    simp [NameSet.inter, hcb, hcp, hco]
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
  have hcur : (H3.restrict j (.only [before])).cur !! before = none := by
    unfold H3 H2 H1 NamesH.restrict
    simp only
    rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem]),
      restrictN_lookup _ _ _ (by simp [NameSet.Mem, hcb, hcp, hco]),
      restrictN_lookup _ _ _ (by simp [NameSet.Mem, hcb, hcp]),
      restrictN_lookup _ _ _ (by simp [NameSet.Mem, hcb]), namesOf_except_cur]
    exact hbefore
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
    with ⟨Hout, Hj⟩
  isimp only [NameSet.diff, List.cons_append, List.nil_append] at Hj
  imod osNames_split R j (.except [b, b ++ go!".part", out]) [before] H3 CoPset.subseteq_top $$ Hsi Hj
    with ⟨Hcopy, -⟩
  isimp only [hcopyI] at Hcopy
  isimp only [houtI] at Hout
  ihave Hpath := osPathS_child R d out (.own 1) j jr _ hok hdir $$ Hroot Hout
  imodintro
  iexists H1.restrict j (.only [b ++ go!".part"]), H.restrict j (.only [b]), namesOf V jr (.except []),
    H3.restrict j (.only [before])
  iframe Hi Hsi Hd Hperm Hpart Hdb Habove Hpath Hjr Hcopy
  isplitr
  · ipureintro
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
  ipureintro
  exact hcur

end Perennial.EtcdGrove.restore

namespace Perennial.EtcdGrove.etcd_dist
open Fs
attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasFs etcdFsSemStall

/-- The private working directory also admits the checker's exclusive copy. -/
theorem snapshotClientState_before [GoLocalContext] :
    let st := extLocal fsExt snapshotClientState.world
    st.fs.treeDur.entry 0 go!"before" = none ∧
    go!"before" ≠ go!"db" ∧ go!"before" ≠ go!"db" ++ go!".part" ∧
    NameOk go!"before" ∧ PathFits (child go!"/work" go!"before") := by
  have h : (child go!"/work" go!"before").length < 256 := by decide
  refine ⟨?_, by decide, by decide, by decide, by omega, winOk_short h⟩
  change snapshotDisk.fs.treeDur.entry 0 go!"before" = none
  simp only [snapshotDisk, entry_mkdir, fsOneRoot_entry]
  decide

end Perennial.EtcdGrove.etcd_dist
end
