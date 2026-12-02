/-
(hraft_robust R6) **The restartable server's first generation** (`rsrvGen_first`): from the file extension's
start resources of a machine whose file system starts as on disk (`FsInit`) with the data directory `rDir` an
empty root, and the server's share, `rsrvGen` (the three files absent, unmarked with the share's token). r6 wraps
it into `rsrvPc_first` (at `Net.fsStartRes`, whose `osFileStart`s the first generation drops: no file of the data
directory exists).
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.Fs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.hraftnet.rserver

open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.examples.hraftnet github_com.hashicorp.raft.examples.hraftnet.disk
open EtcdGrove Fs DurFs

section first
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
  [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [disk_sem : github_com.hashicorp.raft.examples.hraftnet.disk.Assumptions]

/-- A file absent at both its names: its generation resources hold nothing. -/
theorem fileGen_none (f : DFile) (V : Hist) (hb : V.now.entry f.J f.b = none)
    (ht : V.now.entry f.J f.tb = none) :
    fNames (L := hG.goose_localGS) f V ⊢ fileGen f V none := by
  iintro Hn
  unfold fileGen
  iframe Hn
  isplitl []
  · unfold durFound; rw [hb]; ipureintro; rfl
  · unfold durFoundTmp; rw [ht]; iempintro

/-- The share is its persistent part and the token. -/
theorem srvShare_split (K : HCluster GF) (j : Nat) : srvShare K j ⊢ srvShareP K j ∗ shareTok K j := by
  unfold srvShare srvShareP
  iintro ⟨#Hc, #Ha, #Hl, %hk, #Hd, Htok⟩
  iframe Hc Ha Hl Hd Htok
  ipureintro; exact hk

/-- **The first generation** (see the file header). -/
theorem rsrvGen_first (K : HCluster GF) (j : Nat) (st : Fs.OsState) (hst : Fs.FsInit st)
    (hroot : rDir ∈ st.fs.roots.map (·.1)) (hempty : ∀ c, st.lookup (joinPath rDir [c]) = none) :
    srvShare K j ⊢ Fs.osInv -∗ Fs.osShared st.fs.roots (st.fs.treeDur, []) ={⊤}=∗ rsrvGen K j := by
  obtain ⟨⟨d', J⟩, hp, hpd⟩ := List.mem_map.1 hroot
  simp only at hpd
  subst hpd
  have hnow : Hist.now (st.fs.treeDur, ([] : List Fs.LogEntry)) = st.fs.treeDur := rfl
  have hn : ∀ b ∈ rNames, st.fs.treeDur.entry J b = none := fun b hb =>
    fsInit_entry_none hst hp hempty b (rNames_ok b hb).1
  have hm := rFiles_mem J
  iintro Hs #Hos Ht
  imod rShared_split st.fs.roots (st.fs.treeDur, []) J ⊤ hst.2.2.2.1 hp
    (by rw [hnow]; exact hst.2.2.2.2.1) (fun _ _ => CoPset.mem_full) $$ Ht with ⟨#Hsh, Hcp, H1, H2, H3⟩
  icases srvShare_split K j $$ Hs with ⟨#Hsp, Htok⟩
  ihave G1 := fileGen_none (fRaft J) (st.fs.treeDur, []) (hn _ hm.1.1) (hn _ hm.1.2) $$ H1
  ihave G2 := fileGen_none (fSnap J) (st.fs.treeDur, []) (hn _ hm.2.1.1) (hn _ hm.2.1.2) $$ H2
  ihave G3 := fileGen_none (fN0 J) (st.fs.treeDur, []) (hn _ hm.2.2.1) (hn _ hm.2.2.2) $$ H3
  imodintro
  unfold rsrvGen
  iframe Hsp
  iexists st.fs.roots, J, (st.fs.treeDur, []), none, none, none
  iframe Hos Hsh Hcp G1 G2 G3
  isplitl []
  · ipureintro; exact ⟨rfl, hst.2.2.2.1, hp⟩
  unfold rsrvDur rsrvU
  ileft
  isplitl []
  · ipureintro; rfl
  ileft; iexact Htok

end first

end github_com.hashicorp.raft.examples.hraftnet.rserver

end Perennial
