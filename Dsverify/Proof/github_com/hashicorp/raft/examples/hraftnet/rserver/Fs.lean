/-
(hraft_robust R6) **The restartable server's file-system plumbing** (pure facts and the names' split): the data
directory's three durable files (`fRaft`, `fSnap`, `fN0`, `BootDefs.lean`) are files `durable` manages
(`rFiles_ok`: from `rDir` a root), their six names are distinct (`rNames_*`), the claim on the data directory's
names splits into the three files' claims (`rNames_split`), a first start's directory is empty
(`fsInit_entry_none`), and a crash lemma called after another file's of the same directory meets its premise on
the files taken by unique naming (`rCrash_hD`). The small generic helpers are copies of kvraft's (`TopBoot.lean`,
`TopPure.lean`; kvraft's modules are not imported: its `durable` copy declares the names Dsverify's does).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.BootDefs
public import Dsverify.Proof.github_com.mit_pdos.etcd_grove.examples.lib.durable.Crash
public import GooseLang.Ext.Fs.TreeShared
public import GooseLang.Ext.Fs.TreeLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.hraftnet.rserver

open Fs EtcdGrove DurFs

/-! ## Generic helpers (kvraft's) -/

/-- `nroot.@a`'s mask misses `nroot.@b.@x`'s, for distinct names. -/
theorem ndot_sub_diff (a b : String) (h : a ≠ b) (x : Nat) :
    (↑(nroot.@a) : CoPset) ⊆ ⊤ \ ↑((nroot.@b).@x) := by
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  refine ⟨CoPset.mem_full, fun h' => ?_⟩
  have := mask_ndot_ne' nroot a b h _ hp
  rw [Iris.Std.LawfulSet.mem_diff] at this
  exact this.2 (nclose_subseteq _ x p h')

/-- A directory of a tree is among its keys. -/
theorem tree_mem_keys {m : Tree} {j : Ino} (h : j ∈ m) : j ∈ (GMap.toList m).map (·.1) := by
  cases he : m !! j with
  | none => have := (GMap.mem_iff _ _).1 h; rw [he] at this; cases this
  | some d => exact List.mem_map.2 ⟨(j, d), (GMap.mem_toList _ _ _).2 he, rfl⟩

theorem slash_eq : path.slash = slashB := rfl

/-- A valid name is a clean segment. -/
theorem cleanSeg_of_nameOk (c : GoString) (h : NameOk c) : path.cleanSeg c :=
  ⟨h.1, fun x hx e => h.2.2.2.1 (by rw [← slash_eq, ← e]; exact hx), h.2.1, h.2.2.1⟩

theorem segsPath_flatMap : ∀ cs : List GoString, path.segsPath cs = cs.flatMap (slashB :: ·)
  | [] => rfl
  | c :: cs => by
    rw [path.segsPath_cons, segsPath_flatMap cs]
    simp
    rfl

/-- A root's path is a clean absolute path. -/
theorem cleanAbs_of_rootForm (r : GoString) (h : RootForm r) : filepath.CleanAbs r := by
  obtain ⟨cs, hne, hok, rfl⟩ := h
  refine ⟨cs, hne, fun c hc => cleanSeg_of_nameOk c (hok c hc), ?_⟩
  rw [segsPath_flatMap]
  simp [joinPath]

/-- A root's form, from `RootsOk`. -/
theorem rootForm_of_rootsOk {R : Roots} (hR : RootsOk R) {dir : GoString} {J : Ino} (hr : (dir, J) ∈ R) :
    RootForm dir :=
  (hR.2.2 (dir, J) hr).1

/-- **Nothing in `dir` at the first start**: from `FsInit` and nothing at `dir/c` for every `c`. -/
theorem fsInit_entry_none {st : OsState} (hst : FsInit st) {dir : GoString} {J : Ino}
    (hr : (dir, J) ∈ st.fs.roots) (hl : ∀ c, st.lookup (joinPath dir [c]) = none)
    (b : GoString) (hb : NameOk b) : st.fs.treeDur.entry J b = none := by
  have h := lookup_joinPath hst.2.2.2.1 hr (cs := [b]) (by simpa using hb)
  rw [hl b] at h
  have ht : st.tree = st.fs.treeDur := by
    unfold OsState.tree; rw [hst.2.1]; rfl
  rw [ht] at h
  cases he : st.fs.treeDur.entry J b with
  | none => rfl
  | some n => simp [walk, he] at h

/-! ## The data directory's files -/

theorem fRaft_b (J : Ino) : (fRaft J).b = go!"raft" := rfl
theorem fSnap_b (J : Ino) : (fSnap J).b = go!"snap" := rfl
theorem fN0_b (J : Ino) : (fN0 J).b = go!"n0" := rfl
theorem fRaft_tb (J : Ino) : (fRaft J).tb = go!".durable-raft" := rfl
theorem fSnap_tb (J : Ino) : (fSnap J).tb = go!".durable-snap" := rfl
theorem fN0_tb (J : Ino) : (fN0 J).tb = go!".durable-n0" := rfl

/-- The data directory's six names. -/
def rNames : List GoString :=
  [go!"raft", go!".durable-raft", go!"snap", go!".durable-snap", go!"n0", go!".durable-n0"]

theorem rNames_nodup : rNames.Nodup := by decide

theorem rNames_ok : ∀ b ∈ rNames, NameOk b ∧ path.cleanSeg b := by
  intro b hb
  have h : NameOk b := by
    simp only [rNames, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨h, cleanSeg_of_nameOk b h⟩

/-- The three files' names are the data directory's. -/
theorem rFiles_mem (J : Ino) : ((fRaft J).b ∈ rNames ∧ (fRaft J).tb ∈ rNames) ∧
    ((fSnap J).b ∈ rNames ∧ (fSnap J).tb ∈ rNames) ∧ ((fN0 J).b ∈ rNames ∧ (fN0 J).tb ∈ rNames) := by
  show ((go!"raft" : GoString) ∈ rNames ∧ (go!".durable-raft" : GoString) ∈ rNames) ∧
    ((go!"snap" : GoString) ∈ rNames ∧ (go!".durable-snap" : GoString) ∈ rNames) ∧
    ((go!"n0" : GoString) ∈ rNames ∧ (go!".durable-n0" : GoString) ∈ rNames)
  decide

theorem dfile_ok_of (f : DFile) (hd : RootForm f.d) (hb : f.b ∈ rNames) (htb : f.tb ∈ rNames)
    (hl : f.d.length + f.tb.length < 2 ^ 40) : f.Ok :=
  ⟨cleanAbs_of_rootForm _ hd, (rNames_ok _ hb).2, (rNames_ok _ htb).2, (rNames_ok _ hb).1, (rNames_ok _ htb).1, hl⟩

/-- **`durable` manages the data directory's three files** (`rDir` a root). -/
theorem rFiles_ok {R : Roots} (hR : RootsOk R) {J : Ino} (hr : (rDir, J) ∈ R) :
    (fRaft J).Ok ∧ (fSnap J).Ok ∧ (fN0 J).Ok := by
  have hd := rootForm_of_rootsOk hR hr
  have T : ∀ f : DFile, f.d = rDir → f.b ∈ rNames → f.tb ∈ rNames → f.tb.length ≤ 13 → f.Ok := by
    intro f hfd hb htb hl
    refine dfile_ok_of f (hfd ▸ hd) hb htb ?_
    rw [hfd]
    have : rDir.length = 14 := by decide
    omega
  refine ⟨T (fRaft J) rfl ?_ ?_ ?_, T (fSnap J) rfl ?_ ?_ ?_, T (fN0 J) rfl ?_ ?_ ?_⟩
  · show go!"raft" ∈ rNames; decide
  · show go!".durable-raft" ∈ rNames; decide
  · show (go!".durable-raft" : GoString).length ≤ 13; decide
  · show go!"snap" ∈ rNames; decide
  · show go!".durable-snap" ∈ rNames; decide
  · show (go!".durable-snap" : GoString).length ≤ 13; decide
  · show go!"n0" ∈ rNames; decide
  · show go!".durable-n0" ∈ rNames; decide
  · show (go!".durable-n0" : GoString).length ≤ 13; decide

/-! ## The names' claims -/

section names
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]

/-- **Two names out of a claim `.except X`**: the claim on them, and `.except (X ++ [b, tb])`. -/
theorem osNames_take2 (R : Roots) (V : Hist) (j : Ino) (X : List GoString) (b tb : GoString)
    (hb : b ∉ X) (htb : tb ∉ X) (E : CoPset) (hE : ↑osShN ⊆ E) :
    ⊢ osSharedInv (L := L) R -∗ osNames (L := L) j (.except X) (DFrac.own 1) (namesOf V j (.except X)) ={E}=∗
      osNames (L := L) j (.only [b, tb]) (DFrac.own 1) (namesOf V j (.only [b, tb])) ∗
      osNames (L := L) j (.except (X ++ [b, tb])) (DFrac.own 1) (namesOf V j (.except (X ++ [b, tb]))) := by
  iintro #Hsh H
  imod osNames_split R j (.except X) [b, tb] _ hE $$ Hsh H with ⟨Hi, Hd⟩
  have hi : (NameSet.except X).inter [b, tb] = .only [b, tb] := by
    simp [NameSet.inter, hb, htb]
  have hd : (NameSet.except X).diff [b, tb] = .except (X ++ [b, tb]) := rfl
  rw [namesOf_restrict V j (.except X) ((NameSet.except X).inter [b, tb]) (fun c hc => by
      rw [hi] at hc
      simp only [NameSet.Mem, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
      rcases hc with rfl | rfl
      · exact hb
      · exact htb),
    namesOf_restrict V j (.except X) ((NameSet.except X).diff [b, tb]) (fun c hc => by
      simp only [NameSet.diff, NameSet.Mem, List.mem_append, not_or] at hc ⊢
      exact hc.1), hi, hd]
  imodintro
  iframe Hi Hd

/-- A file's two names, as `osNames` names them. -/
abbrev fNames (f : DFile) (V : Hist) : IProp GF :=
  osNames (L := L) f.J (.only [f.b, f.tb]) (DFrac.own 1) (namesOf V f.J (.only [f.b, f.tb]))

/-- **The data directory's claim, split into its three files'** (the rest dropped). -/
theorem rNames_split (R : Roots) (V : Hist) (J : Ino) (E : CoPset) (hE : ↑osShN ⊆ E) :
    ⊢ osSharedInv (L := L) R -∗ osNames (L := L) J (.except []) (DFrac.own 1) (namesOf V J (.except [])) ={E}=∗
      fNames (L := L) (fRaft J) V ∗ fNames (L := L) (fSnap J) V ∗ fNames (L := L) (fN0 J) V := by
  iintro #Hsh H
  simp only [fNames, fRaft, fSnap, fN0, DFile.tb, List.cons_append, List.nil_append]
  imod osNames_take2 R V J [] go!"raft" go!".durable-raft" (by decide) (by decide) E hE $$ Hsh H with ⟨H1, H⟩
  imod osNames_take2 R V J _ go!"snap" go!".durable-snap" (by decide) (by decide) E hE $$ Hsh H with ⟨H2, H⟩
  imod osNames_take2 R V J _ go!"n0" go!".durable-n0" (by decide) (by decide) E hE $$ Hsh H with ⟨H3, -⟩
  imodintro
  iframe H1 H2 H3

/-- **A generation's shared view, at the data directory**: the shared invariant, half the call permission of the
directory's root, the three files' claims (the rest dropped). -/
theorem rShared_split (R : Roots) (V : Hist) (J : Ino) (E : CoPset) (hR : RootsOk R)
    (hr : (rDir, J) ∈ R) (hwf : TreeWf R V.now) (hE : ↑osShN ⊆ E) :
    ⊢ osShared (L := L) R V ={E}=∗
      osSharedInv (L := L) R ∗ osCallPerm (L := L) (callKey R rDir) (1 : Qp).half ∗
      fNames (L := L) (fRaft J) V ∗ fNames (L := L) (fSnap J) V ∗ fNames (L := L) (fN0 J) V := by
  iintro Ht
  unfold osShared
  icases Ht with ⟨#Hsh, -, Hperm, -, Hall⟩
  have hJ : J ∈ (GMap.toList V.now).map (·.1) := by
    have hm := hwf.1 J (Reach.root _ _ hr)
    exact tree_mem_keys hm
  ihave Hall := (BigSepL.bigSepL_perm (Φ := fun j => osNames (L := L) j (.except []) (DFrac.own 1)
    (namesOf V j (.except []))) (List.perm_cons_erase hJ)).1 $$ Hall
  icases Hall with ⟨Hj, -⟩
  imod rNames_split R V J E hE $$ Hsh Hj with ⟨H1, H2, H3⟩
  icases osCallPerms_root R rDir J hR hr $$ Hperm with ⟨Hcp, -⟩
  have e : (osCallPerm (L := L) (callKey R rDir) 1 : IProp GF) ⊣⊢
      osCallPerm (L := L) (callKey R rDir) (1 : Qp).half ∗ osCallPerm (L := L) (callKey R rDir) (1 : Qp).half := by
    have h := osCallPerm_split (L := L) (callKey R rDir) (1 : Qp).half (1 : Qp).half
    rw [Qp.half_add_half] at h
    exact h
  icases e.1 $$ Hcp with ⟨Hc1, -⟩
  imodintro
  iframe Hsh Hc1 H1 H2 H3

end names

/-! ## Unique naming after a crash -/

/-- **A crash lemma's premise on the files already taken**, when they were taken by the crash lemmas of other
files `f'` of the same directory (named at their two names, distinct from `f`'s): unique naming in the new tree
(`TreeWf`'s last clause). -/
theorem rCrash_hD {R : Roots} (f : DFile) (D : List Ino) (V' : Hist) (hwf : TreeWf R V'.now)
    (hD : ∀ i ∈ D, ∃ b, b ≠ f.b ∧ b ≠ f.tb ∧ V'.now.entry f.J b = some (.file i)) :
    ∀ i ∈ D, V'.now.entry f.J f.b ≠ some (.file i) ∧ V'.now.entry f.J f.tb ≠ some (.file i) := by
  intro i hi
  obtain ⟨b, hb1, hb2, he⟩ := hD i hi
  exact ⟨fun h => hb1 (hwf.2.2.2.2 _ _ _ _ _ he h).2, fun h => hb2 (hwf.2.2.2.2 _ _ _ _ _ he h).2⟩

end github_com.hashicorp.raft.examples.hraftnet.rserver

end Perennial
