/-
Lean-first (no Rocq counterpart).

# etcdapi: the deployment's start (2026-12-06, W4b of `notes/bbolt-etcdapi-proof.md`, "W4 design")

A defs module: the allocation laws `bbolt_etcd_robust`'s start uses (the bridge's `Hstart` and the
crashing machine's first generation), proved.

- `etcdapiGS_alloc`: the workload's global ghost names (`EtcdapiGS`) with the event log's and the clock's
  invariants (`logCtx`, `clkCtx`: an empty log of generation `0`, the clock's one reading `(0, 0)`), the
  checker's start (`chkStart`: round `0` empty and closed, half of the clock's value) and the other half of
  `eg.gen` at `(0, [], 0)`, which the server's first generation takes (`srvGen0_alloc`).
  These are stated over a heap ghost state `HeapGS` but read only its global part: `etcdapi_heap_irrel`
  (by `rfl`) moves them between two generations' `⟨G, L⟩`, `⟨G, L'⟩`.
- `srvGen dir g`: a server generation's resources, what `srvCrash.law` takes and gives back (the
  invariant `srvCtx g sn`, the thread's start `srvBoot sn dir`, the crash update's token `srvDead sn`, the
  shared tree's invariant and the directory's path, the directory a root).
- `srvGen0_alloc`: the first generation, from a generation's file start resources (`Fs.osInv`,
  `Fs.osShared` of the tree as on disk: `Net.fsStartResG` without the files) and the statement's start
  condition (`dir` a root, nothing under it), with `eg.gen`'s half: the directory's whole claim split into
  `db` (halved: the boot phase's and `srvBoot`'s), `snap` (halved: `snapLive`'s and `srvBoot`'s, absent) and `db.tmp`; the boot phase at the empty log
  (no `db`, so `openFileC` holds of the empty data; the crash promise at the log's bound `0`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Witness

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProofMode
open bbolt (Data)

/-! ## The workload's global ghost state -/

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

/-- The empty log is well formed. -/
theorem LogWf_nil : LogWf [] 0 where
  dur_le := Nat.le_refl _
  commit_wc := fun _ _ _ h => by cases h
  vals := fun k hk => by
    have hk0 : k = 0 := Nat.le_zero.1 hk
    subst hk0
    intro n b k v hb
    simp [stOf, stAfter, commitsOf] at hb
  reads_nodup := by simp [readToks]
  commits_nodup := by simp [commitToks]
  sorted := by simp

/-- **The workload's global ghost state** (see the file header): fresh names, the log's invariant at the
empty log of generation `0` (its one log name, nothing durable), the clock's at the one reading `(0, 0)`,
the checker's start (round `0`'s names, its issued set empty, the other half of the clock's value), and
the other half of `eg.gen`. -/
theorem etcdapiGS_alloc (E : CoPset) :
    ⊢ |={E}=> ∃ eg : EtcdapiGS, logCtx (eg := eg) ∗ clkCtx (eg := eg) ∗ chkStart (eg := eg) ∗
      ghostVar eg.gen (1 : Qp).half ((0, [], 0) : Nat × List Ev × Nat) := by
  -- the clock
  imod mono_list_own_alloc (GF := GF) ([((0, 0) : Clk)]) with ⟨%γclk, Hclk, -⟩
  imod ghostVar_alloc (GF := GF) ((0, 0) : Clk) with ⟨%γcur, Hcur⟩
  icases (ghostVar_split_half γcur 1 _).1 $$ Hcur with ⟨Hcur1, Hcur2⟩
  -- the log: generation `0`'s name, the durable log, the generation
  imod mono_list_own_alloc (GF := GF) ([] : List Ev) with ⟨%γE0, HE0, -⟩
  imod mono_list_own_alloc (GF := GF) ([γE0] : List GName) with ⟨%γgens, Hgens, -⟩
  imod mono_list_own_alloc (GF := GF) ([] : List Ev) with ⟨%γdur, Hdur, -⟩
  imod ghostVar_alloc (GF := GF) ((0, [], 0) : Nat × List Ev × Nat) with ⟨%γgen, Hgen⟩
  icases (ghostVar_split_half γgen 1 _).1 $$ Hgen with ⟨Hgen1, Hgen2⟩
  -- round `0`: an empty round, closed
  imod ghost_map_alloc_empty (GF := GF) (K := Tok) (V := Unit) with ⟨%γiss, Hiss⟩
  imod ghostVar_alloc (GF := GF) () with ⟨%γun, -⟩
  imod ghostVar_alloc (GF := GF) () with ⟨%γw, -⟩
  imod ghostVar_alloc (GF := GF) () with ⟨%γabs, -⟩
  imod ghostVar_alloc (GF := GF) () with ⟨%γlend, -⟩
  imod ghostVar_alloc (GF := GF) () with ⟨%γcw, -⟩
  imod ghostVar_alloc (GF := GF) () with ⟨%γcseal, -⟩
  let γ0 : RoundNames := ⟨γiss, γun, γw, γabs, γlend, γcw, γcseal⟩
  imod mono_list_own_alloc (GF := GF) ([γ0] : List RoundNames) with ⟨%γrounds, Hrounds, -⟩
  let eg : EtcdapiGS := ⟨γclk, γcur, γgens, γgen, γdur, γrounds⟩
  imod inv_alloc logN E (logInv (eg := eg)) $$ [HE0 Hgens Hdur Hgen1] with #Hlog
  · inext
    unfold logInv
    iexists 0, [γE0], γE0, [], 0
    iframe Hgens HE0 Hgen1
    rw [show durPre ([] : List Ev) 0 = [] from rfl]
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitl [Hdur]
    · iexact Hdur
    isplitr
    · ipureintro; exact LogWf_nil
    isplitr
    · iapply BigSepL.bigSepL_nil.2; iempintro
    · iapply BigSepL.bigSepL_nil.2; iempintro
  imod inv_alloc clkN E (clkInv (eg := eg)) $$ [Hclk Hcur1] with #Hclkc
  · inext
    unfold clkInv
    iexists [((0, 0) : Clk)], ((0, 0) : Clk)
    iframe Hclk Hcur1
    ipureintro; exact ⟨rfl, List.pairwise_singleton _ _⟩
  imodintro
  iexists eg
  isplitr
  · unfold logCtx; iexact Hlog
  isplitr
  · unfold clkCtx; iexact Hclkc
  isplitr [Hgen2]
  · unfold chkStart
    iexists γ0
    iframe Hrounds Hcur2
    unfold roundClosed
    iexists ∅
    iframe Hiss
    iapply BigSepM.bigSepM_empty.2; iempintro
  · iexact Hgen2

end alloc

section irrel
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [eg : EtcdapiGS]

/-- **The workload's global invariants read only the global ghost state**: the same at every
generation `⟨G, L⟩` (by `rfl`). `etcdapiGS_alloc` is used at one heap ghost state and these move its
result to each generation's. -/
theorem etcdapi_heap_irrel (G : GooseGlobalGS HasLC.hasLC GF) (L L' : GooseLocalGS GF) :
    logCtx (hG := ⟨G, L⟩) = logCtx (hG := ⟨G, L'⟩) ∧
    clkCtx (hG := ⟨G, L⟩) = clkCtx (hG := ⟨G, L'⟩) ∧
    chkStart (hG := ⟨G, L⟩) = chkStart (hG := ⟨G, L'⟩) :=
  ⟨rfl, rfl, rfl⟩

end irrel

/-! ## The server's first generation -/

section gen
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [eg : EtcdapiGS]

/-- **A server generation `g`'s resources** at the directory `dir`, what `srvCrash.law` takes (with
`logCtx`, the crash and the crash rest) and gives back at `g + 1`: the generation's invariant, the
thread's start, the crash update's token, the shared tree's invariant and the directory's path at `dq`,
the directory a root of the roots `R`. -/
def srvGen (L : GooseLocalGS GF) [@go.Semantics _ L.goose_go_local_context _] (dir : GoString) (g : Nat) : IProp GF :=
  iprop(∃ (sn : SrvNames) (R : Fs.Roots) (dq : DFrac),
    srvCtx (hG := ⟨G, L⟩) g sn ∗ srvBoot (hG := ⟨G, L⟩) sn dir ∗ srvDead (hG := ⟨G, L⟩) sn ∗
    Fs.osSharedInv (L := L) R ∗ Fs.osPathS (L := L) R dir dq sn.dir ∗ ⌜(dir, sn.dir) ∈ R⌝)

/-- What a root's child names in a state with nothing logged: the tree's entry. -/
theorem lookup_root_child (st : Fs.OsState) (hlog : st.fs.metaLog = []) (hR : Fs.RootsOk st.fs.roots)
    {dir : GoString} {j : Fs.Ino} (hr : (dir, j) ∈ st.fs.roots) {c : GoString} (hc : NameOk c) :
    st.lookup (joinPath dir [c]) = (Fs.Hist.now (st.fs.treeDur, [])).entry j c := by
  rw [Fs.lookupH_eq, hlog]
  unfold Fs.lookupH
  rw [Fs.lookup_joinPath (st := Fs.Hist.st st.fs.roots (st.fs.treeDur, [])) hR hr
    (fun c' hc' => by rw [List.mem_singleton] at hc'; subst hc'; exact hc), Fs.histSt_tree]
  unfold Fs.walk
  cases (Fs.Hist.now (st.fs.treeDur, [])).entry j c <;> rfl

theorem dbName_ok : NameOk dbName := by unfold dbName; decide
theorem snapName_ok : NameOk snapName := by unfold snapName; decide

/-- A history with nothing logged is its tree. -/
theorem hist_now_nil (m : Fs.Tree) : Fs.Hist.now (m, []) = m := rfl

/-- **The server's first generation** (see the file header), from the file system `st` as a machine
first starts with it (`FsInit`), the directory `dir` a root with nothing under it (the statement's start
condition), the generation's file start resources (`Net.fsStartResG`'s invariant of the mapped cells and
shared view; the files are not needed) and `eg.gen`'s half at `(0, [], 0)` (`etcdapiGS_alloc`). -/
theorem srvGen0_alloc (L : GooseLocalGS GF) [_semL : @go.Semantics _ L.goose_go_local_context _] (st : Fs.OsState) (dir : GoString) (hinit : Fs.FsInit st)
    (hroot : dir ∈ st.fs.roots.map (·.1)) (hemp : ∀ c, st.lookup (joinPath dir [c]) = none) :
    ⊢ Fs.osInv (L := L) -∗ Fs.osShared (L := L) st.fs.roots (st.fs.treeDur, []) -∗
      ghostVar eg.gen (1 : Qp).half ((0, [], 0) : Nat × List Ev × Nat) ={⊤}=∗ srvGen L dir 0 := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  obtain ⟨⟨dir', j⟩, hrj, hd⟩ := List.mem_map.1 hroot
  simp only at hd
  subst hd
  have hR : Fs.RootsOk st.fs.roots := hinit.2.2.2.1
  have htwf : Fs.TreeWf st.fs.roots st.fs.treeDur := hinit.2.2.2.2.1
  have hdb : (Fs.Hist.now (st.fs.treeDur, [])).entry j dbName = none := by
    rw [← lookup_root_child st hinit.2.1 hR hrj dbName_ok]; exact hemp _
  have hsn0 : (Fs.Hist.now (st.fs.treeDur, [])).entry j snapName = none := by
    rw [← lookup_root_child st hinit.2.1 hR hrj snapName_ok]; exact hemp _
  generalize hV : ((st.fs.treeDur, []) : Fs.Hist) = V at hdb hsn0 ⊢
  have hV2 : V.2 = [] := by rw [← hV]
  have hVn : Fs.Hist.now V = st.fs.treeDur := by rw [← hV]; rfl
  iintro #Hosi Hosh Hgen
  iunfold Fs.osShared at Hosh
  icases Hosh with ⟨#Hsh, -, Hperms, -, Hall⟩
  have hmem : j ∈ Fs.dirsOf V := by
    have hj := htwf.1 j (.root dir' j hrj)
    rw [← hVn] at hj
    show j ∈ (GMap.toList (Fs.Hist.now V)).map (·.1)
    cases he : (Fs.Hist.now V) !! j with
    | none => have := (GMap.mem_iff _ _).1 hj; rw [he] at this; cases this
    | some d => exact List.mem_map.2 ⟨(j, d), (GMap.mem_toList _ _ _).2 he, rfl⟩
  icases (BigSepL.bigSepL_perm (List.perm_cons_erase hmem)).1 $$ Hall with Hall
  icases BigSepL.bigSepL_cons.1 $$ Hall with ⟨Hj, -⟩
  imod srv_osNames_split_only L st.fs.roots V j ⊤ CoPset.subseteq_top [dbName, snapName, tmpName] []
    srvNames_nodup (by simp) $$ Hsh Hj with ⟨-, Hl⟩
  icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨Hdb, Hl⟩
  icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨Hsn, Hl⟩
  icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨Htm, -⟩
  have hfr := Fs.osNames_frac (L := L) j (.only [dbName]) (1 : Qp).half (1 : Qp).half
    (Fs.namesOf V j (.only [dbName]))
  rw [Qp.half_add_half] at hfr
  icases hfr.1 $$ Hdb with ⟨Hdb1, Hdb2⟩
  have hfs := Fs.osNames_frac (L := L) j (.only [snapName]) (1 : Qp).half (1 : Qp).half
    (Fs.namesOf V j (.only [snapName]))
  rw [Qp.half_add_half] at hfs
  icases hfs.1 $$ Hsn with ⟨Hsn1, Hsn2⟩
  have hsc : ∀ J, (Fs.namesOf V j (.only [snapName])).cur !! snapName ≠ some (.dir J) := by
    intro J; rw [srv_namesOf_cur, hsn0]; exact nofun
  ihave Hsl : snapLive (hG := ⟨G, L⟩) j $$ [Hsn1]
  · unfold snapLive
    iexists Fs.namesOf V j (.only [snapName])
    iframe Hsn1
    ipureintro
    exact ⟨hsc, fun K J => by rw [srv_namesOf_nil_valAfter V hV2, hsn0]; exact nofun⟩
  icases Fs.osCallPerms_root (L := L) st.fs.roots dir' j hR hrj $$ Hperms with ⟨Hcp, -⟩
  ihave Hlb0 := Fs.osCommitLb_zero (L := L)
  imod Hlb0 with #Hlb0
  -- the generation's cell, token and invariant
  imod (ghostVar_alloc (GF := GF)
    (SrvCell.boot [] (Fs.namesOf V j (.only [dbName])))) with ⟨%γc, Hcell⟩
  icases (ghostVar_split_half γc 1 _).1 $$ Hcell with ⟨Hc1, Hc2⟩
  imod (token_alloc (GF := GF)) with ⟨%γd, Hd⟩
  imod inv_alloc srvN ⊤ (srvInv 0 ⟨γc, γd, j⟩) $$ [Hgen Hc1 Hdb1 Hsl] with #Hinv
  · inext
    unfold srvInv
    ileft
    isplitr [Hsl]
    rotate_left
    · iexact Hsl
    unfold srvLive
    iexists [], 0, SrvCell.boot [] (Fs.namesOf V j (.only [dbName]))
    iframe Hgen
    isplitl [Hc1]
    · unfold srvCell; iexact Hc1
    unfold srvPhase
    isplitr
    · ipureintro
      refine ⟨rfl, rfl, fun J => ?_⟩
      rw [srv_namesOf_cur, hdb]; exact nofun
    isplitl [Hdb1]
    · unfold dbClaim; iexact Hdb1
    isplitr
    · unfold dbNameCrash
      iexists 0
      iframe Hlb0
      ipureintro
      intro K _
      rw [srv_namesOf_nil_valAfter V hV2, srv_namesOf_cur]
    iapply newDb_open (G := G) L V j _
    unfold newDb
    rw [hdb]
    ipureintro; rfl
  imodintro
  unfold srvGen
  iexists ⟨γc, γd, j⟩, st.fs.roots, DFrac.own 1
  isplitr
  · unfold srvCtx; iexact Hinv
  isplitl [Hc2 Hdb2 Hsn2 Htm Hcp]
  · unfold srvBoot
    iexists [], Fs.namesOf V j (.only [dbName]), st.fs.roots, DFrac.own 1, (1 : Qp),
      Fs.namesOf V j (.only [snapName]), Fs.namesOf V j (.only [tmpName])
    isplitl [Hc2]
    · unfold srvCell; iexact Hc2
    iframe Hosi Hsh Hcp Hsn2 Htm %hsc
    isplitr
    · iapply osPathS_root L st.fs.roots dir' (DFrac.own 1) j hR hrj
    unfold dbClaim; iexact Hdb2
  isplitl [Hd]
  · unfold srvDead; iexact Hd
  iframe Hsh
  isplitr
  · iapply osPathS_root L st.fs.roots dir' (DFrac.own 1) j hR hrj
  ipureintro; exact hrj

end gen

end bbolt_etcdapi
end EtcdGrove
end Perennial
