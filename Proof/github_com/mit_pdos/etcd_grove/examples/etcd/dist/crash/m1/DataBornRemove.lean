/- Lean-first (no Rocq counterpart).

**The born store's removal window: `removeBackendDurably` on the rest arm** (Data/K1 step 4 part 2; I-F, I-B; ledger
2026-12-12 "Data/K1 step 4 (part 2, representation)"). `bootstrap.go:302-320` (the fork's) unlinks `member/snap/db` and
fsyncs the snapshot directory, on the fresh path's boot rest (stage 0), before `bootstrapBackend` opens. The window is a
value of the rest arm's one formula (`restCB … (bornWin v n) …`), synced with code through the view's value `v`:

* T1 (`restCB_lend`): at `v = none` the claim on `db` is whole; code takes half (`v := some (js, hs)`), the stage 0
  from the fresh path's guard; code's call permission refutes a missing snapshot directory;
* T2 (`restCB_winFocus`): the unlink's AU finds the store's half at code's claim `h`, and puts back the half at the
  unlink's outcome (`rmWinH` kept: `rmOutHoU`'s entries and `valAfter`);
* T3 (`restCB_close`): code's half back once the unlink is committed (no current `db`, settled below the commit bound):
  the claim whole, the window closed, the data at `d.removed`.

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornOpen
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURemove

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend

/-! ## Pure facts -/

/-- A root's path is a clean absolute path (`etcdstart/WalAreas.lean`'s `cleanAbsPath_of_rootForm`, copied to keep that
module out of this cone). -/
theorem cleanAbsPath_of_rootFormB {r : GoString} (h : Fs.RootForm r) : cleanAbsPath r := by
  obtain ⟨cs, hne, hok, rfl⟩ := h
  refine ⟨cs, hne, fun c hc => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := hok c hc
    exact ⟨h1, h4, h2, h3⟩
  · simp only [joinPath, List.nil_append, List.flatMap_def]
    congr 1

section pure
variable [GooseExts]

theorem bornWin_none_eq {n : Nat} {s : Ino × NamesH} {u : Option NamesH} (h : bornWin none n s u) : u = none := by
  obtain ⟨hw, -⟩ := h
  cases u with
  | none => rfl
  | some _ => simp at hw

theorem bornWin_some_eq {n : Nat} {js : Ino} {hs0 h : NamesH} {s : Ino × NamesH} {u : Option NamesH}
    (hb : bornWin (some (js, hs0, h)) n s u) : u = some h ∧ s = (js, hs0) ∧ (n = 0 ∨ h = hs0) := by
  obtain ⟨hw, hn⟩ := hb
  have hn0 := hn (by simp)
  cases u with
  | none => simp at hw
  | some hw' =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨h1, h2, h3⟩ := hw
    subst h1 h2 h3
    exact ⟨rfl, rfl, hn0.imp id (fun e => by simpa using e)⟩

theorem bornWin_some_none {n : Nat} {x : Ino × NamesH × NamesH} {s : Ino × NamesH} :
    ¬ bornWin (some x) n s none := by
  rintro ⟨hw, -⟩; simp at hw

theorem bornWin_lent {n : Nat} (s : Ino × NamesH) (h : NamesH) (hn : n = 0 ∨ h = s.2) :
    bornWin (some (s.1, s.2, h)) n s (some h) := ⟨by simp, fun _ => hn.imp id (congrArg some)⟩

/-- The window across the unlink: the claim `hw'` the unlink's outcome left keeps `rmWinH` from the rest claim. -/
theorem rmWinH_rmOut {js : Ino} {hs0 h : NamesH} (i : Ino) (o : Option (Nat × Nat)) (hr : rmWinH js hs0 h) :
    rmWinH js hs0 (rmOutHoU js i h o) := by
  refine ⟨fun xe hxe => rmOutHoU_ents js i h o xe (hr.1 xe hxe), fun K => ?_⟩
  rcases rmOutHoU_valAfter js i h o K go!"db" with he | ⟨-, he⟩
  · rw [he]; exact hr.2 K
  · exact .inr he

theorem settledLb_mono {j : Ino} {h : NamesH} {n n' : Nat} (hn : n ≤ n') (hs : settledLb j h n) :
    settledLb j h n' :=
  fun K hK b => hs K (fun y e E hm hy => hK y e E hm (Nat.lt_of_lt_of_le hy hn)) b

/-- `settledLb` is M1's `settledBelowU`. -/
theorem settledLb_iff (js : Ino) (h : NamesH) (n : Nat) : settledLb js h n ↔ settledBelowU js h n := Iff.rfl

end pure

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- A whole claim in two halves. -/
theorem osNames_halvesB (L : GooseLocalGS GF) (j : Ino) (N : NameSet) (h : NamesH) :
    osNames (L := Robust.atCtxD L) j N (DFrac.own 1) h ⊣⊢
      osNames (L := Robust.atCtxD L) j N (DFrac.own (1 : Qp).half) h ∗
        osNames (L := Robust.atCtxD L) j N (DFrac.own (1 : Qp).half) h := by
  conv => lhs; rw [← Qp.half_add_half 1]
  exact osNames_frac (L := Robust.atCtxD L) j N _ _ h

/-- **What the `db` row says of the claim**: `db` names nothing or a file, and nothing when the data has no `db`. -/
theorem dbRowP_cur (c : DataNU) (o : Prop) (L : GooseLocalGS GF) (hs : NamesH) (d : DA) :
    dbRowP c o L hs d ⊢ dbRowP c o L hs d ∗
      ⌜(hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i)) ∧
        (d.db = none ↔ hs.cur !! go!"db" = none)⌝ := by
  iintro H
  iunfold dbRowP at H
  iunfold dbRowP
  cases hdb : d.db with
  | none =>
    isimp only [hdb, orow_none] at H
    icases H with %h
    isimp only [orow_none]
    isplitr; · ipureintro; exact h
    ipureintro; exact ⟨.inl h, ⟨fun _ => h, fun _ => trivial⟩⟩
  | some D =>
    isimp only [hdb, orow_some] at H
    icases H with ⟨%i, %hi, Hf, Hc⟩
    isimp only [orow_some]
    isplitl [Hf Hc]
    · iexists i; iframe Hf Hc; ipureintro; exact hi
    ipureintro; exact ⟨.inr ⟨i, hi⟩, by simp [hi]⟩

/-- **No snapshot directory is refuted by a call permission of code's**: without it the data root's whole call
permission is the store's. -/
theorem dataRootCBw_none_perm (c : DataNU) (L : GooseLocalGS GF) (R : Roots) (q : Qp) :
    dataRootCBw c L R none ∗ osCallPerm (L := Robust.atCtxD L) (callKey R c.dd) q ⊢ False := by
  iintro ⟨H, Hq⟩
  iunfold dataRootCBw at H
  icases H with ⟨%jd, -, Hc⟩
  isimp only [orow_none] at Hc
  ihave Hc := (osCallPerm_split (L := Robust.atCtxD L) (callKey R c.dd) 1 q).2 $$ [Hc Hq]
  · iframe Hc Hq
  icases osCallPerm_valid (L := Robust.atCtxD L) _ _ $$ Hc with %hv
  exact absurd hv (Qp_one_add_not_le q)

/-- A commit bound read at the larger of two. -/
theorem commitLbOr_max (L : GooseLocalGS GF) (n N : Nat) :
    commitLbOr L n ∗ commitLbOr L N ⊢ commitLbOr L (max n N) := by
  iintro ⟨H1, H2⟩
  iunfold commitLbOr at H1 H2
  iunfold commitLbOr
  icases H1 with (%h1 | #H1)
  · subst h1; rw [Nat.zero_max]; iexact H2
  icases H2 with (%h2 | #H2)
  · subst h2; rw [Nat.max_zero]; iright; iexact H1
  iright
  rcases Nat.le_total n N with hle | hle
  · rw [Nat.max_eq_right hle]; iexact H2
  · rw [Nat.max_eq_left hle]; iexact H1

/-- A level row depends on its child only through the child's directory. -/
theorem lvlRow_some_fst (L : GooseLocalGS GF) (j : Ino) (h0 : NamesH) (child : GoString) (x : Ino × NamesH)
    (y : NamesH) {top : Bool} : lvlRow L j h0 child (some x) false false top ⊢
      lvlRow L j h0 child (some (x.1, y)) false false top := by
  unfold lvlRow
  simp only [lvlOff, lvlLink, linkCopy, linkKeep, orow_some, orow_none, Option.toList_some, List.map_cons,
    List.map_nil]
  iintro ⟨%hp, Hn, Ht, Hs⟩
  iframe Hn Ht Hs
  ipureintro; exact ⟨hp.1, fun h => by cases h⟩

/-- The data root's rights depend on the snapshot directory only through its directory. -/
theorem dataRootCBw_some_fst (c : DataNU) (L : GooseLocalGS GF) (R : Roots) (x : Ino × NamesH) (y : NamesH) :
    dataRootCBw c L R (some x) ⊢ dataRootCBw c L R (some (x.1, y)) := by
  unfold dataRootCBw
  simp only [orow_some]
  iintro ⟨%jd, Hp, Hs⟩
  iexists jd; iframe Hp Hs

/-- **T1, the window opened** (`v : none → some (js, hs, hs)`): at the view `none` the claim on `db` is whole; code
takes half, at any stage (ruling (a): the claim is the rest claim). Code's call permission (`callKey R' c.dd`) refutes a
missing snapshot directory; code gets the snapshot directory's path (`snapPathOfRootU`) and the call key's equality. -/
theorem restCB_lend (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (o : Prop) (n : Nat)
    (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (γR γM : GName) (d : DA) (R' : Roots) (q : Qp) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    restCB c eqD o (bornWin none n) Rm L γR γM d ∗ Robust.dataPin γR R' ∗
        osCallPerm (L := Robust.atCtxD L) (callKey R' c.dd) q ⊢
      ∃ (js : Ino) (hs : NamesH), ⌜(hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i)) ∧
          callKey R' (config.snapDirOf c.dd) = callKey R' c.dd ∧ (hs.cur !! go!"db" = none ↔ d.db = none)⌝ ∗
        osPathS (L := Robust.atCtxD L) R' (config.snapDirOf c.dd) DFrac.discard js ∗
        osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
        osCallPerm (L := Robust.atCtxD L) (callKey R' c.dd) q ∗
        restCB c eqD o (bornWin (some (js, hs, hs)) n) Rm L γR γM d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨H, #HpR', Hq⟩
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd, %hd, %om, %os, %M, %E, %hf, #HpR, #HpM, Hl0, Hl1, Hos, Hroot⟩
  ihave %eR := dataPin_agreeB γR R R' $$ HpR HpR'
  subst eR
  rcases os with _ | s
  · iexfalso
    iapply dataRootCBw_none_perm c L R q $$ [Hroot Hq]
    iframe Hroot Hq
  isimp only [orow_some] at Hos
  icases Hos with ⟨%u, %nl, ⟨%hW, %hss⟩, #Hcl, #Hsp, Hsc, Hdbn, Hdbr, Hraw⟩
  have hu := bornWin_none_eq hW
  subst hu
  iunfold rmWinRow at Hdbn
  isimp only [orow_none] at Hdbn
  icases (osNames_halvesB L s.1 (.only [go!"db"]) s.2).1 $$ Hdbn with ⟨Hc1, Hc2⟩
  icases dbRowP_cur c o L s.2 d $$ Hdbr with ⟨Hdbr, %hcur⟩
  iunfold snapCallCB at Hsc
  icases Hsc with ⟨%hsc, %qc, Hqc⟩
  have hR : RootsOk R := by simpa [DataNU.toN_R] using hsc.1
  have hrd : (c.dd, jd) ∈ R := hf.1
  have hcl := cleanAbsPath_of_rootFormB ((hR.2.2 _ hrd).1)
  ihave #HpJ := snapPathOfRootU R c.dd jd s.1 hR hrd hcl $$ Hsp
  have hck := callKey_snapDirOfU R c.dd jd hR hrd hcl
  iexists s.1, s.2
  isplitr; · ipureintro; exact ⟨hcur.1, hck, hcur.2.symm⟩
  iframe HpJ Hc1 Hq
  iunfold restCB
  isplitr; · ipureintro; exact hpr
  iexists R, jd, hd, om, some s, M, E
  iframe HpR HpM Hl0 Hl1 Hroot
  isplitr; · ipureintro; exact hf
  isimp only [orow_some]
  iexists some s.2, nl
  iframe Hcl Hsp Hdbr Hraw
  isplitr; · ipureintro; exact ⟨bornWin_lent s s.2 (.inr rfl), hss⟩
  isplitl [Hqc]
  · iunfold snapCallCB
    isplitr; · ipureintro; exact hsc
    iexists qc; iexact Hqc
  iunfold rmWinRow
  isimp only [orow_some]
  iframe Hc2
  ipureintro; exact rmWinH_refl _ _

/-- **T2, the unlink's step on the window** (the AU's body): at the view `some (js, hs0, h)` the store's half of the
claim is at code's `h`; it comes back at any claim that keeps the window's law from the rest claim. (Ruling (a)) A claim
moved off the rest claim needs the boot rest `hn`. -/
theorem restCB_winFocus (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (o : Prop) (n : Nat) (hn : n = 0)
    (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (γR γM : GName) (d : DA) (js : Ino) (hs0 h : NamesH) :
    restCB c eqD o (bornWin (some (js, hs0, h)) n) Rm L γR γM d ⊢
      osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) h ∗
        ∀ h' : NamesH, ⌜rmWinH js hs0 h → rmWinH js hs0 h'⌝ -∗
          osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) h' -∗
          restCB c eqD o (bornWin (some (js, hs0, h')) n) Rm L γR γM d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro H
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd, %hd, %om, %os, %M, %E, %hf, #HpR, #HpM, Hl0, Hl1, Hos, Hroot⟩
  rcases os with _ | s
  · isimp only [orow_none] at Hos
    icases Hos with ⟨%hME, -⟩
    exact absurd (hME.2.2 (js, hs0)) bornWin_some_none
  isimp only [orow_some] at Hos
  icases Hos with ⟨%u, %nl, ⟨%hW, %hss⟩, #Hcl, #Hsp, Hsc, Hdbn, Hdbr, Hraw⟩
  obtain ⟨rfl, rfl, -⟩ := bornWin_some_eq hW
  iunfold rmWinRow at Hdbn
  isimp only [orow_some] at Hdbn
  icases Hdbn with ⟨%hr, Hh⟩
  iframe Hh
  iintro %h' %hh' Hh'
  iunfold restCB
  isplitr; · ipureintro; exact hpr
  iexists R, jd, hd, om, some (js, hs0), M, E
  iframe HpR HpM Hl0 Hl1 Hroot
  isplitr; · ipureintro; exact hf
  isimp only [orow_some]
  iexists some h', nl
  iframe Hcl Hsp Hsc Hdbr Hraw
  isplitr; · ipureintro; exact ⟨bornWin_lent (js, hs0) h' (.inl hn), hss⟩
  iunfold rmWinRow
  isimp only [orow_some]
  iframe Hh'
  ipureintro; exact hh' hr

/-- **T3, the window closed** (`v : some (js, hs0, h) → none`, the data at `d.removed`): code's half back at a claim
with no `db`, settled below the larger of the store's commit bound and code's `N`: the claim whole at `h`, the `db` row
at `d.removed` (no file), the removal row unchanged (independent of `d`). -/
theorem restCB_close (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (o : Prop) (n : Nat)
    (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (γR γM : GName) (d : DA) (js : Ino) (hs0 h : NamesH) (N : Nat)
    (hcur : h.cur !! go!"db" = none) (hset : ∀ nl, settledLb js hs0 nl → settledLb js h (max nl N)) :
    restCB c eqD o (bornWin (some (js, hs0, h)) n) Rm L γR γM d ∗
        osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) h ∗ commitLbOr L N ⊢
      restCB c eqD o (bornWin none n) Rm L γR γM d.removed ∗ ⌜n = 0 ∨ d.db = none⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨H, Hh, #HN⟩
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd, %hd, %om, %os, %M, %E, %hf, #HpR, #HpM, Hl0, Hl1, Hos, Hroot⟩
  rcases os with _ | s
  · isimp only [orow_none] at Hos
    icases Hos with ⟨%hME, -⟩
    exact absurd (hME.2.2 (js, hs0)) bornWin_some_none
  isimp only [orow_some] at Hos
  icases Hos with ⟨%u, %nl, ⟨%hW, %hss⟩, #Hcl, #Hsp, Hsc, Hdbn, Hdbr, Hraw⟩
  obtain ⟨rfl, rfl, hwn0⟩ := bornWin_some_eq hW
  ihave %h0db : ⌜n = 0 ∨ d.db = none⌝ $$ [Hdbr]
  · rcases hwn0 with h0 | rfl
    · ipureintro; exact .inl h0
    · rcases hdb : d.db with _ | D
      · ipureintro; exact .inr rfl
      · iunfold dbRowP at Hdbr
        isimp only [hdb, orow_some] at Hdbr
        icases Hdbr with ⟨%i, %hi, -⟩
        rw [hcur] at hi; cases hi
  iunfold rmWinRow at Hdbn
  isimp only [orow_some] at Hdbn
  icases Hdbn with ⟨-, Hh2⟩
  ihave Hw := (osNames_halvesB L js (.only [go!"db"]) h).2 $$ [Hh Hh2]
  · iframe Hh Hh2
  ihave #HN' := commitLbOr_max L nl N $$ [Hcl HN]
  · iframe Hcl HN
  ihave Hl1 : orow om (fun m => lvlRow L m.1 m.2 go!"snap" (snapOf (some (js, h)) none) (probeAt none true)
      (linkAt none true) false (snapGc none)) iprop(emp) $$ [Hl1]
  · rcases om with _ | m
    · isimp only [orow_none] at Hl1
      isimp only [orow_none]
      iexact Hl1
    · isimp only [orow_some, snapOf_none, snapGc_none, probeAt_none, linkAt_none] at Hl1
      isimp only [orow_some, snapOf_none, snapGc_none, probeAt_none, linkAt_none]
      iapply lvlRow_some_fst L m.1 m.2 go!"snap" (js, hs0) h $$ Hl1
  ihave Hroot := dataRootCBw_some_fst c L R (js, hs0) h $$ Hroot
  isplitr []
  rotate_left
  · ipureintro; exact h0db
  iunfold restCB
  isplitr; · ipureintro; simp [DA.removed]
  iexists R, jd, hd, om, some (js, h), M, E
  isplitr
  · ipureintro
    refine ⟨hf.1, fun hom => absurd (hf.2.1 hom) (by simp), fun _ => by simp, fun j D' hj => ?_, probeAgree_none _ _ _ _⟩
    exact hf.2.2.2.1 j D' (by simpa [DA.removed] using hj)
  iframe HpR HpM Hl0 Hl1 Hroot
  isimp only [orow_some]
  iexists none, max nl N
  iframe HN' Hsp Hsc Hraw
  isplitr; · ipureintro; exact ⟨bornWin_none n (js, h), hset nl hss⟩
  isplitl [Hw]
  · iunfold rmWinRow; isimp only [orow_none]; iexact Hw
  iunfold dbRowP
  isimp only [DA.removed, orow_none]
  ipureintro; exact hcur

end lemmas

/-! ## The transitions on the representation, and `removeBackendDurably`'s triple over the born store -/

open Iris.Std in
/-- The born store's invariant opens inside an `osAUnc` (its namespace is neither the file system's nor the shared
invariant's). -/
theorem dataBN_sub_osAu : (↑dataBN : CoPset) ⊆ osAuMask := by
  have h1 : (↑dataBN : CoPset) ## ↑Fs.osN := by unfold dataBN Fs.osN; exact ndot_ne_disjoint nroot (by decide)
  have h2 : (↑dataBN : CoPset) ## ↑Fs.osShN := by unfold dataBN Fs.osShN; exact ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h1 q ⟨hq, hn⟩⟩, fun hn => h2 q ⟨hq, hn⟩⟩

section rep
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **T1 on the representation** (I-B, I-F): at the view `rest none`, at any stage (ruling (a)), code's call permission
takes half the claim on the snapshot directory's `db`, the view at `rest (some (js, hs, hs))`. -/
theorem bornRep_lend (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB)
    (γd γf : GName) (WLb : Nat → IProp GF) (R : Roots) (q : Qp) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
        Robust.dataPin g.γR R ∗ osCallPerm (L := Robust.atCtxD L) (callKey R c.dd) q ⊢ |==>
      ∃ (js : Ino) (hs : NamesH), ⌜(hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i)) ∧
          callKey R (config.snapDirOf c.dd) = callKey R c.dd⌝ ∗
        osPathS (L := Robust.atCtxD L) R (config.snapDirOf c.dd) DFrac.discard js ∗
        osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
        osCallPerm (L := Robust.atCtxD L) (callKey R c.dd) q ∗
        dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest (some (js, hs, hs)) none) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨Hrep, Hv, #HpR, Hq⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨Hc, HK, Hst, %w0', #HB0', %hn⟩
  icases restCB_lend c eqD (n < 3) n (rmLiveB γf WLb) L g.γR g.γM d R q $$ [Hc HpR Hq]
    with ⟨%js, %hs, %hf, #HpJ, Hc1, Hq, Hc⟩
  · iframe Hc HpR Hq
  imod ghostVar_update_halves (BornPh.rest (some (js, hs, hs)) none) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imodintro
  iexists js, hs
  iframe HpJ Hc1 Hq Hv
  isplitr; · ipureintro; exact ⟨hf.1, hf.2.1⟩
  iunfold dataRepB
  iexists d
  iframe Hd Hl1 Hl2 Hpv Hrow
  iexists n
  iframe Hn Hpf
  iexists (BornPh.rest (some (js, hs, hs)) none)
  iframe Hv'
  isplitl [Htr]; · iExactEq Htr; rfl
  isimp only [bornModeB, BornPh.mode, dataBodyB]
  iframe Hc HK Hst
  iexists w0'
  iframe HB0'
  ipureintro; exact hn

/-- **T2 on the representation** (the unlink's AU body): at the view `rest (some (js, hs0, h))` the store's half of
the claim is at `h`; it comes back at any `h'` keeping the window's law, the view at `rest (some (js, hs0, h'))`.
(Ruling (a)) On the fresh path (code's boot pin `w0` has no record), the stage is 0 by the rest arm's guard: the claim
may move off the rest claim. -/
theorem bornRep_focus (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB)
    (γd γf : GName) (WLb : Nat → IProp GF) (w0 : Robust.WalAbs) (hw0 : noRecord w0) (js : Ino) (hs0 h : NamesH) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest (some (js, hs0, h)) none) ∗
        walBootPin γf w0 ⊢
      osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) h ∗
        ∀ h' : NamesH, ⌜rmWinH js hs0 h → rmWinH js hs0 h'⌝ -∗
          osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) h' ==∗
          dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest (some (js, hs0, h')) none) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨Hrep, Hv, #HB0⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨Hc, HK, Hst, %w0', #HB0', %hn⟩
  icases walBootPin_agree γf w0 w0' $$ HB0 HB0' with %ew
  have hn0 : n = 0 := by
    rcases hn.1 (ew ▸ hw0) with h | ⟨-, hc, -⟩
    · exact h
    · cases hc
  icases restCB_winFocus c eqD (n < 3) n hn0 (rmLiveB γf WLb) L g.γR g.γM d js hs0 h $$ Hc with ⟨Hh, Hk⟩
  iframe Hh
  iintro %h' %hh Hh'
  ihave Hc := Hk $$ %h' %hh Hh'
  imod ghostVar_update_halves (BornPh.rest (some (js, hs0, h')) none) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imodintro
  iframe Hv
  iunfold dataRepB
  iexists d
  iframe Hd Hl1 Hl2 Hpv Hrow
  iexists n
  iframe Hn Hpf
  iexists (BornPh.rest (some (js, hs0, h')) none)
  iframe Hv'
  isplitl [Htr]; · iExactEq Htr; rfl
  isimp only [bornModeB, BornPh.mode, dataBodyB]
  iframe Hc HK Hst
  iexists w0'
  iframe HB0'
  ipureintro; exact hn

/-- **T3 on the representation** (I-B, I-F): code's half back at a claim with no `db`, settled below the larger of the
store's bound and code's `N`: the window closed (the view at `rest none`), and the abstract state handed to the client's
update, the representation back at `d.removed` (the floor's authority alone: no `db`), and (decision (A')) code's
half of the provenance's view `γpv` set with the representation's to `d.removed.prov = none`. -/
theorem bornRep_close (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB)
    (γd γf : GName) (WLb : Nat → IProp GF) (w0 : Robust.WalAbs) (hw0 : noRecord w0) (js : Ino) (hs0 h : NamesH)
    (N : Nat) (pv : Option Nat × Option backend.Data)
    (hcur : h.cur !! go!"db" = none) (hset : ∀ nl, settledLb js hs0 nl → settledLb js h (max nl N)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest (some (js, hs0, h)) none) ∗
        osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) h ∗ commitLbOr L N ∗
        ghostVar g.γpv (1 : Qp).half pv ∗ walBootPin γf w0 ⊢ |==>
      (ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗ ghostVar g.γpv (1 : Qp).half ((none, none) : Option Nat × Option backend.Data) ∗
        ∃ d : DA, dataAbsU γd (1 : Qp).half d ∗ (dataAbsU γd (1 : Qp).half d.removed -∗ dataRepB c eqD L g γd γf WLb)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨Hrep, Hv, Hh, #HN, Hpc, #HB0⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, -, -, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  imod ghostVar_update_halves (BornPh.rest none none) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imod ghostVar_update_halves ((none, none) : Option Nat × Option backend.Data) g.γpv _ _ $$ Hpc Hpv with ⟨Hpc, Hpv⟩
  isimp only [bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨Hc, HK, Hst, %w0', #HB0', %hn⟩
  icases walBootPin_agree γf w0 w0' $$ HB0 HB0' with %ew
  icases restCB_close c eqD (n < 3) n (rmLiveB γf WLb) L g.γR g.γM d js hs0 h N hcur hset $$ [Hc Hh HN] with ⟨Hc, %h0db⟩
  · iframe Hc Hh HN
  have hn0 : n = 0 := h0db.elim id (fun h => (hn.2.1 h).1)
  -- (ledger "The floor is 0 at the boot rest") the floor kept, 0 at stage 0
  ihave HK : iprop(∃ f : Nat, floorAuth (GF := GF) γf f ∗ ⌜n = 0 → f = 0⌝) $$ [HK]
  · rcases hdb : d.db with _ | D
    · isimp only [hdb, orow_none] at HK
      iexact HK
    · isimp only [hdb, orow_some] at HK
      iunfold dsKBFZ at HK
      icases HK with ⟨-, Hf⟩
      iunfold bornFloorZ at Hf
      icases Hf with ⟨%f, Hf, %hf⟩
      iexists f; iframe Hf; ipureintro; exact hf.2.2
  imodintro
  iframe Hv Hpc
  iexists d
  iframe Hd
  iintro Hd
  iunfold dataRepB
  iexists d.removed
  iframe Hd
  isplitr; · simp only [DA.removed, optLb]; ipureintro; trivial
  isplitr; · simp only [DA.removed, optLb]; ipureintro; trivial
  isplitl [Hpv]; · simp only [DA.removed]; iexact Hpv
  isplitl [Hrow]; · iapply (recRowB_snaps g.γrc γf WLb (d := d) (d' := d.removed) rfl) $$ Hrow
  iexists n
  iframe Hn Hpf
  iexists (BornPh.rest none none)
  iframe Hv'
  isplitl [Htr]; · iExactEq Htr; rfl
  isimp only [bornModeB, BornPh.mode, dataBodyB]
  iframe Hc Hst
  isplitl [HK]
  · isimp only [show d.removed.db = none from rfl, orow_none]
    iexact HK
  -- (ledger "The born store's `ropen` arm", item 5) no backend now, beside the WAL without a record
  iexists w0'
  iframe HB0'
  ipureintro
  exact ⟨fun _ => .inl hn0, fun _ => ⟨hn0, ew ▸ hw0⟩, fun h1 => absurd (hn0.symm.trans h1) (by decide),
    fun hnr => absurd (ew ▸ hw0) hnr⟩

/-- **The unlink's `osAUnc` from the born store** (T2): code's half of the view at `rest (some (js, hs0, h))`, with
the store's invariant, gives `removeBackendDurably.spec`'s update on the store's half of the claim at `h`: the
invariant opened inside (`osAuMask`), the half lent (`bornRep_focus`); at the commit, the view at the unlink's
outcome `rmOutHoU js i h o`. -/
theorem bornRmAU (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (w0 : Robust.WalAbs) (hw0 : noRecord w0) (js : Ino)
    (hs0 h : NamesH) (i : Ino) :
    letI : GooseLocalGS GF := Robust.atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗ walBootPin γf w0 -∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest (some (js, hs0, h)) none) -∗
      osAUnc (L := Robust.atCtxD L) (osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) h)
        (rmFileOutN js (.only [go!"db"]) go!"db" i h (DFrac.own (1 : Qp).half))
        (fun o => iprop(ghostVar g.γv (1 : Qp).half (BornPh.rest (some (js, hs0, rmOutHoU js i h o)) none))) := by
  letI : GooseLocalGS GF := Robust.atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro #Hs #HB0 Hv
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, -, -⟩
  iapply osAUnc_coiter _ _ _ (iprop(ghostVar g.γv (1 : Qp).half (BornPh.rest (some (js, hs0, h)) none))) osAuMask $$ [] [Hv]
  rotate_left
  · iexact Hv
  iintro !> Hv
  unfold osAUncPre
  iintro Hnc
  imod inv_acc dataBN_sub_osAu $$ Hinv with ⟨Hi, Hcl⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases bornRep_focus c eqD L g γd γf WLb w0 hw0 js hs0 h $$ [Hrep Hv] with ⟨Hh, Hk⟩
  · iframe Hrep Hv HB0
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isplitl [Hh]
  · iexact Hh
  isplitl [Hnc]
  · iexact Hnc
  isplit
  · iintro Hh
    imod Hclose with -
    have hid : rmWinH js hs0 h → rmWinH js hs0 h := id
    imod Hk $$ %h %hid Hh with ⟨Hrep, Hv⟩
    imod Hcl $$ [Hrep] with -
    · inext; ileft; iexact Hrep
    imodintro
    iexact Hv
  · iintro %o Ho
    imod Hclose with -
    ihave Hh := rmFileOutN_claimOU js i h (DFrac.own (1 : Qp).half) o $$ Ho
    have hw : rmWinH js hs0 h → rmWinH js hs0 (rmOutHoU js i h o) := rmWinH_rmOut i o
    imod Hk $$ %(rmOutHoU js i h o) %hw Hh with ⟨Hrep, Hv⟩
    imod Hcl $$ [Hrep] with -
    · inext; ileft; iexact Hrep
    imodintro
    iexact Hv

/-- **The client's commit at the return** (T3): `db` durably gone from code's claim, the window closes
(`bornRep_close`) and the client's update commits at `d.removed`, inside the born store's invariant. -/
theorem bornFinal (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (w0 : Robust.WalAbs) (hw0 : noRecord w0) (js : Ino)
    (hs0 h : NamesH) (N : Nat) (pv : Option Nat × Option backend.Data)
    (Q : DA → Unit → IProp GF)
    (M : CoPset) (hM : M ⊆ (⊤ : CoPset) \ ↑dataBN)
    (hcur : h.cur !! go!"db" = none) (hset : ∀ nl, settledLb js hs0 nl → settledLb js h (max nl N)) :
    letI : GooseLocalGS GF := Robust.atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ notCrashed (GF := GF) -∗ dataStoreB c img eqD L g γd γf WLb -∗ □ walBootPin γf w0 -∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest (some (js, hs0, h)) none) -∗
      osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) h -∗ commitLbOr L N -∗
      ghostVar g.γpv (1 : Qp).half pv -∗
      osAUncX (L := Robust.atCtxD L) (fun d => dataAbsU (GF := GF) γd (1 : Qp).half d)
        (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half d.removed) Q M -∗
      |={⊤}=> notCrashed ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
        ghostVar g.γpv (1 : Qp).half ((none, none) : Option Nat × Option backend.Data) ∗ ∃ d, Q d () := by
  letI : GooseLocalGS GF := Robust.atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro Hnc #Hs #HB0 Hv Hh #HN Hpc Hau
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, -, -⟩
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod bornRep_close c eqD L g γd γf WLb w0 hw0 js hs0 h N pv hcur hset $$ [Hrep Hv Hh HN Hpc]
    with ⟨Hv, Hpc, %d, Hd, Hback⟩
  · iframe Hrep Hv Hh HN Hpc HB0
  ihave Hacc := osAUncX_unfold _ _ _ M $$ Hau
  unfold osAUncXPre
  imod (fupd_mask_subseteq hM) with Hmc
  imod Hacc $$ Hnc with ⟨%x0, Hα, Hnc, Hcl⟩
  icases dataAbsU_agree γd _ _ _ _ $$ Hα Hd with %hx0
  subst hx0
  iunfold dataAbsU at Hα Hd
  imod ghostVar_update_halves x0.removed γd _ _ $$ Hα Hd with ⟨Hα, Hd⟩
  icases Hcl with ⟨-, Hco⟩
  imod Hco $$ %() [Hα] with HQ
  · iunfold dataAbsU; iexact Hα
  imod Hmc with -
  imod Hclose $$ [Hd Hback] with -
  · inext; ileft
    iapply Hback
    iunfold dataAbsU; iexact Hd
  imodintro
  iframe Hnc Hv Hpc
  iexists x0; iexact HQ


end rep

section wp
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **`removeBackendDurably(cfg)` over the born store** (I-F, I-B; Data/K1 step 4 part 2; `bootstrap.go:302-320` at
the fork): on the fresh path (code's boot pin `w0` has no record: the rest arm's stage is 0), code's half of the view
at `rest none` and its call permission under the data directory; the client's update `d ↦ d.removed` commits at the
return, after the directory's fsync made the unlink durable (or at once when `db` names nothing: Go's `ENOENT` path,
`bootstrap.go:304-307`, which also covers a repeated removal). Over the low-level `removeBackendDurably.spec` (`hspec`),
under the deployment's no-error premise on the backend path and the snapshot directory (`hne`: no error, and the
unlink committed). The view is back at `rest none` (T1 `bornRep_lend`, T2 `bornRmAU`, T3 `bornFinal`). -/
theorem dataBornRemove_wp (L : GooseLocalGS GF)
    (hspec : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; EtcdGrove.removeBackendDurably.spec (GF := GF))
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (w0 : Robust.WalAbs) (hw0 : noRecord w0)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir')
    (hne : FsNoErrOn (backendPathsOf c.dd)) (M : CoPset) (hM : M ⊆ (⊤ : CoPset) \ ↑dataBN)
    (Q : DA → Unit → IProp GF) :
    letI : GooseLocalGS GF := Robust.atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        dataStoreB c img eqD L g γd γf WLb ∗ □ walBootPin γf w0 ∗
        ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗ (∃ pv : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half pv) ∗
        (∃ (R : Roots) (q : Qp), Robust.dataPin g.γR R ∗ osCallPerm (L := Robust.atCtxD L) (callKey R c.dd) q) ∗
        osAUncX (L := Robust.atCtxD L) (fun d => dataAbsU (GF := GF) γd (1 : Qp).half d)
          (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half d.removed) Q M }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.removeBackendDurably)) (Val #cfg))
    {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
        ghostVar g.γpv (1 : Qp).half ((none, none) : Option Nat × Option backend.Data) ∗ (∃ (R : Roots) (q : Qp), Robust.dataPin g.γR R ∗ osCallPerm (L := Robust.atCtxD L) (callKey R c.dd) q) ∗
        ∃ d, Q d () }} := by
  letI : GooseLocalGS GF := Robust.atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro %Φ ⟨#Hpkg, #Hz, #Hs, #HB0, Hv, ⟨%pv, Hpc⟩, ⟨%R, %q, #HpR, Hq⟩, Hau⟩ HΦ
  ihave #Hh := dataStoreB_hand c img eqD L g γd γf WLb $$ Hs
  iunfold dataHandB at Hh
  icases Hh with ⟨#Hrest, -⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨#Hos, -, -, %R', %M0, #HpR', -, #Hsi, -⟩
  icases dataPin_agreeB g.γR R' R $$ HpR' HpR with %eR
  subst eR
  ihave #Hs2 := Hs
  iunfold dataStoreB at Hs2
  icases Hs2 with ⟨#Hinv, %hst, -⟩
  obtain ⟨-, -, hfit⟩ := hst
  -- T1: the window opened, off the store at the view `rest none`
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod bornRep_lend c eqD L g γd γf WLb R' q $$ [Hrep Hv HpR Hq]
    with ⟨%js, %hs, ⟨%hen, %hck⟩, #HpJ, Hcl, Hq, Hrep, Hv⟩
  · iframe Hrep Hv HpR Hq
  imod Hclose $$ [Hrep] with -
  · inext; ileft; iexact Hrep
  imod osNames_restrictCur R' js (.only [go!"db"]) _ hs CoPset.subseteq_top $$ Hsi Hcl with ⟨Hcl, %hrc⟩
  ihave Hq := osCallPerm_congr q hck.symm $$ Hq
  imodintro
  iframe Hnc
  iapply wp_ncfupd_post _ _ rfl
  have hmem : (NameSet.only [go!"db"]).Mem go!"db" := by simp [NameSet.Mem]
  have hS := hspec cfg R' js (.only [go!"db"]) DFrac.discard q (1 : Qp).half (1 : Qp).half hs
  rw [← hdd] at hS
  rcases hen with hdb | ⟨i, hi⟩
  · -- `db` names nothing (Go's `ENOENT`, a repeated removal): no unlink; the window closes at the claim lent
    wp_apply (hS (fun _ => iprop(True)) hmem (Qp.half_add_half 1) hfit) $$ [Hq Hcl]
      as %err ⟨-, -, Hq, %herr, Hpost⟩
    · iframe Hz Hos Hsi HpJ Hq Hcl
      ileft; ipureintro; exact hdb
    have he : err = interface.nil := herr.resolve_right (fun hh => hh hne)
    icases Hpost with (⟨-, Hcl⟩ | ⟨%i', %o, %hi', -, -, -⟩)
    rotate_left
    · rw [hdb] at hi'; cases hi'
    ihave #H0 : commitLbOr L 0 $$ []
    · iunfold commitLbOr; ileft; ipureintro; rfl
    iintro Hnc
    imod bornFinal c img eqD L g γd γf WLb w0 hw0 js hs hs 0 pv Q M hM hdb
      (fun nl h => settledLb_mono (Nat.le_max_left nl 0) h) $$ Hnc Hs HB0 Hv Hcl H0 Hpc Hau with ⟨Hnc, Hv, Hpc, HQ⟩
    imodintro
    iframe Hnc
    iapply HΦ
    isplitr; · ipureintro; exact he
    iframe Hv Hpc HQ
    iexists R', q
    iframe HpR
    iapply osCallPerm_congr q hck $$ Hq
  · -- `db` names the file `i`: the unlink lent from the store, then the commit at the sync's bound
    ihave Hau1 := bornRmAU c img eqD L g γd γf WLb w0 hw0 js hs hs i $$ Hs HB0 Hv
    wp_apply (hS _ hmem (Qp.half_add_half 1) hfit) $$ [Hq Hcl Hau1]
      as %err ⟨-, -, Hq, %herr, Hpost⟩
    · iframe Hz Hos Hsi HpJ Hq Hcl
      iright; iexists i; iframe Hau1; ipureintro; exact hi
    have he : err = interface.nil := herr.resolve_right (fun hh => hh hne)
    icases Hpost with (⟨%h0, -⟩ | ⟨%i', %o, %hi', Hv, Hout, Hb⟩)
    · rw [hi] at h0; cases h0
    rw [hi] at hi'
    cases hi'
    ihave Hb := Hb $$ %hne
    icases Hb with ⟨%n, #Hn', %ho⟩
    obtain ⟨y, s, rfl, hy⟩ := ho
    ihave Hcl := rmFileOutN_claimOU js i hs _ _ $$ Hout
    have hcur' : (rmOutHoU js i hs (some (y, s))).cur !! go!"db" = none := by
      simp only [rmOutHoU, NamesH.log]
      rw [restrictN_lookup _ _ _ hmem]
      exact GMap.lookup_delete_eq _ _
    have hset' : ∀ nl, settledLb js hs nl → settledLb js (rmOutHoU js i hs (some (y, s))) (max nl n) :=
      fun nl hl => settledBelowU_rm js i hs nl (max nl n) y s hrc hl (Nat.le_max_left nl n)
        (Nat.lt_of_lt_of_le hy (Nat.le_max_right nl n))
    ihave #HN : commitLbOr L n $$ []
    · iunfold commitLbOr; iright; iexact Hn'
    iintro Hnc
    imod bornFinal c img eqD L g γd γf WLb w0 hw0 js hs (rmOutHoU js i hs (some (y, s))) n pv Q M hM hcur' hset'
      $$ Hnc Hs HB0 Hv Hcl HN Hpc Hau with ⟨Hnc, Hv, Hpc, HQ⟩
    imodintro
    iframe Hnc
    iapply HΦ
    isplitr; · ipureintro; exact he
    iframe Hv Hpc HQ
    iexists R', q
    iframe HpR
    iapply osCallPerm_congr q hck $$ Hq

end wp

/-! ### D77/P01: reset after apply, against the surviving WAL (v6.1 item 2; Data/K1 lead 16)

The probe of v6.1's "reset-after-apply" row: the fresh boot's stages (open 0 → 1, `Finalize` 1 → 2, the narrowing
2 → 3 at `Start`), the first apply's commit at stage 3 (etcd's raft loop sends a Ready's committed entries to the apply
thread before it saves the Ready's entries, `raft.go`'s `applyc <- ap` before `storage.Save`; raft hands out unstable
committed entries when storage writes are synchronous, so the first apply may commit to the backend before the first
`Save` is durable), and a crash beside **any** surviving WAL `w'` (the empty cut and the retained record of the first,
unsynced `Save`; the WAL's guard holds at both, W81, since the first record write took `bootClosed`). Outcomes:
* the applied data's row is `dbCertAt` at `w'`: strict at the retained record (`dbCertAt_saved`), at the open guard at
  the empty cut;
* `removeBackendDurably`'s window (the only reset) needs stage 0: at a WAL with a record the next generation's stage is
  3 (`dataOpenB`), and any stage beside the WAL's guard at such a WAL refutes the window (`bornWin_closed`); at the
  empty cut the reset may run, and nothing the WAL promised is lost (no record);
* a crash before the narrowing (stages 1, 2, after commits of the boot batch) leaves no record (`bootBit_noRecord`). -/

section resetProbe
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (I-B, I-F, I-W; D77) **No reset beside a WAL with a record**: the data's stage authority (any share) beside the
WAL's guard at a WAL `w` with a record admits no moved claim in the removal window (ruling (a): an open window holds
the rest claim `s.2`): the guard gives `bootClosed`, so the stage is at least 3, and only stage 0 moves the claim. -/
theorem bornWin_closed (γb : GName) (q : Qp) (n : Nat) (w : Perennial.EtcdGrove.Robust.WalAbs) (hw : ¬ noRecord w) :
    monoNatAuthOwn (GF := GF) γb q n ∗ □ (⌜¬ noRecord w⌝ → bootClosed γb) ⊢
      ⌜∀ v s u, bornWin v n s u → u = none ∨ u = some s.2⌝ := by
  iintro H
  ihave %h := bootBit_noRecord γb q n w $$ H
  ipureintro
  intro v s u hb
  have h3 : ¬ n < 3 := fun hn => hw (h hn)
  rcases Classical.em (v = none) with hv | hv
  · left; obtain ⟨hw', -⟩ := hb; subst hv; cases u <;> simp_all
  · exact .inr ((hb.2 hv).resolve_left (by omega))

/-- **P01 (a): crash after the first apply, either cut** (see the section header): from the fresh boot rest, the
three bumps, the first apply's commit at the stage it reads (`kbStageIC`), then beside any surviving WAL `w'` whose
guard the first record write's `bootClosed` gives: the applied pair's rows at `w'`, and at a retained record the
strict row and no reset window at the next generation's stage. -/
example (c : DataNU) (γf γb γpf : GName) (r : Option Nat) (D S : backend.Data) (hD : preCreateB D)
    (w' : Perennial.EtcdGrove.Robust.WalAbs) :
    monoNatAuthOwn (GF := GF) γb (1 : Qp).half 0 -∗ monoNatAuthOwn γb (1 : Qp).half 0 -∗ dsKBF c γf r D D -∗ token γpf -∗
      srvImageOn c.γ (metaIdx D) D -∗ kbStageIC c γb D S ==∗
      dbCertAt c.γ w' r D ∗ dbCertAt c.γ w' r S ∗
      (⌜¬ noRecord w'⌝ -∗ dbCertS c.γ r S ∗
        ∀ (γb' : GName) (q : Qp) (n' : Nat), monoNatAuthOwn γb' q n' -∗
          □ (⌜¬ noRecord w'⌝ → bootClosed γb') -∗ ⌜∀ v s u, bornWin v n' s u → u = none ∨ u = some s.2⌝) := by
  iintro Hs Ha HK Ht #Hi HP
  imod kbStageB_open c γf γb r D hD 0 (by omega) $$ [Ha HK] with ⟨%γc, HK, -⟩
  · iframe Ha HK
  imod kbStageB_finalize c γc γb γpf r D D 0 (by omega) $$ Hs HK Ht with ⟨Hs, HK, -⟩
  imod kbStageB_narrow c γc γb r D D $$ Hs HK Hi Hi with ⟨Hs, HK, #Hc⟩
  -- the first apply's commit, at stage 3 (strict)
  imod kbStageB_step c γc γb r D D S $$ HK HP with HK
  -- the first record write took `bootClosed`: the WAL's guard at every surviving cut
  ihave #Hw : □ (⌜¬ noRecord w'⌝ → bootClosed γb) $$ []
  · iintro !> -; iexact Hc
  ihave #Hlaw := kbStageB_atLaw c γc γb r w' $$ Hw
  icases Hlaw $$ %D %S HK with ⟨-, #HD, #HS, -⟩
  imodintro
  iframe HD HS
  iintro %hw
  isplitr
  · iapply (dbCertAt_saved c.γ hw r S).1 $$ HS
  iintro %γb' %q %n' Ha' #Hw'
  iapply bornWin_closed γb' q n' w' hw $$ [Ha']
  iframe Ha' Hw'

/-- **P01 (b): crash before the narrowing** (stage 1 or 2, any commits of the boot batch): the WAL's guard leaves no
record at any surviving cut, so the next generation starts at the boot rest (stage 0) and the reset may run, and the
payload's rows are at the open guard there. -/
example (c : DataNU) (γf γc γb : GName) (r : Option Nat) (Dl Dn : backend.Data) (n : Nat) (hn : n < 3)
    (w' : Perennial.EtcdGrove.Robust.WalAbs) :
    monoNatAuthOwn (GF := GF) γb (1 : Qp).half n -∗ kbStageB c γc γb r Dl Dn -∗ floorRowB γf γc -∗
      □ (⌜¬ noRecord w'⌝ → bootClosed γb) -∗ ⌜noRecord w'⌝ ∗ dsKBP c.γ (noRecord w') r Dl Dn := by
  iintro Ha HK Hr #Hw
  ihave %h := bootBit_noRecord γb _ n w' $$ [Ha]
  · iframe Ha Hw
  icases kbStageB_crash c γf γc γb r Dl Dn w' $$ HK Hr Hw with ⟨HK, -⟩
  iframe HK
  ipureintro; exact h hn

end resetProbe

end Skel
end etcd_dist
end EtcdGrove
end Perennial
