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
    (hb : bornWin (some (js, hs0, h)) n s u) : u = some h ∧ s = (js, hs0) ∧ n = 0 := by
  obtain ⟨hw, hn⟩ := hb
  have hn0 := hn (by simp)
  cases u with
  | none => simp at hw
  | some hw' =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨h1, h2, h3⟩ := hw
    exact ⟨by rw [h3], by rw [← h1, ← h2], hn0⟩

theorem bornWin_some_none {n : Nat} {x : Ino × NamesH × NamesH} {s : Ino × NamesH} :
    ¬ bornWin (some x) n s none := by
  rintro ⟨hw, -⟩; simp at hw

theorem bornWin_lent {n : Nat} (hn : n = 0) (s : Ino × NamesH) (h : NamesH) :
    bornWin (some (s.1, s.2, h)) n s (some h) := ⟨by simp, fun _ => hn⟩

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
        (d.db = none → hs.cur !! go!"db" = none)⌝ := by
  iintro H
  iunfold dbRowP at H
  iunfold dbRowP
  cases hdb : d.db with
  | none =>
    isimp only [hdb, orow_none] at H
    icases H with %h
    isimp only [orow_none]
    isplitr; · ipureintro; exact h
    ipureintro; exact ⟨.inl h, fun _ => h⟩
  | some D =>
    isimp only [hdb, orow_some] at H
    icases H with ⟨%i, %hi, Hf, Hc⟩
    isimp only [orow_some]
    isplitl [Hf Hc]
    · iexists i; iframe Hf Hc; ipureintro; exact hi
    ipureintro; exact ⟨.inr ⟨i, hi⟩, fun h => by cases h⟩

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
    (y : NamesH) : lvlRow L j h0 child (some x) ⊢ lvlRow L j h0 child (some (x.1, y)) := by
  unfold lvlRow
  simp only [orow_some, Option.toList_some, List.map_cons, List.map_nil]
  iintro ⟨%hp, Hn, Ht, Hs⟩
  iframe Hn Ht Hs
  ipureintro; exact ⟨hp.1, hp.2.1, fun h => by cases h⟩

/-- The data root's rights depend on the snapshot directory only through its directory. -/
theorem dataRootCBw_some_fst (c : DataNU) (L : GooseLocalGS GF) (R : Roots) (x : Ino × NamesH) (y : NamesH) :
    dataRootCBw c L R (some x) ⊢ dataRootCBw c L R (some (x.1, y)) := by
  unfold dataRootCBw
  simp only [orow_some]
  iintro ⟨%jd, Hp, Hs⟩
  iexists jd; iframe Hp Hs

/-- **T1, the window opened** (`v : none → some (js, hs, hs)`): at the view `none` the claim on `db` is whole; code
takes half, the stage 0 (`hn`, from the fresh path's guard). Code's call permission (`callKey R' c.dd`) refutes a
missing snapshot directory; code gets the snapshot directory's path (`snapPathOfRootU`) and the call key's equality. -/
theorem restCB_lend (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (o : Prop) (n : Nat) (hn : n = 0)
    (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (γR γM : GName) (d : DA) (R' : Roots) (q : Qp) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    restCB c eqD o (bornWin none n) Rm L γR γM d ∗ Robust.dataPin γR R' ∗
        osCallPerm (L := Robust.atCtxD L) (callKey R' c.dd) q ⊢
      ∃ (js : Ino) (hs : NamesH), ⌜(hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i)) ∧
          callKey R' (config.snapDirOf c.dd) = callKey R' c.dd⌝ ∗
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
  isplitr; · ipureintro; exact ⟨hcur.1, hck⟩
  iframe HpJ Hc1 Hq
  iunfold restCB
  isplitr; · ipureintro; exact hpr
  iexists R, jd, hd, om, some s, M, E
  iframe HpR HpM Hl0 Hl1 Hroot
  isplitr; · ipureintro; exact hf
  isimp only [orow_some]
  iexists some s.2, nl
  iframe Hcl Hsp Hdbr Hraw
  isplitr; · ipureintro; exact ⟨bornWin_lent hn s s.2, hss⟩
  isplitl [Hqc]
  · iunfold snapCallCB
    isplitr; · ipureintro; exact hsc
    iexists qc; iexact Hqc
  iunfold rmWinRow
  isimp only [orow_some]
  iframe Hc2
  ipureintro; exact rmWinH_refl _ _

/-- **T2, the unlink's step on the window** (the AU's body): at the view `some (js, hs0, h)` the store's half of the
claim is at code's `h`; it comes back at any claim that keeps the window's law from the rest claim. -/
theorem restCB_winFocus (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (o : Prop) (n : Nat)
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
  obtain ⟨rfl, rfl, hn0⟩ := bornWin_some_eq hW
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
  isplitr; · ipureintro; exact ⟨bornWin_lent hn0 (js, hs0) h', hss⟩
  iunfold rmWinRow
  isimp only [orow_some]
  iframe Hh'
  ipureintro; exact hh' hr

/-- **T3, the window closed** (`v : some (js, hs0, h) → none`, the data at `d.removed`): code's half back at a claim
with no `db`, settled below the larger of the store's commit bound and code's `N`: the claim whole at `h`, the `db` row
at `d.removed` (no file), the removal row's live form at `d.removed` (no `db`: no floor). -/
theorem restCB_close (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (o : Prop) (n : Nat)
    (WLb : Nat → IProp GF) (L : GooseLocalGS GF) (γR γM : GName) (d : DA) (js : Ino) (hs0 h : NamesH) (N : Nat)
    (hcur : h.cur !! go!"db" = none) (hset : ∀ nl, settledLb js hs0 nl → settledLb js h (max nl N)) :
    restCB c eqD o (bornWin (some (js, hs0, h)) n) (rmLiveB WLb d) L γR γM d ∗
        osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) h ∗ commitLbOr L N ⊢
      restCB c eqD o (bornWin none n) (rmLiveB WLb d.removed) L γR γM d.removed := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨H, Hh, #HN⟩
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd, %hd, %om, %os, %M, %E, %hf, #HpR, #HpM, Hl0, Hl1, Hos, Hroot⟩
  rcases os with _ | s
  · isimp only [orow_none] at Hos
    icases Hos with ⟨%hME, -⟩
    exact absurd (hME.2.2 (js, hs0)) bornWin_some_none
  isimp only [orow_some] at Hos
  icases Hos with ⟨%u, %nl, ⟨%hW, %hss⟩, #Hcl, #Hsp, Hsc, Hdbn, -, Hraw⟩
  obtain ⟨rfl, rfl, hn0⟩ := bornWin_some_eq hW
  iunfold rmWinRow at Hdbn
  isimp only [orow_some] at Hdbn
  icases Hdbn with ⟨-, Hh2⟩
  ihave Hw := (osNames_halvesB L js (.only [go!"db"]) h).2 $$ [Hh Hh2]
  · iframe Hh Hh2
  ihave #HN' := commitLbOr_max L nl N $$ [Hcl HN]
  · iframe Hcl HN
  ihave Hraw := snapCrash.snapDirRawM_monoRm R (config.snapDirOf c.dd) c.γsd (fun _ _ => iprop(True))
    (rmLiveB WLb d) (rmLiveB WLb d.removed) M E $$ [] Hraw
  · iintro !> %k Hk
    iapply rmLiveB_mono WLb d d.removed (fun _ _ D hD => by simp [DA.removed] at hD) k $$ Hk
  ihave Hl1 : orow om (fun m => lvlRow L m.1 m.2 go!"snap" (some (js, h))) iprop(emp) $$ [Hl1]
  · rcases om with _ | m
    · isimp only [orow_none] at Hl1
      isimp only [orow_none]
      iexact Hl1
    · isimp only [orow_some] at Hl1
      isimp only [orow_some]
      iapply lvlRow_some_fst L m.1 m.2 go!"snap" (js, hs0) h $$ Hl1
  ihave Hroot := dataRootCBw_some_fst c L R (js, hs0) h $$ Hroot
  iunfold restCB
  isplitr; · ipureintro; simp [DA.removed]
  iexists R, jd, hd, om, some (js, h), M, E
  isplitr
  · ipureintro
    refine ⟨hf.1, fun hom => absurd (hf.2.1 hom) (by simp), fun _ => by simp, fun j D' hj => ?_, fun k h1 h2 => ?_⟩
    · exact hf.2.2.2.1 j D' (by simpa [DA.removed] using hj)
    · simpa [DA.removed] using hf.2.2.2.2 k h1 h2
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

end Skel
end etcd_dist
end EtcdGrove
end Perennial
