/- Lean-first (no Rocq counterpart).

**The data directory at rest across a crash** (H7-restcrash, `I_comp_restCrash`, 2026-12-09): the idle rows `dataIdle`
of a generation `L` that never ran (a crash at rest: the member's slot held its disk and crashed before booting) give
the same rows at the next generation `L'`, at the same abstract state (a crash at rest changes nothing: `d.pend =
none`), with the carry moved along. No credit: the snapshot directory is held raw at rest (`snapCrash.snapDirRaw`,
option 1 of the restcrash credit finding), so its crash `snapDirRaw_crash` opens no invariant.

* `dataIdle_crash_born`: a born member's idle rows (`dataIdleBorn`): the spine `member/snap` durable
  (`osSpineDur_crash`), the name `db` at the backend file (`nameCrash_crash`) and the settled file
  (`fileHoldsMDurS_crash`; the torn `init` refuted by the carry's `dbLive`), the snapshot directory raw
  (`snapDirRaw_crash`, its new generation's claims from `dataSnapOpen`), as `dataBody_crash_run` at `o = false` but
  from the rest's rows.

Defs tier: definitions and lemmas (no `wp_proof`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataCrash

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend

section restCrash
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **A born member's data directory at rest crosses a crash** (see the file header), credit-free: from the crash
rest, the old and new generations' shared invariants at `c.R`, the new generation's whole claims `Js`, T7's
`snapDirKept`, `dataSnapNew`'s claims and `dataBodyCrashAt`'s pure premises, the idle rows and the carry at `d` give
them at the next generation, the backend file and the snapshot directory's kept files taken from the crash rest. -/
theorem dataIdle_crash_born (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (Js : List Ino) (c : DataN) (cl : DataCl GF) (d : DataAbs)
    (hfs : ∃ cx, theFs GF = some cx) (hV2 : V'.2 = []) (hw : TreeWf c.R V'.now)
    (hJs : ∀ jd, (c.dd, jd) ∈ c.R → jd ∈ Js ∧ ∀ jm, V'.now.entry jd go!"member" = some (.dir jm) → jm ∈ Js)
    (hlk : ∀ jd jm J, (c.dd, jd) ∈ c.R → V'.now.entry jd go!"member" = some (.dir jm) →
      V'.now.entry jm go!"snap" = some (.dir J) → lookupH c.R V' (config.snapDirOf c.dd) = some (.dir J))
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hfit : ∀ i, PathFits (snap.snapDBPath (config.snapDirOf c.dd) i))
    (hD : ∀ jd, (c.dd, jd) ∈ c.R → ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i)) :
    ⊢ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D tt V' -∗
      osSharedInv (L := atCtxD L) c.R -∗ osSharedInv (L := atCtxD L') c.R -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      snapCrash.snapDirKept (hG := ⟨G, atCtxD L⟩) c.R V' (config.snapDirOf c.dd) -∗ dataSnapNew L' c V' -∗
      dataIdle L c cl true d -∗ dataCarry L c cl true d ={⊤}=∗
      ∃ D' : List Ino, dataIdle L' c cl true d ∗ dataCarry L' c cl true d ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D' ++ D) tt V' := by
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  iintro Hr #Hsi #Hsi' HJs Hkept Hsn Hidle Hcar
  iunfold dataIdle at Hidle
  icases Hidle with ⟨%hpend, Hidle⟩
  isimp only [↓reduceIte] at Hidle
  iunfold dataIdleBorn at Hidle
  icases Hidle with ⟨%jd, %J, %i0, %D0, %hj, #Hsp, Hdn, Hcall, Hbk, Hraw⟩
  obtain ⟨hrd, hD0⟩ := hj
  -- the carry: the backend live
  iunfold dataCarry at Hcar
  isimp only [↓reduceIte] at Hcar
  icases Hcar with ⟨⟨#Hborn, %D1, %hD1, HKB⟩, ⟨%x, Hx, %hx⟩, HsC⟩
  obtain ⟨hD1, hlive⟩ := hD1
  rw [hD0] at hD1
  obtain rfl : D1 = D0 := (Option.some.inj hD1).symm
  -- the spine `member/snap`, durable
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') D tt V' c.R ⊤ (by simp) [go!"member", go!"snap"] jd J
    $$ Hsi Hr Hsp with ⟨%hwk, Hr⟩
  obtain ⟨jm, h1, h2⟩ := walk_two hwk
  have tDm : WalFs.TDesc V'.now jd jm := .step jd _ jm .refl h1
  have tDJ : WalFs.TDesc V'.now jd J := .step jm _ J tDm h2
  -- the name `db` and the backend file
  iunfold dataDbNameW at Hdn
  icases Hdn with ⟨-, %h, %hcur, Hn, #Hnc⟩
  imod nameCrash_crash Q (atCtxD L) (atCtxD L') D tt V' c.R J go!"db" (DFrac.own 1) h (durNamed i0) ⊤ (by simp)
    $$ Hsi Hr Hn Hnc with ⟨%hdb, Hr, -⟩
  unfold durNamed at hdb
  have hi0 : i0 ∉ D := fun hm => hD jd hrd i0 hm J _ tDJ hdb
  ihave Hf : iprop(bbolt.fileHoldsMDurS (hG := ⟨G, atCtxD L⟩) i0 D1) $$ [Hbk]
  · iunfold dataBkLeft at Hbk
    icases Hbk with (Hs | Hci)
    · iexact Hs
    iunfold bbolt.fileHoldsMDurCI at Hci
    icases Hci with (Hc | ⟨%h0, -⟩)
    · iapply bbolt.fileHoldsMDurC_S (hG := ⟨G, atCtxD L⟩) $$ Hc
    · iexfalso; ipureintro; exact dbLive_ne hlive h0
  ihave Hf := bbolt.fileHoldsMDurS_dur (hG := ⟨G, atCtxD L⟩) i0 D1 $$ Hf
  icases fileHoldsMDurS_crash Q (atCtxD L) (atCtxD L') D tt V' i0 hi0 ⟨J, go!"db", hdb⟩ D1 $$ Hr Hf
    with ⟨Hf, Hr⟩
  -- the snapshot directory: the new generation's claims
  have hlkJ := hlk jd jm J hrd h1 h2
  iunfold dataSnapNew at Hsn
  icases Hsn with (%hno | ⟨%J', %hJ', Hio, HJn⟩)
  · iexfalso; ipureintro; exact hno J hlkJ
  rw [hlkJ] at hJ'
  simp only [Option.some.injEq, Node.dir.injEq] at hJ'
  subst hJ'
  obtain ⟨hjd, hJm⟩ := hJs jd hrd
  have hjm' : jm ≠ jd := named_ne_root hw hrd h1
  icases bigSepL_take hjd $$ HJs with ⟨Hjd, HJs⟩
  icases bigSepL_take ((List.mem_erase_of_ne hjm').2 (hJm jm h1)) $$ HJs with ⟨Hjm, -⟩
  imod dataSnapOpen L' c V' hV2 jd jm J hrd h1 h2 hsd hfit nec $$ Hsi' Hjd Hjm Hio HJn
    with ⟨-, -, #Hsp', Hown, Hslots, HdbN, Hcall'⟩
  have hDs : ∀ x ∈ i0 :: D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x) := by
    intro x hx i
    rcases List.mem_cons.1 hx with rfl | h
    · exact file_ne_of_ne hw hdb (.inr (snapDBName_ne_db i).symm)
    · exact hD jd hrd x h J _ tDJ
  have hDt : ∀ x ∈ i0 :: D, V'.now.entry J go!".touch" ≠ some (.file x) := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | h
    · exact file_ne_of_ne hw hdb (.inr (by decide))
    · exact hD jd hrd x h J _ tDJ
  ihave #Hk : iprop(snapCrash.snapDirKeptF (hG := ⟨G, atCtxD L⟩) c.R V' (config.snapDirOf c.dd)) $$ [Hkept]
  · irevert Hkept; unfold snapCrash.snapDirKept; rw [backend.onFs_some hcx]; iintro #Hkept; iexact Hkept
  -- the snapshot directory, raw, across the crash (no credit)
  imod snapCrash.snapDirRaw_crash (nec := nec) Q (atCtxD L) (atCtxD L') (i0 :: D) tt V' hV2 c.R J
      (config.snapDirOf c.dd) c.γd (dataImg (hG := ⟨G, atCtxD L⟩) c cl) (dataImg (hG := ⟨G, atCtxD L'⟩) c cl)
      (fun i : w64 => monoNatLbOwn c.γrm (uint.nat i + 1)) (fun i : w64 => monoNatLbOwn c.γrm (uint.nat i + 1)) hlkJ hDs hDt $$ Hraw Hsi [] [] Hk Hr Hown Hslots
      with ⟨%D4, Hraw', Hr⟩
  · iintro !> %j H; iexact H
  · iintro !> %j %Dt H; unfold dataImg; iexact H
  -- the new generation's name `db`
  imod dataDbNameFresh L' V' hV2 J i0 hdb hfs $$ HdbN with Hdn'
  imodintro
  iexists D4 ++ [i0]
  isplitl [Hsp' Hdn' Hcall' Hf Hraw']
  · unfold dataIdle dataIdleBorn
    simp only [↓reduceIte]
    isplitr; · ipureintro; exact hpend
    iexists jd, J, i0, D1
    isplitr; · ipureintro; exact ⟨hrd, hD0⟩
    iframe Hsp' Hdn' Hcall' Hraw'
    unfold dataBkLeft; ileft; iexact Hf
  isplitl [Hborn HKB Hx HsC]
  · iapply dataCarry_born L L' c cl (d := d) (d' := d) rfl hD0 hlive x hx.1
    iframe Hborn HKB Hx HsC
  simp only [List.append_assoc, List.singleton_append]; iexact Hr

/-- **A fresh member's data directory at rest crosses a crash, `member/snap` absent** (the fresh-rows lemma's arms 1-2,
H7-restcrash 2026-12-09, for `I_comp_restCrash`'s `.fresh`): the idle rows `dataIdleFresh` at `L` (the data directory's
whole claim at the settled `h`, and at `member` present the member directory's at `hm`, with `member/snap` absent) give
the same rows at `L'` at the same `db` `o`: the old claims settled, so the crash keeps every name they hold
(`crashRest_region'` at the free `osCommitLb 0`, `namesSettled`); the new generation's whole claims are taken from `Js`
(the WAL area's crash gives them, `memberWal_crashLeft`'s `bootRest`), each probe's file from the crash rest
(`touch_crash`). Nothing of the data directory's call permission is used: the caller keeps it whole. In the third arm
(`member/snap` present) nothing is taken and the rows the crash needs come back (the durable spine, the claim on `db`
and its file, the snapshot directory raw), for `dataIdleFresh_crash3`. -/
theorem dataIdleFresh_crash12 (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (Js : List Ino) (c : DataN) (cl : DataCl GF) (o : Option backend.Data)
    (hV2 : V'.2 = []) (hw : TreeWf c.R V'.now)
    (hJs : ∀ jd, (c.dd, jd) ∈ c.R → jd ∈ Js ∧ ∀ jm, V'.now.entry jd go!"member" = some (.dir jm) → jm ∈ Js)
    (hD : ∀ jd, (c.dd, jd) ∈ c.R → ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i)) :
    ⊢ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D tt V' -∗
      osSharedInv (L := atCtxD L) c.R -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      dataIdleFresh L c cl o ={⊤}=∗
      (∃ D' : List Ino, dataIdleFresh L' c cl o ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D' ++ D) tt V') ∨
      (crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D tt V' ∗
        ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) ∗
        ∃ (jd js : Ino) (hs : NamesH) (blank : Bool), ⌜(c.dd, jd) ∈ c.R ∧ namesSettled js hs⌝ ∗
          osSpineDur (hG := ⟨G, atCtxD L⟩) jd [go!"member", go!"snap"] js ∗
          osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own 1) hs ∗ dataSnapDbIdle L hs blank o ∗
          snapCrash.snapDirRawNA (hG := ⟨G, atCtxD L⟩) c.R (config.snapDirOf c.dd)) := by
  iintro Hr #Hsi HJs Hidle
  iunfold dataIdleFresh at Hidle
  icases Hidle with ⟨%jd, %h, %blank, %hjd, %hnI, Ht, Hm⟩
  obtain ⟨hrd, hset⟩ := hjd
  have hJd := hJs jd hrd
  imod (osCommitLb_zero (L := atCtxD L)) with #Hlb
  icases Hm with (⟨Hjd0, %hm0⟩ | ⟨%jm, %hm, %hjm, Hmi⟩)
  · -- arm 1: no `member`
    ihave Htp : iprop(⌜h.cur !! go!".touch" = none ∨ ∃ i, h.cur !! go!".touch" = some (.file i)⌝) $$ [Ht]
    · iunfold touchLeft at Ht
      icases Ht with (%ht | ⟨%i, %ht, -⟩)
      · ipureintro; exact .inl ht
      · ipureintro; exact .inr ⟨i, ht⟩
    icases Htp with %htp
    ihave Hcl : osClaims (atCtxD L) [((jd, NameSet.except [], h), DFrac.own 1)] $$ [Hjd0]
    · iunfold osClaims
      iapply BigSepL.bigSepL_cons.2
      isplitl [Hjd0]; · iexact Hjd0
      iapply BigSepL.bigSepL_nil.2; iempintro
    imod crashRest_region' Q (atCtxD L) (atCtxD L') D tt V' c.R _ 0 ⊤ (by simp) $$ Hsi Hr Hcl Hlb
      with ⟨%hRC, Hr, -⟩
    obtain ⟨K, -, -, hK3⟩ := hRC
    have eD : ∀ b, V'.now.entry jd b = h.cur !! b := fun b =>
      (hK3 (jd, NameSet.except [], h) (by simp) b (by simp [NameSet.Mem])).trans (hset K b)
    icases bigSepL_take hJd.1 $$ HJs with ⟨Hjd, -⟩
    icases touch_crash Q (atCtxD L) (atCtxD L') D tt V' jd (namesOf V' jd (.except [])) (namesOf_except_cur' V' jd _)
      (by rw [eD]; exact htp) (fun i hi => hD jd hrd i hi jd _ .refl) $$ Hr with ⟨%D1, %hD1, Ht1, Hr⟩
    imodintro
    ileft
    iexists D1
    iframe Hr
    iunfold dataIdleFresh
    iexists jd, namesOf V' jd (.except []), blank
    isplitr; · ipureintro; exact ⟨hrd, namesOf_nil_settled V' hV2 jd _⟩
    isplitr; · ipureintro; intro b hb; rw [namesOf_except_cur', eD] at hb; exact hnI b hb
    iframe Ht1
    ileft; iframe Hjd; ipureintro; exact ⟨by rw [namesOf_except_cur', eD]; exact hm0.1, hm0.2.1, hm0.2.2⟩
  iunfold dataMemberIdle at Hmi
  icases Hmi with ⟨%hnM, Htm, Hs⟩
  icases Hs with (⟨Hjd0, Hjm0, %hs0⟩ | Hs3)
  rotate_left
  · -- arm 3: its crash-relevant rows given back
    icases Hs3 with ⟨%js, %hs, ⟨-, %hss⟩, -, #Hsp, -, Hdbn, Hdbi, Hna⟩
    imodintro
    iright
    iframe Hr HJs
    iexists jd, js, hs, blank
    isplitr; · ipureintro; exact ⟨hrd, hss⟩
    iframe Hsp Hdbn Hdbi Hna
  -- arm 2: `member` at `jm`, no `member/snap`
  ihave Htp : iprop(⌜h.cur !! go!".touch" = none ∨ ∃ i, h.cur !! go!".touch" = some (.file i)⌝) $$ [Ht]
  · iunfold touchLeft at Ht
    icases Ht with (%ht | ⟨%i, %ht, -⟩)
    · ipureintro; exact .inl ht
    · ipureintro; exact .inr ⟨i, ht⟩
  icases Htp with %htp
  obtain ⟨hjm1, hsetm⟩ := hjm
  ihave Hcl : osClaims (atCtxD L) [((jd, NameSet.except [], h), DFrac.own 1), ((jm, NameSet.except [], hm), DFrac.own 1)]
      $$ [Hjd0 Hjm0]
  · iunfold osClaims
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hjd0]; · iexact Hjd0
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hjm0]; · iexact Hjm0
    iapply BigSepL.bigSepL_nil.2; iempintro
  imod crashRest_region' Q (atCtxD L) (atCtxD L') D tt V' c.R _ 0 ⊤ (by simp) $$ Hsi Hr Hcl Hlb
    with ⟨%hRC, Hr, -⟩
  obtain ⟨K, -, -, hK3⟩ := hRC
  have eD : ∀ b, V'.now.entry jd b = h.cur !! b := fun b =>
    (hK3 (jd, NameSet.except [], h) (by simp) b (by simp [NameSet.Mem])).trans (hset K b)
  have eM : ∀ b, V'.now.entry jm b = hm.cur !! b := fun b =>
    (hK3 (jm, NameSet.except [], hm) (by simp) b (by simp [NameSet.Mem])).trans (hsetm K b)
  have hem : V'.now.entry jd go!"member" = some (.dir jm) := by rw [eD]; exact hjm1
  have hjmd : jm ≠ jd := named_ne_root hw hrd hem
  have tDm : WalFs.TDesc V'.now jd jm := .step jd _ jm .refl hem
  icases bigSepL_take hJd.1 $$ HJs with ⟨Hjd, HJs⟩
  icases bigSepL_take ((List.mem_erase_of_ne hjmd).2 (hJd.2 jm hem)) $$ HJs with ⟨Hjm, -⟩
  icases touch_crash Q (atCtxD L) (atCtxD L') D tt V' jd (namesOf V' jd (.except [])) (namesOf_except_cur' V' jd _)
    (by rw [eD]; exact htp) (fun i hi => hD jd hrd i hi jd _ .refl) $$ Hr with ⟨%D1, %hD1, Ht1, Hr⟩
  ihave Htpm : iprop(⌜hm.cur !! go!".touch" = none ∨ ∃ i, hm.cur !! go!".touch" = some (.file i)⌝) $$ [Htm]
  · iunfold touchLeft at Htm
    icases Htm with (%ht | ⟨%i, %ht, -⟩)
    · ipureintro; exact .inl ht
    · ipureintro; exact .inr ⟨i, ht⟩
  icases Htpm with %htpm
  icases touch_crash Q (atCtxD L) (atCtxD L') (D1 ++ D) tt V' jm (namesOf V' jm (.except []))
    (namesOf_except_cur' V' jm _) (by rw [eM]; exact htpm) (fun i hi => by
      rcases List.mem_append.1 hi with h | h
      · exact file_ne_of_ne hw (hD1 i h) (.inl hjmd.symm)
      · exact hD jd hrd i h jm _ tDm) $$ Hr with ⟨%D2, %hD2, Ht2, Hr⟩
  imodintro
  ileft
  iexists D2 ++ D1
  rw [List.append_assoc]
  iframe Hr
  iunfold dataIdleFresh
  iexists jd, namesOf V' jd (.except []), blank
  isplitr; · ipureintro; exact ⟨hrd, namesOf_nil_settled V' hV2 jd _⟩
  isplitr; · ipureintro; intro b hb; rw [namesOf_except_cur', eD] at hb; exact hnI b hb
  iframe Ht1
  iright; iexists jm, namesOf V' jm (.except [])
  isplitr; · ipureintro; exact ⟨by rw [namesOf_except_cur', eD]; exact hjm1, namesOf_nil_settled V' hV2 jm _⟩
  iunfold dataMemberIdle
  isplitr; · ipureintro; intro b hb; rw [namesOf_except_cur', eM] at hb; exact hnM b hb
  iframe Ht2
  ileft; iframe Hjd Hjm; ipureintro; exact ⟨by rw [namesOf_except_cur', eM]; exact hs0.1, hs0.2.1, hs0.2.2⟩

/-- The fresh idle rows name the data directory's root. -/
theorem dataIdleFresh_root (L : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (o : Option backend.Data) :
    dataIdleFresh L c cl o ⊢ ⌜∃ jd, (c.dd, jd) ∈ c.R⌝ ∗ dataIdleFresh L c cl o := by
  iintro H
  iunfold dataIdleFresh at H
  icases H with ⟨%jd, %h, %blank, %hjd, %hn, Ht, Hm⟩
  isplitr; · ipureintro; exact ⟨jd, hjd.1⟩
  iunfold dataIdleFresh
  iexists jd, h, blank
  isplitr; · ipureintro; exact hjd
  isplitr; · ipureintro; exact hn
  iframe Ht Hm

/-- **A fresh member's data directory at rest crosses a crash, `member/snap` present** (the fresh-rows lemma's arm 3,
H7-restcrash 2026-12-09): from `dataIdleFresh_crash12`'s third disjunct (the durable spine `member/snap` at `js`, the
settled claim on `db` and its file, the snapshot directory raw less its authority) with the new generation's whole
claims `Js` and the snapshot directory's rights `dataSnapOwnJ` (the data directory's whole call permission: the
directory's spine is durable, so compLeftRows' (α) takes the spine instead), the made idle arm at `L'`, with the
spine. The spine resolves at the crashed tree (`osSpineDur_crash`), so the snapshot directory is kept
(`snapDirKeptR_of`); the `db` file crosses in its own form (`fileInitC_crash`, `fileHoldsMDurC_crash`,
`fileHoldsMDurS_crash`); the raw snapshot directory crosses at an authority allocated empty here
(`snapDirRaw_joinNA`, `snapDirRaw_crash` at no images, `snapDirRaw_splitNA`). The arm's records of the data and member
directories' names (`h`, `hm`) are not tied to its claims (which are on the path's complements), so the new ones are
the settled records of the path's names. -/
theorem dataIdleFresh_crash3 (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (Js : List Ino) (c : DataN) (cl : DataCl GF) (o : Option backend.Data)
    (jd js : Ino) (hs : NamesH) (blank : Bool)
    (hrd : (c.dd, jd) ∈ c.R) (hss : namesSettled js hs)
    (hfs : ∃ cx, theFs GF = some cx) (hV2 : V'.2 = []) (hw : TreeWf c.R V'.now)
    (hJs : ∀ jm J, V'.now.entry jd go!"member" = some (.dir jm) → V'.now.entry jm go!"snap" = some (.dir J) →
      jd ∈ Js ∧ jm ∈ Js ∧ J ∈ Js)
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hfit : ∀ i, PathFits (snap.snapDBPath (config.snapDirOf c.dd) i))
    (hD : ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i)) :
    ⊢ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D tt V' -∗
      osSharedInv (L := atCtxD L) c.R -∗ osSharedInv (L := atCtxD L') c.R -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      dataSnapOwnJ L' c -∗
      osSpineDur (hG := ⟨G, atCtxD L⟩) jd [go!"member", go!"snap"] js -∗
      osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own 1) hs -∗ dataSnapDbIdle L hs blank o -∗
      snapCrash.snapDirRawNA (hG := ⟨G, atCtxD L⟩) c.R (config.snapDirOf c.dd) ={⊤}=∗
      ∃ D' : List Ino, dataIdleFresh L' c cl o ∗
        osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D' ++ D) tt V' := by
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  iintro Hr #Hsi #Hsi' HJs Hown #Hsp Hdbn Hdbi Hna
  imod osSharedInv_rootsOk (L := atCtxD L) c.R (E := ⊤) (by simp) $$ Hsi with %hRok
  -- the spine, at the crashed tree
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') D tt V' c.R ⊤ (by simp) [go!"member", go!"snap"] jd js
    $$ Hsi Hr Hsp with ⟨%hwk, Hr⟩
  obtain ⟨jm, h1, h2⟩ := memberCrash.walk_two hwk
  have tDm : WalFs.TDesc V'.now jd jm := .step jd _ jm .refl h1
  have tDJ : WalFs.TDesc V'.now jd js := .step jm _ js tDm h2
  obtain ⟨-, -, -, hdm, hdJ, hmJ⟩ := memberCrash.spineDirs hw hrd h1 h2
  ihave #Hpd : osPathDur (hG := ⟨G, atCtxD L⟩) c.R (config.snapDirOf c.dd) js $$ []
  · iunfold osPathDur
    iexists c.dd, jd, [go!"member", go!"snap"]
    isplitr
    · ipureintro
      refine ⟨hRok, hrd, ?_, hsd⟩
      intro c' hc
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hc
      rcases hc with rfl | rfl
      · exact memberCrash.nameOk_member
      · exact bootSnap.nameOk_snap
    iexact Hsp
  imod memberCrash.osPathDur_lookup Q (atCtxD L) (atCtxD L') D tt V' c.R ⊤ (by simp) _ js $$ Hsi Hr Hpd
    with ⟨%hJ, Hr⟩
  ihave #Hkr := memberCrash.snapDirKeptR_of (atCtxD L) c.R V' _ js hJ $$ Hpd
  -- the name `db`, settled, as the crash keeps it
  imod (osCommitLb_zero (L := atCtxD L)) with #Hlb
  ihave Hcl : osClaims (atCtxD L) [((js, NameSet.only [go!"db"], hs), DFrac.own 1)] $$ [Hdbn]
  · iunfold osClaims
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hdbn]; · iexact Hdbn
    iapply BigSepL.bigSepL_nil.2; iempintro
  imod crashRest_region' Q (atCtxD L) (atCtxD L') D tt V' c.R _ 0 ⊤ (by simp) $$ Hsi Hr Hcl Hlb
    with ⟨%hRC, Hr, -⟩
  obtain ⟨K, -, -, hK3⟩ := hRC
  have eDb : V'.now.entry js go!"db" = hs.cur !! go!"db" :=
    (hK3 (js, NameSet.only [go!"db"], hs) (by simp) go!"db" (by simp [NameSet.Mem])).trans (hss K go!"db")
  -- the new generation's claims and the snapshot directory's rights
  obtain ⟨hjd, hjm, hjJ⟩ := hJs jm js h1 h2
  icases bigSepL_take hjd $$ HJs with ⟨Hjd, HJs⟩
  icases bigSepL_take ((List.mem_erase_of_ne (Ne.symm hdm)).2 hjm) $$ HJs with ⟨Hjm, HJs⟩
  icases bigSepL_take ((List.mem_erase_of_ne (Ne.symm hmJ)).2 ((List.mem_erase_of_ne (Ne.symm hdJ)).2 hjJ)) $$ HJs
    with ⟨HJ, -⟩
  imod dataSnapOpen L' c V' hV2 jd jm js hrd h1 h2 hsd hfit nec $$ Hsi' Hjd Hjm Hown HJ
    with ⟨Hjd', Hjm', #Hsp', Hdo, Hslots, HdbN, Hcall'⟩
  -- the `db` file
  ihave Hdb : iprop(|={⊤}=> ∃ Dd : List Ino,
      ⌜∀ x ∈ Dd ++ D, (∀ i, V'.now.entry js (snap.snapDBName i) ≠ some (.file x)) ∧
        V'.now.entry js go!".touch" ≠ some (.file x)⌝ ∗
      dataSnapDbIdle L' (namesOf V' js (.only [go!"db"])) blank o ∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (Dd ++ D) tt V') $$ [Hdbi Hr]
  · have hDD : ∀ x ∈ D, (∀ i, V'.now.entry js (snap.snapDBName i) ≠ some (.file x)) ∧
        V'.now.entry js go!".touch" ≠ some (.file x) := fun x hx =>
      ⟨fun i => hD x hx js _ tDJ, hD x hx js _ tDJ⟩
    iunfold dataSnapDbIdle at Hdbi
    icases Hdbi with (%hn | ⟨%i, %hi, Hf⟩)
    · imodintro
      iexists []
      simp only [List.nil_append]
      isplitr; · ipureintro; exact hDD
      iframe Hr
      iunfold dataSnapDbIdle
      ileft; ipureintro
      exact ⟨by rw [memberCrash.namesOf_only_cur, eDb]; exact hn.1, hn.2⟩
    have hdb : V'.now.entry js go!"db" = some (.file i) := by rw [eDb]; exact hi
    have hiD : i ∉ D := fun hm => hD i hm js _ tDJ hdb
    have hDi : ∀ x ∈ [i] ++ D, (∀ k, V'.now.entry js (snap.snapDBName k) ≠ some (.file x)) ∧
        V'.now.entry js go!".touch" ≠ some (.file x) := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | h
      · exact ⟨fun k => file_ne_of_ne hw hdb (.inr (snapDBName_ne_db k).symm),
          file_ne_of_ne hw hdb (.inr (by decide))⟩
      · exact hDD x h
    have hi' : (namesOf V' js (.only [go!"db"])).cur !! go!"db" = some (.file i) := by
      rw [memberCrash.namesOf_only_cur]; exact hdb
    icases Hf with (⟨%ho, Hf⟩ | Hf)
    · icases bbolt.fileInitC_crash Q (atCtxD L) (atCtxD L') D tt V' i hiD ⟨js, go!"db", hdb⟩ $$ Hr Hf
        with ⟨Hf, Hr⟩
      imodintro
      iexists [i]
      simp only [List.singleton_append] at hDi ⊢
      isplitr; · ipureintro; exact hDi
      iframe Hr
      iunfold dataSnapDbIdle
      iright; iexists i
      isplitr; · ipureintro; exact hi'
      ileft; iframe Hf; ipureintro; exact ho
    iunfold dataDbLeftAt at Hf
    icases Hf with (⟨Hf, %hD0⟩ | ⟨%hb, Hf⟩)
    · icases bbolt.fileHoldsMDurC_crash Q (atCtxD L) (atCtxD L') D tt V' i hiD ⟨js, go!"db", hdb⟩ (o.getD ∅)
        $$ Hr Hf with ⟨Hf, Hr⟩
      imodintro
      iexists [i]
      simp only [List.singleton_append] at hDi ⊢
      isplitr; · ipureintro; exact hDi
      iframe Hr
      iunfold dataSnapDbIdle
      iright; iexists i
      isplitr; · ipureintro; exact hi'
      iright; iunfold dataDbLeftAt; ileft; iframe Hf; ipureintro; exact hD0
    · ihave Hf := bbolt.fileHoldsMDurS_dur (hG := ⟨G, atCtxD L⟩) i (o.getD ∅) $$ Hf
      icases fileHoldsMDurS_crash Q (atCtxD L) (atCtxD L') D tt V' i hiD ⟨js, go!"db", hdb⟩ (o.getD ∅)
        $$ Hr Hf with ⟨Hf, Hr⟩
      imodintro
      iexists [i]
      simp only [List.singleton_append] at hDi ⊢
      isplitr; · ipureintro; exact hDi
      iframe Hr
      iunfold dataSnapDbIdle
      iright; iexists i
      isplitr; · ipureintro; exact hi'
      iright; iunfold dataDbLeftAt; iright; iframe Hf; ipureintro; exact hb
  imod Hdb with ⟨%Dd, %hDd, Hdbi', Hr⟩
  -- the snapshot directory, raw, across the crash at an empty authority
  imod (ghost_map_alloc_empty (K := w64) (V := Unit) (GF := GF)) with ⟨%γ0, Ha⟩
  ihave Hraw := snapCrash.snapDirRaw_joinNA (hG := ⟨G, atCtxD L⟩) c.R (config.snapDirOf c.dd) γ0
    (fun _ _ => iprop(False)) (fun _ => iprop(False)) $$ Hna Ha
  ihave #Hk : iprop(snapCrash.snapDirKeptF (hG := ⟨G, atCtxD L⟩) c.R V' (config.snapDirOf c.dd)) $$ []
  · iunfold snapCrash.snapDirKeptF; iunfold memberCrash.snapDirKeptR at Hkr; iexact Hkr
  imod snapCrash.snapDirRaw_crash (nec := nec) Q (atCtxD L) (atCtxD L') (Dd ++ D) tt V' hV2 c.R js
      (config.snapDirOf c.dd) γ0 (fun _ _ => iprop(False)) (fun _ _ => iprop(False))
      (fun _ => iprop(False)) (fun _ => iprop(False)) hJ (fun x hx => (hDd x hx).1) (fun x hx => (hDd x hx).2)
      $$ Hraw Hsi [] [] Hk Hr Hdo Hslots
      with ⟨%D4, Hraw', Hr⟩
  · iintro !> %j H; iexact H
  · iintro !> %j %Dt H; iexact H
  icases snapCrash.snapDirRaw_splitNA (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) γ0
      (fun _ _ => iprop(False)) (fun _ => iprop(False)) iprop(emp) $$ [] [] [] Hraw'
    with ⟨Hna', -, -⟩
  · iintro !> %i %Dt - H; iexact H
  · iintro !> %i - H; iexact H
  · iempintro
  -- the made idle arm at `L'`
  imodintro
  iexists D4 ++ Dd
  rw [List.append_assoc]
  iframe Hr Hsp'
  iunfold dataIdleFresh
  iexists jd, (⟨(∅ : Ents).insert go!"member" (.dir jm), [], (∅ : Ents).insert go!"member" (.dir jm)⟩ : NamesH), blank
  isplitr
  · ipureintro; exact ⟨hrd, namesSettled_of_nil _ _ rfl rfl⟩
  isplitr
  · ipureintro; intro b hb
    by_cases e : b = go!"member"
    · subst e; simp
    · simp [e] at hb; exact absurd hb.symm e
  isplitr
  · iunfold touchLeft; ileft; ipureintro; simp
  iright
  iexists jm, (⟨(∅ : Ents).insert go!"snap" (.dir js), [], (∅ : Ents).insert go!"snap" (.dir js)⟩ : NamesH)
  isplitr
  · ipureintro; exact ⟨by simp, namesSettled_of_nil _ _ rfl rfl⟩
  iunfold dataMemberIdle
  isplitr
  · ipureintro; intro b hb
    by_cases e : b = go!"snap"
    · subst e; simp
    · simp [e] at hb; exact absurd hb.symm e
  isplitr
  · iunfold touchLeft; ileft; ipureintro; simp
  iright
  iexists js, namesOf V' js (.only [go!"db"])
  isplitr
  · ipureintro; exact ⟨by simp, namesOf_nil_settled V' hV2 js _⟩
  isplitl [Hjd' Hjm']
  · iexists namesOf V' jd (.except [go!"member"]), namesOf V' jm (.except [go!"snap"])
    iframe Hjd' Hjm'
  iframe Hsp' Hcall' HdbN Hdbi' Hna'

end restCrash

end Robust
end EtcdGrove
end Perennial

end
