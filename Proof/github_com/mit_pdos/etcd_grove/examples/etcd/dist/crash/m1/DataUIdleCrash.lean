/- Lean-first (no Rocq counterpart).

**Milestone 1, the data directory at rest across a crash** (rows D6, D8; etcd-grove-d4 hSC, 2026-12-11): the at-rest
rows `dataIdleU` (`DataURest.lean`) of generation `L` give the same rows at `L'`, at the same abstract `db` (I-B, I-F:
a crash at rest changes nothing a closed file holds), ported from `Robust.dataIdleFresh_crash12`/`_crash3`
(`robust/DataRestCrash.lean:162`, `robust/DataCrash.lean:1548`) without the client record `DataCl`, generic in the
network's image certificate `img`, and with the spine arm's claims tied to their probe leftovers (F-D4-3):

* `dataIdleU_crash12`: arms 1-2 (no `member/snap`) cross; arm 3's rows come back (`dataSpineRestU`);
* `dataIdleU_crash3W`: the spine arm at `L'` from the durable spine, the claim on `db` and its file, the new
  generation's whole claims, and the probes' kinds at the crashed tree (`htd`, `htm`: the caller's, from its claims'
  histories); the snapshot directory's crash is the caller's (a wand: raw at rest, from its invariant in the body);
* `dataSpineRestU_crash`: the rest's arm 3 (its claims settled, so the crash keeps the probes as they are);
* `dataIdleU_crash`: the whole at-rest crash (D8's data core), with the root's call permission (arms 1-2) or the
  spine (arm 3).

A probe `.touch` is only ever a regular file (`IsDirWriteable`, `client/pkg/fileutil/fileutil.go:36-45`: `WriteFile`
then `Remove`), so a crash leaves it absent or a file, which the next generation takes whole from the crash rest
(`touch_crash`).

Defs tier: lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURest

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust

theorem walk_one {m : Tree} {j J : Ino} {a : GoString}
    (h : walk m (.dir j) [a] = some (.dir J)) : m.entry j a = some (.dir J) := by
  simp only [walk] at h
  split at h
  · rename_i n hn
    cases n with
    | dir jm =>
      simp only [walk, Option.some.injEq, Node.dir.injEq] at h
      subst h; exact hn
    | file f => simp [walk] at h
  · cases h

theorem touch_mem_exceptMember : (NameSet.except [go!"member"]).Mem go!".touch" := by
  simp only [NameSet.Mem]; decide

theorem touch_mem_exceptSnap : (NameSet.except [go!"snap"]).Mem go!".touch" := by
  simp only [NameSet.Mem]; decide

section names
variable [GooseExts]

/-- A directory's names at `e` lie in `ns` when they agree with `f`'s off the one name `x` (itself in `ns`). -/
theorem namesIn_of_off {e f : GoString → Option Node} (x : GoString) (ns : List GoString) (hx : x ∈ ns)
    (heq : ∀ b, b ≠ x → e b = f b) (hf : ∀ b, (f b).isSome → b ∈ ns) : ∀ b, (e b).isSome → b ∈ ns := by
  intro b hb
  by_cases h : b = x
  · subst h; exact hx
  · rw [heq b h] at hb; exact hf b hb

theorem mem_exceptOne {x b : GoString} (h : b ≠ x) : (NameSet.except [x]).Mem b := by
  simp [NameSet.Mem, h]

/-- (OPEN2-1) **`dataLeftNamesU` of settled claims**, from their current names. -/
theorem dataLeftNamesU_settled {jd jm : Ino} {hd hm : NamesH} (sd : namesSettled jd hd) (sm : namesSettled jm hm)
    (hcd : ∀ b, (hd.cur !! b).isSome → b ∈ [go!".touch", go!"member"])
    (hcm : ∀ b, (hm.cur !! b).isSome → b ∈ [go!".touch", go!"snap"]) : dataLeftNamesU jd jm hd hm :=
  fun K => ⟨fun b hb => hcd b (by rw [← sd K b]; exact hb), fun b hb => hcm b (by rw [← sm K b]; exact hb)⟩

/-- (OPEN2-1) **`dataLeftNamesU` of a new generation's claims off the spine** (`namesOf V'`), from the crashed tree's
names. -/
theorem dataLeftNamesU_namesOf (V' : Hist) (hV2 : V'.2 = []) (jd jm : Ino)
    (hnd : ∀ b, (V'.now.entry jd b).isSome → b ∈ [go!".touch", go!"member"])
    (hnm : ∀ b, (V'.now.entry jm b).isSome → b ∈ [go!".touch", go!"snap"]) :
    dataLeftNamesU jd jm (namesOf V' jd (.except [go!"member"])) (namesOf V' jm (.except [go!"snap"])) :=
  dataLeftNamesU_settled (namesOf_nil_settled V' hV2 jd _) (namesOf_nil_settled V' hV2 jm _)
    (namesIn_of_off go!"member" _ (by simp) (fun b hb => Robust.namesOf_cur_mem V' jd _ b (mem_exceptOne hb)) hnd)
    (namesIn_of_off go!"snap" _ (by simp) (fun b hb => Robust.namesOf_cur_mem V' jm _ b (mem_exceptOne hb)) hnm)

end names

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **`Robust.dataSnapOpen` with the member directory's spine** (the same proof): the new generation's path claims made
durable also give `osSpineDur jm [snap] J`, which ties the member directory of the spine arm's claims (`dataIdleU`). -/
theorem dataSnapOpenU (L' : GooseLocalGS GF) (c : Robust.DataN) (V' : Hist) (hV2 : V'.2 = []) (jd jm J : Ino)
    (hrd : (c.dd, jd) ∈ c.R) (h1 : V'.now.entry jd go!"member" = some (.dir jm))
    (h2 : V'.now.entry jm go!"snap" = some (.dir J))
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hfit : ∀ i, PathFits (snap.snapDBPath (config.snapDirOf c.dd) i)) (nec : FsNoErrAll) :
    ⊢ osSharedInv (L := atCtxD L') c.R -∗
      osNames (L := atCtxD L') jd (.except []) (DFrac.own 1) (namesOf V' jd (.except [])) -∗
      osNames (L := atCtxD L') jm (.except []) (DFrac.own 1) (namesOf V' jm (.except [])) -∗
      dataSnapOwnJ L' c -∗
      osNames (L := atCtxD L') J (.except []) (DFrac.own 1) (namesOf V' J (.except [])) ={⊤}=∗
      osNames (L := atCtxD L') jd (.except [go!"member"]) (DFrac.own 1) (namesOf V' jd (.except [go!"member"])) ∗
      osNames (L := atCtxD L') jm (.except [go!"snap"]) (DFrac.own 1) (namesOf V' jm (.except [go!"snap"])) ∗
      osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] J ∗
      osSpineDur (hG := ⟨G, atCtxD L'⟩) jm [go!"snap"] J ∗ osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member"] jm ∗
      snapCrash.dirOwnRawR (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) J V' ∗
      ([∗list] i ∈ snap.allW64, snapCrash.slotR (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) J V' i) ∗
      osNames (L := atCtxD L') J (.only [go!"db"]) (DFrac.own 1) (namesOf V' J (.only [go!"db"])) ∗
      dataSnapCall L' c := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L'⟩
  have hcx := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  iintro #Hsh Hd Hm Hio HJ
  imod WalFs.osNames_split_only (atCtxD L') c.R V' jd ⊤ (by simp) [go!"member"] [] (by simp) (by simp) $$ Hsh Hd
    with ⟨Hd, Hd1⟩
  icases BigSepL.bigSepL_singleton.1 $$ Hd1 with Hd1
  imod WalFs.osNames_split_only (atCtxD L') c.R V' jm ⊤ (by simp) [go!"snap"] [] (by simp) (by simp) $$ Hsh Hm
    with ⟨Hm, Hm1⟩
  icases BigSepL.bigSepL_singleton.1 $$ Hm1 with Hm1
  rw [List.nil_append, List.nil_append]
  imod osCommitLb_zero (L := atCtxD L') with #Hlb
  ihave Hs0 : iprop(osSpineDur (hG := ⟨G, atCtxD L'⟩) J [] J) $$ []
  · rw [osSpineDur_nil (hG := ⟨G, atCtxD L'⟩)]; ipureintro; rfl
  imod crashK.osNames_fresh_dur (hG := ⟨G, atCtxD L'⟩) V' hV2 jm J go!"snap" [] J h2 $$ Hlb Hm1 Hs0 with ⟨Hm1, #Hs1⟩
  ihave Hs0m : iprop(osSpineDur (hG := ⟨G, atCtxD L'⟩) jm [] jm) $$ []
  · rw [osSpineDur_nil (hG := ⟨G, atCtxD L'⟩)]; ipureintro; rfl
  imod crashK.osNames_fresh_dur (hG := ⟨G, atCtxD L'⟩) V' hV2 jd jm go!"member" [] jm h1 $$ Hlb Hd1 Hs0m
    with ⟨Hd1, #Hs3⟩
  ihave #Hs2 := osSpineDur_join1U (hG := ⟨G, atCtxD L'⟩) jd go!"member" [go!"snap"] jm J $$ Hs3 Hs1
  imod osSharedInv_rootsOk (L := atCtxD L') (E := ⊤) c.R (by simp) $$ Hsh with %hRok
  ihave Hp : iprop(osPathS (L := atCtxD L') c.R (config.snapDirOf c.dd) (DFrac.own (1 : Qp).half) J) $$ [Hd1 Hm1]
  · iunfold osPathS
    iexists c.dd, jd, [go!"member", go!"snap"]
    isplitr
    · ipureintro
      refine ⟨hRok, hrd, ?_, hsd⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> (unfold NameOk; decide)
    simp only [osSpine]
    iexists namesOf V' jd (.only [go!"member"]), jm
    iframe Hd1
    isplitr; · ipureintro; rw [Robust.namesOf_cur_mem V' jd _ _ (by simp [NameSet.Mem])]; exact h1
    iexists namesOf V' jm (.only [go!"snap"]), J
    iframe Hm1
    isplitr; · ipureintro; rw [Robust.namesOf_cur_mem V' jm _ _ (by simp [NameSet.Mem])]; exact h2
    ipureintro; rfl
  iunfold dataSnapOwnJ at Hio
  icases Hio with ⟨#Hinv, Hc⟩
  have hcs := osCallPerm_split (L := atCtxD L') (callKey c.R (config.snapDirOf c.dd)) (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hcs
  icases hcs.1 $$ Hc with ⟨Hc, Hcc⟩
  imod Robust.snapDir_splitR (atCtxD L') c.R (config.snapDirOf c.dd) J V' (1 : Qp).half (1 : Qp).half ⊤ (by simp)
    hfit $$ Hsh Hp Hc HJ with ⟨Hsl, Hdb, Hown⟩
  imodintro
  iframe Hd Hm Hs2 Hs1 Hs3 Hdb Hown Hsl
  iunfold dataSnapCall
  isplitr
  · ipureintro; exact ⟨hRok, bkImage.pathFits_backendPathOf_of_snapDB hfit, hsd⟩
  iframe Hinv
  iexists (1 : Qp).half; iexact Hcc

/-- **The spine arm's rows at `L'`, generic in the `db` row and the snapshot directory** (`dataIdleU_crash3W`'s
proof with the `db` row's crash (`Hdb`) and the snapshot directory's (`Hna`) the caller's: m1's idle rest, and the born
arm's `RestDB`, D10). The rows: the claims split off at `L'`, their probes, the spines and the snapshot call. -/
theorem dataIdleU_crash3G (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (Js : List Ino) (c : Robust.DataN) (jd jm js : Ino) (Dbi Dbo P : IProp GF)
    (hrd : (c.dd, jd) ∈ c.R)
    (hfs : ∃ cx, theFs GF = some cx) (hV2 : V'.2 = []) (hw : TreeWf c.R V'.now)
    (hjm : V'.now.entry jd go!"member" = some (.dir jm))
    (htd : touchP (V'.now.entry jd)) (htm : touchP (V'.now.entry jm))
    (hJs : ∀ j, WalFs.TDesc V'.now jd j → j ∈ Js)
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hfit : ∀ i, PathFits (snap.snapDBPath (config.snapDirOf c.dd) i))
    (hD : ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i)) :
    ⊢ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D tt V' -∗
      osSharedInv (L := atCtxD L) c.R -∗ osSharedInv (L := atCtxD L') c.R -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      dataSnapOwnJ L' c -∗
      osSpineDur (hG := ⟨G, atCtxD L⟩) jd [go!"member", go!"snap"] js -∗ Dbi -∗
      (∀ Dx : List Ino, ⌜∀ x ∈ Dx, ∀ b, V'.now.entry js b ≠ some (.file x)⌝ -∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' -∗ Dbi ={⊤}=∗
        ∃ Dd : List Ino, ⌜∀ x ∈ Dd ++ Dx, (∀ i, V'.now.entry js (snap.snapDBName i) ≠ some (.file x)) ∧
            V'.now.entry js go!".touch" ≠ some (.file x)⌝ ∗ Dbo ∗
          crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (Dd ++ Dx) tt V') -∗
      (∀ Dx : List Ino, ⌜lookupH c.R V' (config.snapDirOf c.dd) = some (.dir js)⌝ -∗
        ⌜∀ x ∈ Dx, (∀ i, V'.now.entry js (snap.snapDBName i) ≠ some (.file x)) ∧
          V'.now.entry js go!".touch" ≠ some (.file x)⌝ -∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' -∗
        snapCrash.snapDirKeptF (hG := ⟨G, atCtxD L⟩) c.R V' (config.snapDirOf c.dd) -∗
        snapCrash.dirOwnRawR (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) js V' -∗
        ([∗list] i ∈ snap.allW64, snapCrash.slotR (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) js V' i) ={⊤}=∗
        ∃ D4 : List Ino, P ∗ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D4 ++ Dx) tt V') ={⊤}=∗
      ∃ D' : List Ino, P ∗ Dbo ∗
        osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js ∗
        osSpineDur (hG := ⟨G, atCtxD L'⟩) jm [go!"snap"] js ∗ osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member"] jm ∗
        osNames (L := atCtxD L') jd (.except [go!"member"]) (DFrac.own 1) (namesOf V' jd (.except [go!"member"])) ∗
        touchLeft (hG := ⟨G, atCtxD L'⟩) (namesOf V' jd (.except [go!"member"])) ∗
        osNames (L := atCtxD L') jm (.except [go!"snap"]) (DFrac.own 1) (namesOf V' jm (.except [go!"snap"])) ∗
        touchLeft (hG := ⟨G, atCtxD L'⟩) (namesOf V' jm (.except [go!"snap"])) ∗
        dataSnapCall L' c ∗
        osNames (L := atCtxD L') js (.only [go!"db"]) (DFrac.own 1) (namesOf V' js (.only [go!"db"])) ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D' ++ D) tt V'  := by
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  iintro Hr #Hsi #Hsi' HJs Hown #Hsp Hdbi Hdbc Hna
  imod osSharedInv_rootsOk (L := atCtxD L) c.R (E := ⊤) (by simp) $$ Hsi with %hRok
  -- the spine, at the crashed tree
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') D tt V' c.R ⊤ (by simp) [go!"member", go!"snap"] jd js
    $$ Hsi Hr Hsp with ⟨%hwk, Hr⟩
  obtain ⟨jm', h1', h2'⟩ := memberCrash.walk_two hwk
  have ejm : jm' = jm := by
    have := h1'.symm.trans hjm
    simpa using this
  have h1 := hjm
  have h2 : V'.now.entry jm go!"snap" = some (.dir js) := ejm ▸ h2'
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
  -- the probes: absent or a file, taken whole from the crash rest
  icases touch_crash Q (atCtxD L) (atCtxD L') D tt V' jd (namesOf V' jd (.except [go!"member"]))
    (Robust.namesOf_cur_mem V' jd _ _ touch_mem_exceptMember) htd (fun i hi => hD i hi jd _ .refl) $$ Hr
    with ⟨%D1, %hD1, Ht1, Hr⟩
  icases touch_crash Q (atCtxD L) (atCtxD L') (D1 ++ D) tt V' jm (namesOf V' jm (.except [go!"snap"]))
    (Robust.namesOf_cur_mem V' jm _ _ touch_mem_exceptSnap) htm (fun i hi => by
      rcases List.mem_append.1 hi with h | h
      · exact file_ne_of_ne hw (hD1 i h) (.inl hdm)
      · exact hD i h jm _ tDm) $$ Hr with ⟨%D2, %hD2, Ht2, Hr⟩
  have hDjs : ∀ x ∈ D2 ++ (D1 ++ D), ∀ b, V'.now.entry js b ≠ some (.file x) := by
    intro x hx b
    rcases List.mem_append.1 hx with h | h
    · exact file_ne_of_ne hw (hD2 x h) (.inl hmJ)
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD1 x h) (.inl hdJ)
    · exact hD x h js b tDJ
  -- the new generation's claims and the snapshot directory's rights
  have hjd : jd ∈ Js := hJs jd .refl
  have hjm' : jm ∈ Js := hJs jm tDm
  have hjJ : js ∈ Js := hJs js tDJ
  icases bigSepL_take hjd $$ HJs with ⟨Hjd, HJs⟩
  icases bigSepL_take ((List.mem_erase_of_ne (Ne.symm hdm)).2 hjm') $$ HJs with ⟨Hjm, HJs⟩
  icases bigSepL_take ((List.mem_erase_of_ne (Ne.symm hmJ)).2 ((List.mem_erase_of_ne (Ne.symm hdJ)).2 hjJ)) $$ HJs
    with ⟨HJ, -⟩
  imod dataSnapOpenU L' c V' hV2 jd jm js hrd h1 h2 hsd hfit nec $$ Hsi' Hjd Hjm Hown HJ
    with ⟨Hjd', Hjm', #Hsp', #Hsm', #Hsdm', Hdo, Hslots, HdbN, Hcall'⟩
  -- the `db` file (the caller's)
  imod Hdbc $$ %(D2 ++ (D1 ++ D)) %hDjs Hr Hdbi with ⟨%Dd, %hDd, Hdbi', Hr⟩
  -- the snapshot directory across the crash (the caller's: its raw form, or its invariant)
  ihave #Hk : iprop(snapCrash.snapDirKeptF (hG := ⟨G, atCtxD L⟩) c.R V' (config.snapDirOf c.dd)) $$ []
  · iunfold snapCrash.snapDirKeptF; iunfold memberCrash.snapDirKeptR at Hkr; iexact Hkr
  imod Hna $$ %(Dd ++ (D2 ++ (D1 ++ D))) %hJ %hDd Hr Hk Hdo Hslots with ⟨%D4, HP, Hr⟩
  imodintro
  iexists D4 ++ Dd ++ D2 ++ D1
  simp only [List.append_assoc]
  iframe Hr Hsp' HP Hdbi' Hsm' Hsdm' Hjd' Ht1 Hjm' Ht2 Hcall' HdbN

end crash

end Skel
end etcd_dist
end EtcdGrove
end Perennial
