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

/-- (OPEN2-1) **The crashed tree's names off the spine**, from claims whose every crash names only the probe and the
child (`dataLeftNamesU`), read at the crash's `K` off the child. -/
theorem dataLeftNamesU_entry {T : Tree} {jd jm : Ino} {hd hm : NamesH} (K : Nat → Prop)
    (hL : dataLeftNamesU jd jm hd hm)
    (ed : ∀ b, b ≠ go!"member" → T.entry jd b = hd.valAfter jd K b)
    (em : ∀ b, b ≠ go!"snap" → T.entry jm b = hm.valAfter jm K b) :
    (∀ b, (T.entry jd b).isSome → b ∈ [go!".touch", go!"member"]) ∧
    (∀ b, (T.entry jm b).isSome → b ∈ [go!".touch", go!"snap"]) :=
  ⟨namesIn_of_off _ _ (by simp) ed (hL K).1, namesIn_of_off _ _ (by simp) em (hL K).2⟩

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

/-- **The rest's spine arm** (`dataIdleU`'s arm 3, its rows as `dataIdleU_crash12` gives them back): the durable spine
`member/snap` at `js`, the member directory's spine, the data and member directories' claims off the path, settled, with
their probes, the claim on `db` settled and its file, and the snapshot directory raw. -/
def dataSpineRestU (L : GooseLocalGS GF) (c : Robust.DataN) (img : w64 → backend.Data → IProp GF)
    (o : Option backend.Data) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (jd jm js : Ino) (hs hd hm : NamesH) (blank : Bool),
    ⌜(c.dd, jd) ∈ c.R ∧ namesSettled js hs ∧ namesSettled jd hd ∧ namesSettled jm hm ∧
      dataLeftNamesU jd jm hd hm⌝ ∗
    osSpineDur jd [go!"member", go!"snap"] js ∗ osSpineDur jm [go!"snap"] js ∗ osSpineDur jd [go!"member"] jm ∗
    osNames (L := atCtxD L) jd (.except [go!"member"]) (DFrac.own 1) hd ∗ touchLeft hd ∗
    osNames (L := atCtxD L) jm (.except [go!"snap"]) (DFrac.own 1) hm ∗ touchLeft hm ∗
    osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own 1) hs ∗ dataSnapDbIdleHU hs blank o ∗
    snapCrash.snapDirRaw c.R (config.snapDirOf c.dd) c.γd img (fun _ : w64 => iprop(False)))

/-- **The fresh rows at rest cross a crash, `member/snap` absent** (`Robust.dataIdleFresh_crash12`'s proof, at
`dataIdleU`): arms 1-2 give the same rows at `L'`; arm 3's rows come back (`dataSpineRestU`) with the claims `Js`
untouched, for `dataSpineRestU_crash`. -/
theorem dataIdleU_crash12 (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (Js : List Ino) (c : Robust.DataN) (img : w64 → backend.Data → IProp GF) (o : Option backend.Data)
    (hV2 : V'.2 = []) (hw : TreeWf c.R V'.now)
    (hJs : ∀ jd, (c.dd, jd) ∈ c.R → jd ∈ Js ∧ ∀ jm, V'.now.entry jd go!"member" = some (.dir jm) → jm ∈ Js)
    (hD : ∀ jd, (c.dd, jd) ∈ c.R → ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i)) :
    ⊢ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D tt V' -∗
      osSharedInv (L := atCtxD L) c.R -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      dataIdleU L c img o ={⊤}=∗
      (∃ D' : List Ino, dataIdleU L' c img o ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D' ++ D) tt V') ∨
      (crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D tt V' ∗
        ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) ∗
        dataSpineRestU L c img o) := by
  iintro Hr #Hsi HJs Hidle
  iunfold dataIdleU at Hidle
  icases Hidle with ⟨%jd, %h, %blank, %hjd, %hnI, Ht, Hm⟩
  obtain ⟨hrd, hset⟩ := hjd
  have hJd := hJs jd hrd
  imod (osCommitLb_zero (L := atCtxD L)) with #Hlb
  icases Hm with (⟨Hjd0, %hm0, Ha⟩ | ⟨%jm, %hm, %hjm, Hmi⟩)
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
    icases touch_crash Q (atCtxD L) (atCtxD L') D tt V' jd (namesOf V' jd (.except [])) (Robust.namesOf_except_cur' V' jd _)
      (by rw [eD]; exact htp) (fun i hi => hD jd hrd i hi jd _ .refl) $$ Hr with ⟨%D1, %hD1, Ht1, Hr⟩
    imodintro
    ileft
    iexists D1
    iframe Hr
    iunfold dataIdleU
    iexists jd, namesOf V' jd (.except []), blank
    isplitr; · ipureintro; exact ⟨hrd, namesOf_nil_settled V' hV2 jd _⟩
    isplitr; · ipureintro; intro b hb; rw [Robust.namesOf_except_cur', eD] at hb; exact hnI b hb
    iframe Ht1
    ileft; iframe Hjd Ha; ipureintro; exact ⟨by rw [Robust.namesOf_except_cur', eD]; exact hm0.1, hm0.2.1, hm0.2.2⟩
  iunfold dataMemberIdleU at Hmi
  icases Hmi with ⟨%hnM, Htm, Hs⟩
  icases Hs with (⟨Hjd0, Hjm0, %hs0, Ha⟩ | Hs3)
  rotate_left
  · -- arm 3: its rows given back
    icases Hs3 with ⟨%js, %hs, ⟨-, %hss⟩, ⟨%hd', %hm', ⟨%hsd', %hsm', %hln⟩, #Hsdm, #Hsm, Hcd, Htd, Hcm, Htm⟩, #Hsp, -, Hdbn, Hdbi,
      Hna⟩
    imodintro
    iright
    iframe Hr HJs
    iunfold dataSpineRestU
    iexists jd, jm, js, hs, hd', hm', blank
    isplitr; · ipureintro; exact ⟨hrd, hss, hsd', hsm', hln⟩
    iframe Hsp Hsm Hsdm Hcd Htd Hcm Htm Hdbn Hdbi Hna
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
  icases touch_crash Q (atCtxD L) (atCtxD L') D tt V' jd (namesOf V' jd (.except [])) (Robust.namesOf_except_cur' V' jd _)
    (by rw [eD]; exact htp) (fun i hi => hD jd hrd i hi jd _ .refl) $$ Hr with ⟨%D1, %hD1, Ht1, Hr⟩
  ihave Htpm : iprop(⌜hm.cur !! go!".touch" = none ∨ ∃ i, hm.cur !! go!".touch" = some (.file i)⌝) $$ [Htm]
  · iunfold touchLeft at Htm
    icases Htm with (%ht | ⟨%i, %ht, -⟩)
    · ipureintro; exact .inl ht
    · ipureintro; exact .inr ⟨i, ht⟩
  icases Htpm with %htpm
  icases touch_crash Q (atCtxD L) (atCtxD L') (D1 ++ D) tt V' jm (namesOf V' jm (.except []))
    (Robust.namesOf_except_cur' V' jm _) (by rw [eM]; exact htpm) (fun i hi => by
      rcases List.mem_append.1 hi with h | h
      · exact file_ne_of_ne hw (hD1 i h) (.inl hjmd.symm)
      · exact hD jd hrd i h jm _ tDm) $$ Hr with ⟨%D2, %hD2, Ht2, Hr⟩
  imodintro
  ileft
  iexists D2 ++ D1
  rw [List.append_assoc]
  iframe Hr
  iunfold dataIdleU
  iexists jd, namesOf V' jd (.except []), blank
  isplitr; · ipureintro; exact ⟨hrd, namesOf_nil_settled V' hV2 jd _⟩
  isplitr; · ipureintro; intro b hb; rw [Robust.namesOf_except_cur', eD] at hb; exact hnI b hb
  iframe Ht1
  iright; iexists jm, namesOf V' jm (.except [])
  isplitr; · ipureintro; exact ⟨by rw [Robust.namesOf_except_cur', eD]; exact hjm1, namesOf_nil_settled V' hV2 jm _⟩
  iunfold dataMemberIdleU
  isplitr; · ipureintro; intro b hb; rw [Robust.namesOf_except_cur', eM] at hb; exact hnM b hb
  iframe Ht2
  ileft; iframe Hjd Hjm Ha; ipureintro; exact ⟨by rw [Robust.namesOf_except_cur', eM]; exact hs0.1, hs0.2.1, hs0.2.2⟩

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

/-- **The spine arm at `L'`** (`Robust.dataIdleFresh_crash3W`'s proof at `dataIdleU`; the caller's snapshot directory's
crash, `Hna`): from the durable spine `member/snap` at `js` with its member directory `jm` at the crashed tree
(`hjm`), the probes' kinds there (`htd`, `htm`: absent or a file, the caller's from its claims' histories), the
`db` entry at the crashed tree as the caller's claim's record `hs` says (`eDb`) and its file, the new generation's whole claims under the data root (`hJs`, `dataIn`'s form)
and the snapshot directory's rights, the spine arm at `L'`: the path's claims split off, settled, the probes taken from
the crash rest at the claims' histories (F-D4-3: `touchLeft` at the claims `TouchDirAll` takes). -/
theorem dataIdleU_crash3W (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (Js : List Ino) (c : Robust.DataN) (img : w64 → backend.Data → IProp GF) (o : Option backend.Data)
    (jd jm js : Ino) (hs : NamesH) (blank : Bool) (P : IProp GF)
    (hrd : (c.dd, jd) ∈ c.R) (eDb : V'.now.entry js go!"db" = hs.cur !! go!"db")
    (hfs : ∃ cx, theFs GF = some cx) (hV2 : V'.2 = []) (hw : TreeWf c.R V'.now)
    (hjm : V'.now.entry jd go!"member" = some (.dir jm))
    (htd : touchP (V'.now.entry jd)) (htm : touchP (V'.now.entry jm))
    (hnd : ∀ b, (V'.now.entry jd b).isSome → b ∈ [go!".touch", go!"member"])
    (hnm : ∀ b, (V'.now.entry jm b).isSome → b ∈ [go!".touch", go!"snap"])
    (hJs : ∀ j, WalFs.TDesc V'.now jd j → j ∈ Js)
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hfit : ∀ i, PathFits (snap.snapDBPath (config.snapDirOf c.dd) i))
    (hD : ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i)) :
    ⊢ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D tt V' -∗
      osSharedInv (L := atCtxD L) c.R -∗ osSharedInv (L := atCtxD L') c.R -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      dataSnapOwnJ L' c -∗
      osSpineDur (hG := ⟨G, atCtxD L⟩) jd [go!"member", go!"snap"] js -∗
      dataSnapDbIdleHU (hG := ⟨G, atCtxD L⟩) hs blank o -∗
      (∀ Dx : List Ino, ⌜lookupH c.R V' (config.snapDirOf c.dd) = some (.dir js)⌝ -∗
        ⌜∀ x ∈ Dx, (∀ i, V'.now.entry js (snap.snapDBName i) ≠ some (.file x)) ∧
          V'.now.entry js go!".touch" ≠ some (.file x)⌝ -∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' -∗
        snapCrash.snapDirKeptF (hG := ⟨G, atCtxD L⟩) c.R V' (config.snapDirOf c.dd) -∗
        snapCrash.dirOwnRawR (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) js V' -∗
        ([∗list] i ∈ snap.allW64, snapCrash.slotR (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) js V' i) ={⊤}=∗
        ∃ D4 : List Ino, snapCrash.snapDirRaw (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) c.γd img
            (fun _ : w64 => iprop(False)) ∗ P ∗
          crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D4 ++ Dx) tt V') ={⊤}=∗
      ∃ D' : List Ino, dataIdleU L' c img o ∗ P ∗
        osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D' ++ D) tt V' := by
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  iintro Hr #Hsi #Hsi' HJs Hown #Hsp Hdbi Hna
  imod dataIdleU_crash3G Q L L' D tt V' Js c jd jm js
      (dataSnapDbIdleHU (hG := ⟨G, atCtxD L⟩) hs blank o)
      (dataSnapDbIdleHU (hG := ⟨G, atCtxD L'⟩) (namesOf V' js (.only [go!"db"])) blank o)
      iprop(snapCrash.snapDirRaw (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) c.γd img
        (fun _ : w64 => iprop(False)) ∗ P)
      hrd hfs hV2 hw hjm htd htm hJs hsd hfit hD $$ Hr Hsi Hsi' HJs Hown Hsp Hdbi [] [Hna]
    with ⟨%D', ⟨Hna', HP⟩, Hdbi', #Hsp', #Hsm', #Hsdm', Hjd', Ht1, Hjm', Ht2, Hcall', HdbN, Hr⟩
  · iintro %Dx %hDjs0 Hr Hdbi
    have hDjs := hDjs0
    have hDD : ∀ x ∈ Dx, (∀ i, V'.now.entry js (snap.snapDBName i) ≠ some (.file x)) ∧
        V'.now.entry js go!".touch" ≠ some (.file x) := fun x hx =>
      ⟨fun i => hDjs x hx _, hDjs x hx _⟩
    iunfold dataSnapDbIdleHU at Hdbi
    icases Hdbi with (%hn | ⟨%i, %hi, Hf⟩)
    · imodintro
      iexists []
      simp only [List.nil_append]
      isplitr; · ipureintro; exact hDD
      iframe Hr
      iunfold dataSnapDbIdleHU
      ileft; ipureintro
      exact ⟨by rw [memberCrash.namesOf_only_cur, eDb]; exact hn.1, hn.2⟩
    have hdb : V'.now.entry js go!"db" = some (.file i) := by rw [eDb]; exact hi
    have hiD : i ∉ Dx := fun hm => hDjs i hm _ hdb
    have hDi : ∀ x ∈ [i] ++ (Dx), (∀ k, V'.now.entry js (snap.snapDBName k) ≠ some (.file x)) ∧
        V'.now.entry js go!".touch" ≠ some (.file x) := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | h
      · exact ⟨fun k => file_ne_of_ne hw hdb (.inr (snapDBName_ne_db k).symm),
          file_ne_of_ne hw hdb (.inr (by decide))⟩
      · exact hDD x h
    have hi' : (namesOf V' js (.only [go!"db"])).cur !! go!"db" = some (.file i) := by
      rw [memberCrash.namesOf_only_cur]; exact hdb
    icases dataSnapFileU_crash Q (atCtxD L) (atCtxD L') (Dx) tt V' i hiD ⟨js, go!"db", hdb⟩ blank
        (o.getD ∅) $$ Hr Hf with ⟨Hf, Hr⟩
    imodintro
    iexists [i]
    simp only [List.singleton_append] at hDi ⊢
    isplitr; · ipureintro; exact hDi
    iframe Hr
    iunfold dataSnapDbIdleHU
    iright; iexists i
    isplitr; · ipureintro; exact hi'
    iexact Hf
  · iintro %Dx %hJ %hDx Hr Hk Hdo Hslots
    imod Hna $$ %Dx %hJ %hDx Hr Hk Hdo Hslots with ⟨%D4, Hs, HP, Hr⟩
    imodintro
    iexists D4
    iframe Hr Hs HP
  imodintro
  iexists D'
  iframe Hr Hsp' HP
  iunfold dataIdleU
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
  iunfold dataMemberIdleU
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
  isplitl [Hjd' Hjm' Ht1 Ht2]
  · iexists namesOf V' jd (.except [go!"member"]), namesOf V' jm (.except [go!"snap"])
    isplitr
    · ipureintro
      exact ⟨namesOf_nil_settled V' hV2 jd _, namesOf_nil_settled V' hV2 jm _,
        dataLeftNamesU_namesOf V' hV2 jd jm hnd hnm⟩
    iframe Hsdm' Hsm' Hjd' Ht1 Hjm' Ht2
  iframe Hsp' Hcall' HdbN Hdbi' Hna'


/-- **The rest's spine arm crosses a crash** (`Robust.dataIdleFresh_crash3` at `dataIdleU`): the spine resolves at the
crashed tree, the member directory's spine ties `jm` (unique naming, `TreeWf`), the settled claims keep the probes as
they are (`crashRest_region'`), and the raw snapshot directory crosses with its files (`snapDirRaw_crash`, at `img`). -/
theorem dataSpineRestU_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (Js : List Ino) (c : Robust.DataN) (img : w64 → backend.Data → IProp GF) (o : Option backend.Data)
    (hfs : ∃ cx, theFs GF = some cx) (hV2 : V'.2 = []) (hw : TreeWf c.R V'.now)
    (hJs : ∀ jd, (c.dd, jd) ∈ c.R → ∀ j, WalFs.TDesc V'.now jd j → j ∈ Js)
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hfit : ∀ i, PathFits (snap.snapDBPath (config.snapDirOf c.dd) i))
    (hD : ∀ jd, (c.dd, jd) ∈ c.R → ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i)) :
    ⊢ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D tt V' -∗
      osSharedInv (L := atCtxD L) c.R -∗ osSharedInv (L := atCtxD L') c.R -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      osInv (L := atCtxD L') -∗ osCallPerm (L := atCtxD L') (callKey c.R c.dd) 1 -∗ dataSpineRestU L c img o ={⊤}=∗
      ∃ (D' : List Ino) (jd js : Ino), ⌜(c.dd, jd) ∈ c.R⌝ ∗ dataIdleU L' c img o ∗
        osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D' ++ D) tt V' := by
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  iintro Hr #Hsi #Hsi' HJs #Hos Hcp Hsr
  iunfold dataSpineRestU at Hsr
  icases Hsr with ⟨%jd, %jm, %js, %hs, %hd, %hm, %blank, ⟨%hrd, %hss, %hsdd, %hsmm, %hln⟩, #Hsp, #Hsm, -, Hcd, Htd, Hcm,
    Htm, Hdbn, Hdbi, Hraw⟩
  -- the member directory of the claims is the spine's
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') D tt V' c.R ⊤ (by simp) [go!"member", go!"snap"] jd js
    $$ Hsi Hr Hsp with ⟨%hwk, Hr⟩
  obtain ⟨jm', h1, h2⟩ := memberCrash.walk_two hwk
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') D tt V' c.R ⊤ (by simp) [go!"snap"] jm js
    $$ Hsi Hr Hsm with ⟨%hwm, Hr⟩
  have ejm : jm' = jm := (hw.2.2.2.2 _ _ _ _ _ h2 (walk_one hwm)).1
  have h1m : V'.now.entry jd go!"member" = some (.dir jm) := ejm ▸ h1
  -- the snapshot directory's rights: the root's call permission (its key is the root's)
  imod osSharedInv_rootsOk (L := atCtxD L') (E := ⊤) c.R (by simp) $$ Hsi' with %hRok
  have hk : callKey c.R (config.snapDirOf c.dd) = callKey c.R c.dd := by
    rw [hsd]; exact callKey_joinPath hRok hrd _
  ihave Hown : dataSnapOwnJ L' c $$ [Hcp]
  · iunfold dataSnapOwnJ; iframe Hos; rw [hk]; iexact Hcp
  -- the probes, as the settled claims keep them
  ihave Htp : iprop(⌜touchP (fun b => hd.cur !! b) ∧ touchP (fun b => hm.cur !! b)⌝) $$ [Htd Htm]
  · iunfold touchLeft at Htd Htm
    icases Htd with (%ht | ⟨%i, %ht, -⟩) <;> icases Htm with (%ht' | ⟨%i', %ht', -⟩) <;> ipureintro <;>
      simp only [touchP] <;> simp_all
  icases Htp with %htp
  imod (osCommitLb_zero (L := atCtxD L)) with #Hlb
  ihave Hcl : osClaims (atCtxD L) [((jd, NameSet.except [go!"member"], hd), DFrac.own 1),
      ((jm, NameSet.except [go!"snap"], hm), DFrac.own 1), ((js, NameSet.only [go!"db"], hs), DFrac.own 1)]
      $$ [Hcd Hcm Hdbn]
  · iunfold osClaims
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcd]; · iexact Hcd
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcm]; · iexact Hcm
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hdbn]; · iexact Hdbn
    iapply BigSepL.bigSepL_nil.2; iempintro
  imod crashRest_region' Q (atCtxD L) (atCtxD L') D tt V' c.R _ 0 ⊤ (by simp) $$ Hsi Hr Hcl Hlb
    with ⟨%hRC, Hr, -⟩
  obtain ⟨K, -, -, hK3⟩ := hRC
  have eD : V'.now.entry jd go!".touch" = hd.cur !! go!".touch" :=
    (hK3 (jd, NameSet.except [go!"member"], hd) (by simp) _ touch_mem_exceptMember).trans (hsdd K _)
  have eM : V'.now.entry jm go!".touch" = hm.cur !! go!".touch" :=
    (hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) _ touch_mem_exceptSnap).trans (hsmm K _)
  have eDb : V'.now.entry js go!"db" = hs.cur !! go!"db" :=
    (hK3 (js, NameSet.only [go!"db"], hs) (by simp) go!"db" (by simp [NameSet.Mem])).trans (hss K go!"db")
  have htd : touchP (V'.now.entry jd) := by
    have := htp.1; simp only [touchP] at this ⊢; rw [eD]; exact this
  have htm : touchP (V'.now.entry jm) := by
    have := htp.2; simp only [touchP] at this ⊢; rw [eM]; exact this
  have hnms := dataLeftNamesU_entry (T := V'.now) K hln
    (fun b hb => (hK3 (jd, NameSet.except [go!"member"], hd) (by simp) b (mem_exceptOne hb)))
    (fun b hb => (hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) b (mem_exceptOne hb)))
  imod dataIdleU_crash3W Q L L' D tt V' Js c img o jd jm js hs blank iprop(emp) hrd eDb hfs hV2 hw h1m htd htm
      hnms.1 hnms.2
      (hJs jd hrd) hsd hfit (hD jd hrd)
    $$ Hr Hsi Hsi' HJs Hown Hsp Hdbi [Hraw] with ⟨%D', Hidle, -, Hsp', Hr⟩
  · iintro %Dx %hJ %hDx Hr #Hk Hdo Hslots
    imod snapCrash.snapDirRaw_crash (nec := nec) Q (atCtxD L) (atCtxD L') Dx tt V' hV2 c.R js
        (config.snapDirOf c.dd) c.γd img img (fun _ => iprop(False)) (fun _ => iprop(False)) hJ
        (fun x hx => (hDx x hx).1) (fun x hx => (hDx x hx).2)
        $$ Hraw Hsi [] [] Hk Hr Hdo Hslots with ⟨%D4, Hraw', Hr⟩
    · iintro !> %j H; iexact H
    · iintro !> %j %Dt H; iexact H
    imodintro; iexists D4; iframe Hraw' Hr
  imodintro
  iexists D', jd, js
  isplitr; · ipureintro; exact hrd
  iframe Hidle Hsp' Hr

/-- **The data directory at rest crosses a crash** (rows D8's and D6's at-rest core): `dataIdleU` at `L` gives it at
`L'` at the same `db`, with the data root's whole call permission at `L'` given back (arms 1-2) or spent on the
snapshot directory's rights for the durable spine (arm 3; `dataRootU`'s two arms). The inputs are the crash glue's
(`dataIn`): the crash rest, the shared invariants at both generations, the new generation's whole claims under the data
root, `osInv` and the root's call permission at `L'`. -/
theorem dataIdleU_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (Js : List Ino) (c : Robust.DataN) (img : w64 → backend.Data → IProp GF) (o : Option backend.Data)
    (hfs : ∃ cx, theFs GF = some cx) (hV2 : V'.2 = []) (hw : TreeWf c.R V'.now)
    (hJs : ∀ jd, (c.dd, jd) ∈ c.R → ∀ j, WalFs.TDesc V'.now jd j → j ∈ Js)
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hfit : ∀ i, PathFits (snap.snapDBPath (config.snapDirOf c.dd) i))
    (hD : ∀ jd, (c.dd, jd) ∈ c.R → ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i)) :
    ⊢ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D tt V' -∗
      osSharedInv (L := atCtxD L) c.R -∗ osSharedInv (L := atCtxD L') c.R -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      osInv (L := atCtxD L') -∗ osCallPerm (L := atCtxD L') (callKey c.R c.dd) 1 -∗
      dataIdleU L c img o ={⊤}=∗
      ∃ D' : List Ino, dataIdleU L' c img o ∗
        (osCallPerm (L := atCtxD L') (callKey c.R c.dd) 1 ∨
          ∃ jd js : Ino, ⌜(c.dd, jd) ∈ c.R⌝ ∗ osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js) ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D' ++ D) tt V' := by
  iintro Hr #Hsi #Hsi' HJs #Hos Hcp Hidle
  imod dataIdleU_crash12 Q L L' D tt V' Js c img o hV2 hw
      (fun jd hrd => ⟨hJs jd hrd jd .refl, fun jm hm => hJs jd hrd jm (.step jd _ jm .refl hm)⟩) hD
    $$ Hr Hsi HJs Hidle with (⟨%D', Hidle', Hr⟩ | ⟨Hr, HJs, Hsr⟩)
  · imodintro
    iexists D'
    iframe Hidle' Hr
    ileft; iexact Hcp
  imod dataSpineRestU_crash Q L L' D tt V' Js c img o hfs hV2 hw hJs hsd hfit hD $$ Hr Hsi Hsi' HJs Hos Hcp Hsr
    with ⟨%D', %jd, %js, %hrd, Hidle', #Hsp, Hr⟩
  imodintro
  iexists D'
  iframe Hidle' Hr
  iright; iexists jd, js; iframe Hsp; ipureintro; exact hrd

end crash

end Skel
end etcd_dist
end EtcdGrove
end Perennial
