/- Lean-first (no Rocq counterpart).
# B4-R item 2: the new generation's tree, split for the WAL row and the backend's name row (2026-12-05)

`bkRowNext.law` (`CrashImageKLaw.lean`) takes, as a wand, the next generation's name row `bkNameF` for whatever file
the crashed tree names `db`. That row's `osNames` is the new generation's tree's (`crashRest_treeS'`), which the WAL
row's crash also takes. This module gives both from one step, in `MemberBoot`'s order (the WAL files taken, then
the tree): a fresh claim's crash promise holds at the committed bound `0`, the new history logging nothing
(`crashLeaves_fresh`, `bkNameF_fresh`).
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.CrashImageKLaw
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberCrash
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.BootCrash

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial
namespace EtcdGrove
namespace crashK
open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.etcd.server.v3.etcdserver memberCrash

/-- **A fresh claim's crash promise** (pure): when the history logs nothing, the claim on `b` at `j` taken from it
(`namesOf`) has no entries, so every crash leaves `b` as the tree has it now. -/
theorem crashLeaves_fresh (V : Hist) (hV : V.2 = []) (j : Ino) (b : GoString) (P : Option Node → Prop)
    (h : P (V.now.entry j b)) : CrashLeaves (namesOf V j (.only [b])) j b P 0 := by
  intro K _
  have hents : (namesOf V j (.only [b])).ents = [] := by
    rw [namesOf_ents, hV]; simp
  unfold NamesH.valAfter
  rw [hents]
  simp only [List.filter_nil, List.getLast?_nil]
  show P ((namesOf V j (.only [b])).boot !! b)
  unfold namesOf
  simp only
  rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem]), entsOf_lookup]
  have hnow : V.now = V.1 := by unfold Hist.now Hist.ops; rw [hV]; rfl
  rw [← hnow]; exact h

section fresh
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The backend's name row from a fresh claim** (the wand `bkRowNext.law` takes): at a generation whose history
`V` logs nothing, its claim on `db` of the snapshot directory `J` (`namesOf V J (.only ["db"])`, `snapDir_split`'s),
with the shared mode and a committed bound, is `bkNameF` for whatever file the tree names `db`. -/
theorem bkNameF_fresh (R : Roots) (V : Hist) (hV : V.2 = []) (J : Ino) :
    ⊢ osSharedInv R -∗ osCommitLb (GF := GF) 0 -∗
      osNames J (.only [go!"db"]) (DFrac.own 1) (namesOf V J (.only [go!"db"])) -∗
      ∀ i' : Ino, ⌜V.now.entry J go!"db" = some (.file i')⌝ -∗ bkNameF R J i' := by
  iintro #Hsh #Hlb Hn %i' %hdb
  iunfold bkNameF
  iframe Hsh
  iexists namesOf V J (.only [go!"db"])
  iframe Hn
  iunfold nameCrash
  iexists 0
  iframe Hlb
  ipureintro
  exact crashLeaves_fresh V hV J go!"db" (durNamed i') hdb

end fresh

/-! ### The snapshot directory's spine is not the WAL area's (`walBootCrash`'s `bootRest`) -/

section restSpine
variable [GooseExts]

theorem tDesc_pre {m : Tree} {jr J j : Ino} {a : GoString} (he : m.entry jr a = some (.dir J))
    (h : WalFs.TDesc m J j) : WalFs.TDesc m jr j := by
  induction h with
  | refl => exact .step _ _ _ .refl he
  | step K b K' _ he' ih => exact .step K b K' ih he'

/-- **A directory under another root is given back by the WAL area's crash boot**: `bootRest` holds every
directory of the tree below a root `jd` other than the area's `jr` (roots do not nest, `TreeWf`). -/
theorem mem_bootRest_desc {R : Roots} {m : Tree} (hw : TreeWf R m) {r rd : GoString} {jr jd j : Ino}
    (hr : (r, jr) ∈ R) (hd : (rd, jd) ∈ R) (hne : jd ≠ jr) (hj : WalFs.TDesc m jd j) (hjm : j ∈ m) :
    j ∈ WalFs.bootRest m jr := by
  have hu := WalFs.uniqNames_of_wf hw
  have key : WalFs.TDesc m jr j → False := fun h => by
    rcases WalFs.tDesc_forest hu hj h with d | d
    · exact hne (WalFs.tDesc_root hw hr d)
    · exact hne (WalFs.tDesc_root hw hd d).symm
  refine List.mem_filter.2 ⟨WalFs.mem_dom.2 hjm, decide_eq_true (fun ht => ?_)⟩
  unfold WalFs.bootTaken at ht
  rcases List.mem_cons.1 ht with rfl | ht
  · exact key .refl
  rcases List.mem_append.1 ht with h | h
  · obtain ⟨⟨a, J⟩, hJ, e⟩ := List.mem_map.1 h
    simp only at e; subst e
    exact key (.step _ _ _ .refl (WalFs.mem_bootWals.1 hJ).2)
  · obtain ⟨⟨a, j'⟩, hj', e⟩ := List.mem_map.1 h
    simp only at e; subst e
    obtain ⟨-, J, he, hdd, -⟩ := WalFs.mem_bootSubs.1 hj'
    exact key (tDesc_pre he hdd)

/-- **The spine `jd/member/snap` is in `bootRest`** (the WAL area's root `jr` another root). -/
theorem spine_bootRest {R : Roots} {m : Tree} (hw : TreeWf R m) {r dd : GoString} {jr jd jm J : Ino}
    (hr : (r, jr) ∈ R) (hd : (dd, jd) ∈ R) (hne : jd ≠ jr)
    (h1 : m.entry jd go!"member" = some (.dir jm)) (h2 : m.entry jm go!"snap" = some (.dir J)) :
    jd ∈ WalFs.bootRest m jr ∧ jm ∈ WalFs.bootRest m jr ∧ J ∈ WalFs.bootRest m jr := by
  obtain ⟨hjd, hjm, hJ, -⟩ := spineDirs hw hd h1 h2
  have d1 : WalFs.TDesc m jd jm := .step _ _ _ .refl h1
  exact ⟨mem_bootRest_desc hw hr hd hne .refl hjd, mem_bootRest_desc hw hr hd hne d1 hjm,
    mem_bootRest_desc hw hr hd hne (.step _ _ _ d1 h2) hJ⟩

end restSpine

section claimsIn
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- A claim's fraction discarded (persistent). -/
theorem osNames_persist (j : Ino) (N : NameSet) (dq : DFrac) (h : NamesH) :
    osNames (GF := GF) j N dq h ⊢ |==> osNames j N DFrac.discard h := by
  by_cases hN : N = .only []
  · subst hN
    unfold osNames
    simp only [ite_true]
    iintro %H; imodintro; ipureintro; exact H
  · rw [osNames_of_ne _ _ hN, osNames_of_ne _ _ hN]
    unfold gElem
    letI := (gooseOsGS (L := hG.goose_localGS)).osAllG
    exact wand_entails (ghostMapElem_persist _ _ dq h)

/-- **A fresh claim on one name, half kept and half made durable**: at a generation whose history logs nothing, the
claim on `b` at `j` (taken from the history) naming the directory `j'` gives a half of it and the durable spine's
step (the discarded half, its crash promise at the committed bound `0`). -/
theorem osNames_fresh_dur (V : Hist) (hV : V.2 = []) (j j' : Ino) (b : GoString) (cs : List GoString) (J : Ino)
    (hb : V.now.entry j b = some (.dir j')) :
    ⊢ osCommitLb (GF := GF) 0 -∗ osNames j (.only [b]) (DFrac.own 1) (namesOf V j (.only [b])) -∗
      osSpineDur j' cs J ==∗
      osNames j (.only [b]) (DFrac.own (1 : Qp).half) (namesOf V j (.only [b])) ∗ osSpineDur j (b :: cs) J := by
  iintro #Hlb Hn Hs
  have hf := (osNames_frac (L := hG.goose_localGS) j (.only [b]) (1 : Qp).half (1 : Qp).half
    (namesOf V j (.only [b]))).1
  rw [Qp.half_add_half] at hf
  icases hf $$ Hn with ⟨Hn1, Hn2⟩
  imod osNames_persist j (.only [b]) _ _ $$ Hn2 with #Hd
  imodintro
  iframe Hn1
  rw [osSpineDur_cons]
  iexists namesOf V j (.only [b]), j'
  iframe Hd Hs
  isplitr
  · ipureintro; rw [namesOf_only_cur]; exact hb
  iunfold nameCrash
  iexists 0
  iframe Hlb
  ipureintro
  exact crashLeaves_fresh V hV j b _ hb

/-- **`snapClaims_new` over any list of whole claims holding the spine** (`walBootCrash`'s `bootRest`), at a
generation whose history logs nothing: the path `dd/member/snap` at the fraction `½`, the spine `member/snap`
durable from `jd` (`srvCrashRowsK`'s), and the snapshot directory's whole claim. -/
theorem snapClaims_newIn (R : Roots) (V : Hist) (hV : V.2 = []) (ds : List Ino) (dd sd : GoString) (jd jm J : Ino)
    (E : CoPset) (hE : ↑osShN ⊆ E) (hwf : TreeWf R V.now) (hR : RootsOk R) (hd : (dd, jd) ∈ R)
    (hsd : sd = joinPath dd [go!"member", go!"snap"])
    (h1 : V.now.entry jd go!"member" = some (.dir jm)) (h2 : V.now.entry jm go!"snap" = some (.dir J))
    (hjd : jd ∈ ds) (hjm : jm ∈ ds) (hJ : J ∈ ds) :
    ⊢ osSharedInv (GF := GF) R -∗ osCommitLb 0 -∗
      ([∗list] j ∈ ds, osNames j (.except []) (DFrac.own 1) (namesOf V j (.except []))) ={E}=∗
      osPathS R sd (DFrac.own (1 : Qp).half) J ∗ osSpineDur jd [go!"member", go!"snap"] J ∗
      osNames J (.except []) (DFrac.own 1) (namesOf V J (.except [])) := by
  subst hsd
  obtain ⟨-, -, -, hne1, hne2, hne3⟩ := spineDirs hwf hd h1 h2
  iintro #Hsh #Hlb Hall
  icases (BigSepL.bigSepL_perm (List.perm_cons_erase hjd)).1 $$ Hall with Hall
  icases BigSepL.bigSepL_cons.1 $$ Hall with ⟨Hd, Hall⟩
  icases (BigSepL.bigSepL_perm (List.perm_cons_erase
    ((List.mem_erase_of_ne (Ne.symm hne1)).2 hjm))).1 $$ Hall with Hall
  icases BigSepL.bigSepL_cons.1 $$ Hall with ⟨Hm, Hall⟩
  icases (BigSepL.bigSepL_perm (List.perm_cons_erase
    ((List.mem_erase_of_ne (Ne.symm hne3)).2
      ((List.mem_erase_of_ne (Ne.symm hne2)).2 hJ)))).1 $$ Hall with Hall
  icases BigSepL.bigSepL_cons.1 $$ Hall with ⟨HJ, -⟩
  imod WalFs.osNames_split_only _ R V jd E hE [go!"member"] [] (by simp) (by simp) $$ Hsh Hd
    with ⟨-, Hd⟩
  icases BigSepL.bigSepL_singleton.1 $$ Hd with Hd
  imod WalFs.osNames_split_only _ R V jm E hE [go!"snap"] [] (by simp) (by simp) $$ Hsh Hm
    with ⟨-, Hm⟩
  icases BigSepL.bigSepL_singleton.1 $$ Hm with Hm
  ihave Hs0 : osSpineDur J [] J $$ []
  · rw [osSpineDur_nil]; ipureintro; rfl
  imod osNames_fresh_dur V hV jm J go!"snap" [] J h2 $$ Hlb Hm Hs0 with ⟨Hm, Hs1⟩
  imod osNames_fresh_dur V hV jd jm go!"member" [go!"snap"] J h1 $$ Hlb Hd Hs1 with ⟨Hd, Hs2⟩
  imodintro
  iframe HJ Hs2
  unfold osPathS
  iexists dd, jd, [go!"member", go!"snap"]
  isplitl []
  · ipureintro
    refine ⟨hR, hd, ?_, rfl⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact nameOk_member
    · exact bootSnap.nameOk_snap
  simp only [osSpine]
  iexists _, jm
  iframe Hd
  isplitl []
  · ipureintro; rw [namesOf_only_cur]; exact h1
  iexists _, J
  iframe Hm
  isplitl [] <;> ipureintro
  · rw [namesOf_only_cur]; exact h2
  · rfl

end claimsIn

section joint
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
include sem

/-- **The new generation's tree, split** (B4-R item 2; `MemberBoot`'s steps after the WAL files are taken, from
`crashRest_treeS'` on): at a crash of `L` into `L'`, the files `Dw` taken, the old generation's shared mode, the new
generation's `osInv` and the crash rest give the new history logging nothing, the new generation's shared mode, the
WAL directory's call permission (its root `r`), the snapshot directory's slots and its remaining pieces (path, call
permission, the claim on its other names: `snapDir_split`'s), the backend's name row for whatever file the tree names
`db` (`bkNameF_fresh`, the wand `bkRowNext.law` takes), and the crash rest switched (`tt = true`). -/
theorem treeSplitK (L L' : GooseLocalGS GF) (Q : OsState → OsState → Prop) (Dw : List Ino) (V' : Hist) (R : Roots)
    (dd sd r dir : GoString) (jd jm J jr : Ino) (E : CoPset) (hE : ↑osShN ⊆ E)
    (hwf : TreeWf R V'.now) (hR : RootsOk R) (hd : (dd, jd) ∈ R)
    (hsd : sd = joinPath dd [go!"member", go!"snap"])
    (h1 : V'.now.entry jd go!"member" = some (.dir jm)) (h2 : V'.now.entry jm go!"snap" = some (.dir J))
    (hr : (r, jr) ∈ R) (hne : dd ≠ r) (hu : IsUnder r dir) (hfit : ∀ i, PathFits (snap.snapDBPath sd i)) :
    ⊢ osSharedInv (L := etcd_dist.atCtx L) R -∗ osInv (L := etcd_dist.atCtx L') -∗
      crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) Dw false V' ={E}=∗
      ⌜V'.2 = []⌝ ∗ osSharedInv (L := etcd_dist.atCtx L') R ∗ osCallPerm (L := etcd_dist.atCtx L') (callKey R dir) 1 ∗
      ([∗list] i ∈ snap.allW64, snapCrash.snapSlotF (hG := ⟨G, etcd_dist.atCtx L'⟩) sd J V' i) ∗
      (∃ (q' qc' : Qp), osPathS (L := etcd_dist.atCtx L') R sd (DFrac.own q') J ∗ osCallPerm (L := etcd_dist.atCtx L') (callKey R sd) qc' ∗
        osNames (L := etcd_dist.atCtx L') J (.except snap.snapDirNames) (DFrac.own 1) (namesOf V' J (.except snap.snapDirNames))) ∗
      (∀ i' : Ino, ⌜V'.now.entry J go!"db" = some (.file i')⌝ -∗ bkNameF (hG := ⟨G, etcd_dist.atCtx L'⟩) R J i') ∗
      crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) Dw true V' := by
  iintro #Hsh #Hosi Hrest
  imod crashRest_treeS' Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') Dw V' R E hE $$ Hsh Hrest with ⟨%hV2, Hsh', Hrest⟩
  iunfold osShared at Hsh'
  icases Hsh' with ⟨#Hsh1, -, Hperms, -, Hall⟩
  imod snapClaims_new (hG := ⟨G, etcd_dist.atCtx L'⟩) R V' dd sd jd jm J E hE hwf hR hd hsd h1 h2 $$ Hsh1 Hall with ⟨Hp, HJ⟩
  icases osCallPerms_two (hG := ⟨G, etcd_dist.atCtx L'⟩) R dd r sd dir jd jr hR hd hr hne
    (by rw [hsd]; exact isUnder_joinPath _ _) hu $$ Hperms with ⟨Hcs, Hcw⟩
  imod snapDir_split (hG := ⟨G, etcd_dist.atCtx L'⟩) R sd J V' 1 1 E hE hfit $$ Hosi Hsh1 Hp Hcs HJ
    with ⟨Hslots, Hdbn, %q', %qc', Hp', Hcs', Hex⟩
  imod osCommitLb_zero (L := etcd_dist.atCtx L') with #Hlb
  imodintro
  iframe Hsh1 Hcw Hslots Hrest
  isplitr; · ipureintro; exact hV2
  isplitl [Hp' Hcs' Hex]
  · iexists q', qc'; iframe Hp' Hcs' Hex
  iapply (bkNameF_fresh (hG := ⟨G, etcd_dist.atCtx L'⟩) R V' hV2 J) $$ Hsh1 Hlb Hdbn

/-- **The new generation's tree, split, with the WAL area kept** (B4-R item 2, v2): `treeSplitK` with the keep-form
WAL row's area rebuilt at `L'` (as `memberCrash.memberWal_crashBoot`). From the WAL area's invariant at `L`
(`walAreaOk`, `walImgRow`'s `walAreaHeld`), its crash token (`srvCrashRowsK`), `crashed`, the new generation's `osInv`
and the crash rest (premise `Q` giving W1, the files `D` taken before, none in the area): `walInv_crash`, then the tree's
crash (`crashRest_treeS'`), then the area's crash boot (`walBootCrash`, which takes every directory's whole claim and
gives back `bootRest`), then the snapshot directory's claims out of `bootRest` (the spine is under the data directory's
root, not the area's: `spine_bootRest`). It gives the WAL's new generation `W'` (crash view, lock and crash tokens, the
area at `W'`, the area root's claim on its other names), the new shared mode, the area root's whole call permission,
the snapshot directory's slots and pieces, the whole claim on its name `db` (raw; `bkNameF_fresh` makes it the
`bkNameF@L'` wand, B4R-W4 2026-12-06: so that `memberKeepR_crash_law_holds` can hand it to T10's second phase), and the
crash rest switched with the area's files taken. -/
theorem treeSplitKW (L L' : GooseLocalGS GF) (a : WalA GF) (Q : OsState → OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Hist) (D : List Ino)
    (hD : ∀ i ∈ D, ¬ WalFs.InAreaDir V'.now a.jr i) (hr : (a.r, a.jr) ∈ a.R)
    (dd sd : GoString) (jd jm J : Ino) (hd : (dd, jd) ∈ a.R) (hne : dd ≠ a.r)
    (hsd : sd = joinPath dd [go!"member", go!"snap"])
    (h1 : V'.now.entry jd go!"member" = some (.dir jm)) (h2 : V'.now.entry jm go!"snap" = some (.dir J))
    (hfit : ∀ i, PathFits (snap.snapDBPath sd i)) (E : CoPset) (hE : ↑WalFs.walN ⊆ E) (hE' : ↑osShN ⊆ E) :
    letI := a.ext; letI := a.semOk; letI := a.has;
    ⊢ WalFs.walAreaOk (L := etcd_dist.atCtx L) (W := a.W) walCodec walSrvMr a.R a.jr a.r -∗
      WalFs.walCrashTok (W := a.W) -∗ crashed (hC := (etcd_dist.atCtx L).goose_crashGS) -∗
      osInv (L := etcd_dist.atCtx L') -∗
      crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) D false V' ={E}=∗
      ∃ (W' : WalFs.WalGS GF) (D' : List Ino),
        WalFs.walCrashWal a.W W' ∗ WalFs.walUnlockedTok (W := W') ∗ WalFs.walCrashTok (W := W') ∗
        WalFs.walAreaOk (L := etcd_dist.atCtx L') (W := W') walCodec walSrvMr a.R a.jr a.r ∗
        WalFs.walAreaRes (L := etcd_dist.atCtx L') (W := W') a.jr ∗
        osNames (L := etcd_dist.atCtx L') a.jr ((NameSet.except []).inter (WalFs.bootOthers V'.now a.jr))
          (DFrac.own 1) (namesOf V' a.jr ((NameSet.except []).inter (WalFs.bootOthers V'.now a.jr))) ∗
        osSharedInv (L := etcd_dist.atCtx L') a.R ∗ osCallPerm (L := etcd_dist.atCtx L') (callKey a.R a.r) 1 ∗
        ⌜W'.roots = a.R ∧ TreeWf a.R V'.now ∧ V'.2 = [] ∧ ∀ i ∈ D', WalFs.InAreaDir V'.now a.jr i⌝ ∗
        ([∗list] i ∈ snap.allW64, snapCrash.snapSlotF (hG := ⟨G, etcd_dist.atCtx L'⟩) sd J V' i) ∗
        (∃ (q' qc' : Qp), osPathS (L := etcd_dist.atCtx L') a.R sd (DFrac.own q') J ∗
          osCallPerm (L := etcd_dist.atCtx L') (callKey a.R sd) qc' ∗
          osNames (L := etcd_dist.atCtx L') J (.except snap.snapDirNames) (DFrac.own 1)
            (namesOf V' J (.except snap.snapDirNames))) ∗
        osSpineDur (hG := ⟨G, etcd_dist.atCtx L'⟩) jd [go!"member", go!"snap"] J ∗
        osNames (L := etcd_dist.atCtx L') J (.only [go!"db"]) (DFrac.own 1) (namesOf V' J (.only [go!"db"])) ∗
        crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) (D' ++ D) true V' := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro #Hok Hct Hcr #Hosi Hrest
  iunfold WalFs.walAreaOk at Hok
  icases Hok with ⟨#Hinv, -, #Hsh, %hrb, %henc, -⟩
  imod osSharedInv_rootsOk (L := etcd_dist.atCtx L) a.R (E := E) hE' $$ Hsh with %hRok
  imod WalFs.walInv_crash walCodec walCodec_ok walSrvMr Q hQ ⟨G.gooseAllG⟩ (etcd_dist.atCtx L)
    (etcd_dist.atCtx L') a.W a.R a.jr a.r V' D hD E hE hE' $$
    Hinv Hcr Hct Hsh Hrest with ⟨%W', %s', %D', Hcw, %hp, Hst, -, Hu, Hct', Hbf, Hrest⟩
  obtain ⟨hWR, -, -, hbd, hdr, hwf, hx, hfr, hD'⟩ := hp
  imod crashRest_treeS' Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') (D' ++ D) V' a.R E hE' $$ Hsh Hrest
    with ⟨%hV2, Hsh', Hrest⟩
  iunfold osShared at Hsh'
  icases Hsh' with ⟨#Hsh1, #Hab, Hperms, -, Hall⟩
  imod WalFs.walBootCrash walCodec walCodec_ok walSrvMr (etcd_dist.atCtx L') W' a.R a.jr a.r s' V' hV2 hRok hr hwf
    hbd hdr (WalFs.bootFo_of hx hfr) hrb henc hWR E hE' $$ Hosi Hsh1 Hab Hst Hbf Hall with ⟨Hok', Hres, Hjr, Hrest'⟩
  have hjne : jd ≠ a.jr := by
    intro e; subst e
    exact hne (congrArg Prod.fst (FromMathlib.inj_on_of_nodup_map hRok.2.1 hd hr rfl))
  obtain ⟨hbd1, hbd2, hbd3⟩ := spine_bootRest hwf hr hd hjne h1 h2
  imod osCommitLb_zero (L := etcd_dist.atCtx L') with #Hlb
  imod snapClaims_newIn (hG := ⟨G, etcd_dist.atCtx L'⟩) a.R V' hV2 (WalFs.bootRest V'.now a.jr) dd sd jd jm J E hE'
    hwf hRok hd hsd h1 h2 hbd1 hbd2 hbd3 $$ Hsh1 Hlb Hrest' with ⟨Hp, #Hsp, HJ⟩
  icases osCallPerms_two (hG := ⟨G, etcd_dist.atCtx L'⟩) a.R dd a.r sd a.r jd a.jr hRok hd hr hne
    (by rw [hsd]; exact isUnder_joinPath _ _) (.inl rfl) $$ Hperms with ⟨Hcs, Hcw'⟩
  imod snapDir_split (hG := ⟨G, etcd_dist.atCtx L'⟩) a.R sd J V' (1 : Qp).half 1 E hE' hfit $$ Hosi Hsh1 Hp Hcs HJ
    with ⟨Hslots, Hdbn, %q', %qc', Hp', Hcs', Hex⟩
  imodintro
  iexists W', D'
  iframe Hcw Hu Hct' Hok' Hres Hjr Hsh1 Hcw' Hslots Hrest Hsp
  isplitr; · ipureintro; exact ⟨hWR, hwf, hV2, hD'⟩
  isplitl [Hp' Hcs' Hex]
  · iexists q', qc'; iframe Hp' Hcs' Hex
  iexact Hdbn

end joint

end crashK
end EtcdGrove
end Perennial
