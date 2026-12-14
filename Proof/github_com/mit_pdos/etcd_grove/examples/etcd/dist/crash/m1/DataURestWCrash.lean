/- Lean-first (no Rocq counterpart).

**The laws of `RestDBw`, the one formula of the data directory at rest** (I-F, I-B, I-S; coordinator 2026-12-12,
Data/K1 step 1; `DataURestW.lean`):

* **a level's depth is raised** (`lvlRow_raise`): a spine level whose whole claim, settled, names the child directory
  (what `TouchDirAll`'s `Mkdir` and the parent's sync leave) is the level at the child's value `some`, the child's name
  split off into the durable link; `lvlRow_none` reads the level at `none` as its whole claim;
* **a crash keeps the durable part** (`restDBw_crash`, modeled on `restDB_crash`): `RestDBw` beside the WAL `w` of
  generation `L`, the crash glue's data share (`dataInU`) and the request-id issuer's crash rest give `RestDBw` beside
  the crashed WAL `w'` of `L'` at the same abstract state and the same spine depth: each level's claim crosses settled
  with its probe, the durable links cross (`osSpineDur_crash`), the `db` file crosses settled (`fileHoldsMDurCI_crash`)
  with its image row (`dbCertAt_crash`, `dbCertAt_gen`), and the snapshot directory keeps its durably named files
  (`snapDirRawM_crash`) under the removal law at `w'` (`rmLawW_crash`). The proof reads the depth values (it must: a
  missing directory has no claim to crash); no consumer does.

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURestW
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURestDCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirRawSaved

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust (atCtxD)

/-! ## A level's rows -/

section level
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- A level at the child's value `some`: the claim off the child, the durable link (and its copy, `linkCopy`). -/
theorem lvlRow_some (L : GooseLocalGS GF) (j : Ino) (h : NamesH) (child : GoString) (x : Ino × NamesH)
    {w top : Bool} {gc : Option GoString} {kq : Option Qp} :
    lvlRow L j h child (some x) w false top gc kq = iprop(⌜lvlOwnP j h child top⌝ ∗
      osNames (L := atCtxD L) j (.except [child]) (lvlDq w) h ∗
      lvlTouch L h w ∗
      osSpineDur (hG := ⟨G, atCtxD L⟩) j [child] x.1 ∗ linkCopy L j child gc x ∗ linkKeep L j child kq x) := by
  unfold lvlRow
  simp only [lvlOff, lvlH, lvlLink, Option.toList_some, List.map_cons, List.map_nil, orow_some, reduceCtorEq, false_implies,
    _root_.and_true]

/-- A level at the child's value `none`: the whole claim, the child absent. -/
theorem lvlRow_none (L : GooseLocalGS GF) (j : Ino) (h : NamesH) (child : GoString) {w top : Bool}
    {gc : Option GoString} {kq : Option Qp} :
    lvlRow L j h child none w false top gc kq = iprop(⌜lvlOwnP j h child top ∧ h.cur !! child = none⌝ ∗
      osNames (L := atCtxD L) j (.except []) (lvlDq w) h ∗
      lvlTouch L h w ∗ iprop(emp)) := by
  unfold lvlRow
  simp only [lvlOff, lvlH, lvlLink, Option.toList_none, List.map_nil, orow_none, _root_.forall_const]

/-- (Data/K1 lead 25) A level whose child link is pending: the claim off the child, half the link claim. -/
theorem lvlRow_pend (L : GooseLocalGS GF) (j : Ino) (h : NamesH) (child : GoString) (o : Option (Ino × NamesH))
    {w top : Bool} {gc : Option GoString} {kq : Option Qp} :
    lvlRow L j h child o w true top gc kq = iprop(⌜lvlOwnP j h child top ∧ (o = none → h.cur !! child = none)⌝ ∗
      osNames (L := atCtxD L) j (.except [child]) (lvlDq w) (h.restrict j (.except [child])) ∗
      lvlTouch L h w ∗
      ∃ h1 : NamesH, ⌜linkPend j child o h1 (lvlFactK j h child) ∧ linkFacts j child gc o h1 (lvlFactK j h child)⌝ ∗
        osNames (L := atCtxD L) j (.only [child]) (DFrac.own (1 : Qp).half) h1) := rfl

/-- (Data/K1 lead 27) **The durable link's copy from the durable link itself**, when the child level's facts hold
at every crash (a fresh claim after a crash, a settled one). -/
theorem linkCopy_of_spine (L : GooseLocalGS GF) (j : Ino) (child : GoString) (gc : Option GoString)
    (x : Ino × NamesH) (hf : ∀ g, gc = some g → ∀ K, lvlFactK x.1 x.2 g K) :
    osSpineDur (hG := ⟨G, atCtxD L⟩) j [child] x.1 ⊢ linkCopy L j child gc x := by
  iintro Hs
  rcases gc with _ | g
  · simp only [linkCopy]; iempintro
  simp only [linkCopy]
  rw [osSpineDur_cons (hG := ⟨G, atCtxD L⟩)]
  icases Hs with ⟨%hl, %J, Hn, -, -, -⟩
  iexists hl
  iframe Hn
  ipureintro
  intro g' x' e1 e2 K _ _
  cases e1; cases e2
  exact hf g rfl K

/-- (Data/K1 lead 30, ledger "the member path's fraction") **The kept half of a fresh durable link**: the half
`osNames_fresh_dur` returns of the claim naming the child. -/
theorem linkKeep_of_fresh (L : GooseLocalGS GF) (V : Hist) (j : Ino) (child : GoString) (x : Ino × NamesH)
    (hb : V.now.entry j child = some (.dir x.1)) {kq : Option Qp} (hq : kq = some (1 : Qp).half) :
    osNames (L := atCtxD L) j (.only [child]) (DFrac.own (1 : Qp).half) (namesOf V j (.only [child])) ⊢
      linkKeep L j child kq x := by
  subst hq
  iintro H
  simp only [linkKeep, orow_some]
  iexists namesOf V j (.only [child])
  iframe H
  ipureintro
  rw [Perennial.EtcdGrove.memberCrash.namesOf_only_cur]; exact hb

/-- The probe row reads only the claim's `.touch`. -/
theorem touchLeft_congr (L : GooseLocalGS GF) {h h' : NamesH} (e : h.cur !! go!".touch" = h'.cur !! go!".touch") :
    touchLeft (hG := ⟨G, atCtxD L⟩) h = touchLeft (hG := ⟨G, atCtxD L⟩) h' := by
  unfold touchLeft; rw [e]

/-- A claim restricted to names `M` holds nothing at the others, at any crash. -/
theorem valAfter_restrict_notW (h : NamesH) (j : Ino) (M : NameSet) (K : Nat → Prop) (b : GoString)
    (hb : ¬ M.Mem b) : (h.restrict j M).valAfter j K b = none := by
  classical
  unfold NamesH.valAfter
  split
  · rename_i xe hxe
    have hm := List.mem_of_getLast? hxe
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hm).1
    exact restrictN_lookup_not _ _ _ hb
  · exact restrictN_lookup_not _ _ _ hb

/-- A settled claim restricted is settled. -/
theorem namesSettled_restrict {j : Ino} {h : NamesH} (hs : namesSettled j h) (M : NameSet) :
    namesSettled j (h.restrict j M) := by
  classical
  intro K b
  by_cases hb : M.Mem b
  · rw [NamesH.valAfter_restrict h j M K b hb, hs K b]
    exact (restrictN_lookup _ _ _ hb).symm
  · rw [valAfter_restrict_notW h j M K b hb]
    exact (restrictN_lookup_not _ _ _ hb).symm

/-- (Data/K1 lead 17) A claim settled but for its probe, restricted, is so. -/
theorem probeSettled_restrict {j : Ino} {h : NamesH} (hs : probeSettled j h) (M : NameSet) :
    probeSettled j (h.restrict j M) := by
  classical
  intro K
  refine ⟨fun b hb => ?_, ?_⟩
  · by_cases hm : M.Mem b
    · rw [NamesH.valAfter_restrict h j M K b hm, (hs K).1 b hb]
      exact (restrictN_lookup _ _ _ hm).symm
    · rw [valAfter_restrict_notW h j M K b hm]
      exact (restrictN_lookup_not _ _ _ hm).symm
  · unfold touchP
    by_cases hm : M.Mem go!".touch"
    · rw [NamesH.valAfter_restrict h j M K _ hm]; exact (hs K).2
    · rw [valAfter_restrict_notW h j M K _ hm]; exact .inl rfl

/-- (Data/K1 lead 31, ledger "the pending link's facts hold at the crashes the level's own facts hold") A level's facts
at a crash, its claim restricted to any names `M`, are so. -/
theorem lvlFactK_restrict {j : Ino} {h : NamesH} {child : GoString} {K : Nat → Prop} (hf : lvlFactK j h child K)
    (M : NameSet) : lvlFactK j (h.restrict j M) child K := by
  classical
  refine ⟨fun b hb => ?_, ?_, fun b hb => ?_⟩
  · by_cases hm : M.Mem b
    · rw [NamesH.valAfter_restrict h j M K b hm, hf.1 b hb]
      exact (restrictN_lookup _ _ _ hm).symm
    · rw [valAfter_restrict_notW h j M K b hm]
      exact (restrictN_lookup_not _ _ _ hm).symm
  · have h2 := hf.2.1
    unfold touchP at h2 ⊢
    by_cases hm : M.Mem go!".touch"
    · rw [NamesH.valAfter_restrict h j M K _ hm]; exact h2
    · rw [valAfter_restrict_notW h j M K _ hm]; exact .inl rfl
  · by_cases hm : M.Mem b
    · rw [NamesH.valAfter_restrict h j M K b hm] at hb; exact hf.2.2 b hb
    · rw [valAfter_restrict_notW h j M K b hm] at hb; cases hb

/-- (Data/K1 lead 31) A top level's own facts, its claim restricted to any names `M`, are so. -/
theorem lvlOwnP_restrict {j : Ino} {h : NamesH} {child : GoString} (hf : lvlOwnP j h child true) (M : NameSet) :
    lvlOwnP j (h.restrict j M) child true := by
  classical
  refine ⟨probeSettled_restrict hf.1 M, fun K b hb => ?_⟩
  by_cases hm : M.Mem b
  · rw [NamesH.valAfter_restrict h j M K b hm] at hb; exact hf.2 K b hb
  · rw [valAfter_restrict_notW h j M K b hm] at hb; cases hb

/-- (I-F; coordinator 2026-12-12, Data/K1 step 1) **A level's depth is raised**: a spine level whose whole claim `h`,
settled, names the child directory `J` (after `TouchDirAll`'s `Mkdir` of the child and the parent's sync,
`fileutil.go:36-45`), with only the probe and the child ever named in it, is the level at the child's value
`some (J, x)` at the claim off the child: the child's name is split off and made the durable link (`nameCrash` at the
committed bound 0: every crash of a settled claim leaves the name). -/
theorem lvlRow_raise (L : GooseLocalGS GF) (R : Roots) (j J : Ino) (h : NamesH) (child : GoString)
    (x : Ino × NamesH) (hx : x.1 = J) (hct : child ≠ go!".touch") (hset : probeSettled j h)
    (hJ : h.cur !! child = some (.dir J))
    (hn : ∀ (K : Nat → Prop) b, (h.valAfter j K b).isSome → b ∈ [go!".touch", child]) {gc : Option GoString}
    (hf : linkFacts j child gc (some x) (h.restrict j (.only [child]))) :
    ⊢ osSharedInv (L := atCtxD L) R -∗ osNames (L := atCtxD L) j (.except []) (DFrac.own 1) h -∗
      touchLeft (hG := ⟨G, atCtxD L⟩) h ={⊤}=∗
      lvlRow L j (h.restrict j (.except [child])) child (some x) false false true gc := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  subst hx
  iintro #Hsh Hn Ht
  have hb : (NameSet.except ([] : List GoString)).inter [child] = .only [child] := by simp [NameSet.inter]
  have hb2 : (NameSet.except ([] : List GoString)).diff [child] = .except [child] := rfl
  have hsp := osNames_split (L := atCtxD L) R j (.except []) [child] h (E := ⊤) (by simp)
  rw [hb, hb2] at hsp
  imod hsp $$ Hsh Hn with ⟨H1, H2⟩
  imod crashK.osNames_persist j (.only [child]) _ _ $$ H1 with #H1
  imod osCommitLb_zero (L := atCtxD L) with #Hlb
  have hmem : (NameSet.only [child]).Mem child := by simp [NameSet.Mem]
  have htm : (NameSet.except [child]).Mem go!".touch" := mem_exceptOne (Ne.symm hct)
  imodintro
  rw [lvlRow_some, linkKeep_none]
  isplitr
  · ipureintro
    refine ⟨probeSettled_restrict hset _, fun K b hb' => ?_⟩
    by_cases hbm : (NameSet.except [child]).Mem b
    · rw [NamesH.valAfter_restrict h j _ K b hbm] at hb'; exact hn K b hb'
    · rw [valAfter_restrict_notW h j _ K b hbm] at hb'; cases hb'
  iframe H2
  ihave Hcp : linkCopy L j child gc x $$ []
  · rcases gc with _ | g
    · simp only [linkCopy]; iempintro
    simp only [linkCopy]
    iexists h.restrict j (.only [child])
    iframe H1
    ipureintro; exact hf
  isplitl [Ht]
  · simp only [lvlTouch]
    rw [touchLeft_congr (h := h.restrict j (.except [child])) (h' := h) L (restrictN_lookup _ _ _ htm)]; iexact Ht
  iframe Hcp
  rw [osSpineDur_cons]
  iexists h.restrict j (.only [child]), x.1
  iframe H1
  isplitr
  · ipureintro
    show restrictN (.only [child]) h.cur !! child = some (.dir x.1)
    rw [restrictN_lookup _ _ _ hmem]; exact hJ
  isplitl
  · iunfold nameCrash
    iexists 0
    iframe Hlb
    ipureintro
    intro K _
    rw [NamesH.valAfter_restrict h j (.only [child]) K child hmem, (hset K).1 child hct, hJ]
  · rw [osSpineDur_nil]; ipureintro; rfl

/-- **The data root's rights at rest at `L'`** (`dataRootW`), from the crash glue's (the root's call permission, before
the snapshot directory exists) or the durable spine at the root (after). -/
theorem dataRootW_of (L' : GooseLocalGS GF) (c : DataNU) (R : Roots) (hR : RootsOk R) (jd : Ino)
    (hrd : (c.dd, jd) ∈ R) (os : Option (Ino × NamesH)) :
    ⊢ osInv (L := atCtxD L') -∗ osAboveInv (L := atCtxD L') -∗ osSharedInv (L := atCtxD L') R -∗
      (∃ jd, ⌜(c.dd, jd) ∈ R⌝ ∗ osPathS (L := atCtxD L') R c.dd (DFrac.own 1) jd) -∗
      orow os (fun s => osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] s.1)
        (osCallPerm (L := atCtxD L') (callKey R c.dd) 1) -∗
      dataRootW c L' R os := by
  iintro #Hos #Hab #Hsi ⟨%jd', %hrd', Hp⟩ Hcs
  have e := roots_root_unique R hR c.dd jd jd' hrd hrd'
  subst e
  iunfold dataRootW
  iframe Hos Hab Hsi
  iexists jd
  iframe Hp Hcs

/-- A path that is a root names the root's directory (a copy of `E/SrvKeepFlipE.lean`'s `osPathS_rootIno`, to keep that
module out of this cone). -/
theorem osPathS_rootInoW (L : GooseLocalGS GF) (R : Roots) (dd : GoString) (dq : DFrac) (j jd0 : Ino)
    (hjd : (dd, jd0) ∈ R) :
    ⊢ osPathS (L := atCtxD L) R dd dq j -∗ ⌜j = jd0 ∧ RootsOk R⌝ ∗ osPathS (L := atCtxD L) R dd dq j := by
  unfold osPathS
  iintro ⟨%r, %j0, %cs, %hp, Hs⟩
  obtain ⟨hR, hr, hcs, hpe⟩ := hp
  have hrd : r = dd := Classical.byContradiction fun hne =>
    (hR.2.2 (r, j0) hr).2 (dd, jd0) hjd hne (by rw [hpe]; exact isUnder_joinPath r cs)
  subst hrd
  have hcs0 : cs = [] := joinPath_inj hcs (by simp) (hpe.symm.trans (by simp [joinPath]))
  subst hcs0
  have hj0 := roots_root_unique R hR r j0 jd0 hr hjd
  subst hj0
  simp only [osSpine]
  icases Hs with %hj
  isplitr
  · ipureintro; exact ⟨hj.symm, hR⟩
  iexists r, j0, []
  isplitr
  · ipureintro; exact ⟨hR, hr, hcs, hpe⟩
  simp only [osSpine]
  ipureintro; exact hj

end level

/-! ## The crash -/

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The probe's kind, from its row. -/
theorem touchLeft_kind (L : GooseLocalGS GF) (h : NamesH) :
    touchLeft (hG := ⟨G, atCtxD L⟩) h ⊢
      ⌜h.cur !! go!".touch" = none ∨ ∃ i, h.cur !! go!".touch" = some (.file i)⌝ := by
  iintro Ht
  iunfold touchLeft at Ht
  icases Ht with (%ht | ⟨%i, %ht, -⟩)
  · ipureintro; exact .inl ht
  · ipureintro; exact .inr ⟨i, ht⟩

/-- (I-F, I-B, I-S; coordinator 2026-12-12, Data/K1 step 1; 42423a0f48c) **The data directory crosses a crash, keeping
its durable part, at any guard and removal row** (see the module docstring): the image row's guard weakens along `ho`
and the removal row along the persistent wand. As `restDB_crash`: the file system's configuration (`hfs`) and the data
directory's length bound (`hdf`) are the deployment's. `restDBw_crash` is it beside the WAL's crash. -/
theorem restDBwP_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    {o o' : Prop} (ho : o → o') (Wu Wu' : Ino × NamesH → Option NamesH → Prop) (W : Prop)
    (hWo : ∀ s u, Wu s u → u ≠ none → W ∨ u = some s.2) (hW' : ∀ s, Wu' s none) (Rm Rm' Rmr : w64 → IProp GF) (d : DA) (R : Roots)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) {P : Option ProbeW} {Kw : Option LinkW}
    {Sp : Option (Ino × NamesH)} :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ □ (∀ k, Rm k -∗ Rm' k) -∗ □ (∀ k, Rm' k -∗ Rmr k) -∗
      RestDBwP c img eqD o Wu Rm L d P Kw Sp -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      RestDBwP c img eqD o' Wu' Rm' L' d ∨ (⌜W ∧ d.db ≠ none⌝ ∗ RestDBwP c img eqD o' Wu' Rmr L' d.removed) := by
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  iintro #Himg #HRm #HRr HR Hin Hic
  iunfold RestDBwP at HR
  icases HR with ⟨%hpr, ⟨%R0, %jd, %hd, %om, %os, %M, %E, ⟨%hrd, %hmo, %hne, %hsn1, %hpa⟩, Hl0, Hl1, Hos, Hroot⟩,
    #Hid⟩
  iunfold dataRootW at Hroot
  icases Hroot with ⟨-, -, #Hsi0, -⟩
  iunfold dataInU at Hin
  icases Hin with ⟨%Dc, %Js, ⟨%hV2, %hw, %hJs, %hD⟩, Hr, #Hsi, #Hsi', Hcp, #Hos', #Hab, Hpath, HJs⟩
  imod osSharedInv_roots (L := atCtxD L) R0 ⊤ (by simp) $$ Hsi0 with Hr0
  imod osSharedInv_roots (L := atCtxD L) R ⊤ (by simp) $$ Hsi with Hr1
  ihave %eR := osRoots_agree (L := atCtxD L) R0 R $$ Hr0 Hr1
  subst eR
  imod osSharedInv_rootsOk (L := atCtxD L') (E := ⊤) R0 (by simp) $$ Hsi' with %hRok
  have hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"] :=
    Robust.snapDirOf_joinPath_root hRok hrd
  have hfit := snap.pathFits_snapDBPath hdf
  imod idPfxInv_crash (atCtxD L) (atCtxD L') (semL := sem) (semL' := sem) c.gen c.pfx $$ Hid Hic with #Hid'
  imod (osCommitLb_zero (L := atCtxD L)) with #Hlb
  -- (Data/K1 leads 25, 30) the link window: none, the member link pending, or the snapshot link pending
  have hK : Kw = none ∨ (∃ ow, Kw = some (false, ow)) ∨ ∃ ow, Kw = some (true, ow) := by
    rcases Kw with _ | ⟨_ | _, ow⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨ow, rfl⟩)
    · exact .inr (.inr ⟨ow, rfl⟩)
  rcases hK with rfl | ⟨ow, rfl⟩ | ⟨ow, rfl⟩
  rotate_left
  · ---------------------------------------------------------------- the member link pending: no `snap`
    obtain rfl : os = none := hpa.2.1 rfl
    have e0 : linkAt (some (false, ow)) false = true := rfl
    isimp only [e0, lvlRow_pend] at Hl0
    icases Hl0 with ⟨⟨⟨%ssd, %hn0⟩, -⟩, Hcd, -, %h1, ⟨%hlp, %hlf⟩, Hc1⟩
    isimp only [orow_none] at Hos
    have hmc : (NameSet.only [go!"member"]).Mem go!"member" := by simp [NameSet.Mem]
    -- every crash of the link claim leaves the member directory or nothing
    have hL : ∀ (K : Nat → Prop), h1.valAfter jd K go!"member" = none ∨
        ∃ x, om = some x ∧ h1.valAfter jd K go!"member" = some (.dir x.1) := by
      intro K
      rcases hlp.2.1 K (lvlFactK_of ssd hn0 K) with h | h
      · exact .inl h
      · rw [h, hlp.1]; rcases om with _ | x
        · exact .inl rfl
        · exact .inr ⟨x, rfl, rfl⟩
    rcases hom : om with _ | ⟨jm, hm⟩
    · -------------------------------------------------------------- no member directory made yet
      subst hom
      ihave Hcl : osClaims (atCtxD L) [((jd, NameSet.except [go!"member"], hd.restrict jd (.except [go!"member"])), lvlDq (probeAt P false)),
          ((jd, NameSet.only [go!"member"], h1), DFrac.own (1 : Qp).half)] $$ [Hcd Hc1]
      · iunfold osClaims
        iapply BigSepL.bigSepL_cons.2
        isplitl [Hcd]; · iexact Hcd
        iapply BigSepL.bigSepL_cons.2
        isplitl [Hc1]; · iexact Hc1
        iapply BigSepL.bigSepL_nil.2; iempintro
      imod crashRest_region' Q (atCtxD L) (atCtxD L') Dc true V' R0 _ 0 ⊤ (by simp) $$ Hsi Hr Hcl Hlb
        with ⟨%hRC, Hr, -⟩
      obtain ⟨K, -, -, hK3⟩ := hRC
      have eD : ∀ b, b ≠ go!"member" → V'.now.entry jd b = hd.valAfter jd K b := fun b hb =>
        (hK3 (jd, NameSet.except [go!"member"], hd.restrict jd (.except [go!"member"])) (by simp) b (mem_exceptOne hb)).trans (NamesH.valAfter_restrict hd jd _ K b (mem_exceptOne hb))
      have eL : V'.now.entry jd go!"member" = none := by
        rw [hK3 (jd, NameSet.only [go!"member"], h1) (by simp) _ hmc]
        rcases hL K with h | ⟨x, hx, -⟩
        · exact h
        · cases hx
      icases bigSepL_take (hJs jd hrd jd .refl) $$ HJs with ⟨Hjd, -⟩
      icases touch_crash Q (atCtxD L) (atCtxD L') Dc true V' jd (namesOf V' jd (.except []))
        (Robust.namesOf_except_cur' V' jd _) (by rw [eD _ (by decide)]; exact (ssd K).2)
        (fun i hi => hD jd hrd i hi jd _ .refl) $$ Hr with ⟨%D1, -, Ht1, -⟩
      icases touchLeft_kindK L' _ $$ Ht1 with ⟨%ht1, Ht1⟩
      imodintro
      ileft
      iunfold RestDBwP
      isplitr; · ipureintro; exact hpr
      iframe Hid'
      iexists R0, jd, namesOf V' jd (.except []), none, none, M, E
      isplitr; · ipureintro; exact ⟨hrd, fun _ => rfl, hne, hsn1, probeAgree_none _ _ _ _⟩
      rw [lvlRow_none]
      isplitl [Hjd Ht1]
      · iframe Hjd Ht1
        ipureintro
        refine ⟨⟨probeSettled_namesOf V' hV2 jd _ ht1, fun K' b hb => ?_⟩, ?_⟩
        · rw [namesOf_nil_settled V' hV2 jd _ K' b, Robust.namesOf_except_cur'] at hb
          by_cases hbm : b = go!"member"
          · subst hbm; rw [eL] at hb; cases hb
          · rw [eD b hbm] at hb; exact hn0 K b hb
        · rw [Robust.namesOf_except_cur']; exact eL
      isplitr; · rw [orow_none]; iempintro
      isplitl [Hos]
      · rw [orow_none]; icases Hos with ⟨%hME, Ha, -⟩; rw [linkNew_none, orow_none]; iframe Ha; ipureintro; exact ⟨hME.1, hME.2.1, hW'⟩
      iapply dataRootW_of L' c R0 hRok jd hrd none $$ Hos' Hab Hsi' Hpath [Hcp]
      rw [orow_none]; iexact Hcp
    · -------------------------------------------------------------- the member directory made, its link pending
      subst hom
      have e1 : linkAt (some (false, ow)) true = false := rfl
      isimp only [e1, orow_some, lvlRow_none] at Hl1
      icases Hl1 with ⟨⟨-, %hs0⟩, Hcm, -, -⟩
      ihave Hcl : osClaims (atCtxD L) [((jd, NameSet.except [go!"member"], hd.restrict jd (.except [go!"member"])), lvlDq (probeAt P false)),
          ((jd, NameSet.only [go!"member"], h1), DFrac.own (1 : Qp).half),
          ((jm, NameSet.except [], hm), lvlDq (probeAt P true))] $$ [Hcd Hc1 Hcm]
      · iunfold osClaims
        iapply BigSepL.bigSepL_cons.2
        isplitl [Hcd]; · iexact Hcd
        iapply BigSepL.bigSepL_cons.2
        isplitl [Hc1]; · iexact Hc1
        iapply BigSepL.bigSepL_cons.2
        isplitl [Hcm]; · iexact Hcm
        iapply BigSepL.bigSepL_nil.2; iempintro
      imod crashRest_region' Q (atCtxD L) (atCtxD L') Dc true V' R0 _ 0 ⊤ (by simp) $$ Hsi Hr Hcl Hlb
        with ⟨%hRC, Hr, -⟩
      obtain ⟨K, -, -, hK3⟩ := hRC
      have eD : ∀ b, b ≠ go!"member" → V'.now.entry jd b = hd.valAfter jd K b := fun b hb =>
        (hK3 (jd, NameSet.except [go!"member"], hd.restrict jd (.except [go!"member"])) (by simp) b (mem_exceptOne hb)).trans (NamesH.valAfter_restrict hd jd _ K b (mem_exceptOne hb))
      have eL : V'.now.entry jd go!"member" = h1.valAfter jd K go!"member" :=
        hK3 (jd, NameSet.only [go!"member"], h1) (by simp) _ hmc
      have eM : ∀ b, V'.now.entry jm b = hm.valAfter jm K b := fun b =>
        hK3 (jm, NameSet.except [], hm) (by simp) b (by simp [NameSet.Mem])
      rcases hL K with hL0 | ⟨x, hx, hL1⟩
      · ------------------------------------------------------------ the link lost: depth 0
        have eL0 : V'.now.entry jd go!"member" = none := eL.trans hL0
        icases bigSepL_take (hJs jd hrd jd .refl) $$ HJs with ⟨Hjd, -⟩
        icases touch_crash Q (atCtxD L) (atCtxD L') Dc true V' jd (namesOf V' jd (.except []))
          (Robust.namesOf_except_cur' V' jd _) (by rw [eD _ (by decide)]; exact (ssd K).2)
          (fun i hi => hD jd hrd i hi jd _ .refl) $$ Hr with ⟨%D1, -, Ht1, -⟩
        icases touchLeft_kindK L' _ $$ Ht1 with ⟨%ht1, Ht1⟩
        imodintro
        ileft
        iunfold RestDBwP
        isplitr; · ipureintro; exact hpr
        iframe Hid'
        iexists R0, jd, namesOf V' jd (.except []), none, none, M, E
        isplitr; · ipureintro; exact ⟨hrd, fun _ => rfl, hne, hsn1, probeAgree_none _ _ _ _⟩
        rw [lvlRow_none]
        isplitl [Hjd Ht1]
        · iframe Hjd Ht1
          ipureintro
          refine ⟨⟨probeSettled_namesOf V' hV2 jd _ ht1, fun K' b hb => ?_⟩, ?_⟩
          · rw [namesOf_nil_settled V' hV2 jd _ K' b, Robust.namesOf_except_cur'] at hb
            by_cases hbm : b = go!"member"
            · subst hbm; rw [eL0] at hb; cases hb
            · rw [eD b hbm] at hb; exact hn0 K b hb
          · rw [Robust.namesOf_except_cur']; exact eL0
        isplitr; · rw [orow_none]; iempintro
        isplitl [Hos]
        · rw [orow_none]; icases Hos with ⟨%hME, Ha, -⟩; rw [linkNew_none, orow_none]; iframe Ha; ipureintro; exact ⟨hME.1, hME.2.1, hW'⟩
        iapply dataRootW_of L' c R0 hRok jd hrd none $$ Hos' Hab Hsi' Hpath [Hcp]
        rw [orow_none]; iexact Hcp
      ------------------------------------------------------------ the link crossed: depth 1
      obtain rfl : x = (jm, hm) := (Option.some.inj hx).symm
      -- (Data/K1 lead 27, addendum 4) the member level's facts at this crash, from the pending link
      have hfm : lvlFactK jm hm go!"snap" K := hlf _ _ rfl rfl K (lvlFactK_of ssd hn0 K) hL1
      have hjm1 : V'.now.entry jd go!"member" = some (.dir jm) := eL.trans hL1
      have hjmd : jm ≠ jd := named_ne_root hw hrd hjm1
      have tDm : WalFs.TDesc V'.now jd jm := .step jd _ jm .refl hjm1
      icases bigSepL_take (hJs jd hrd jd .refl) $$ HJs with ⟨Hjd, HJs⟩
      icases bigSepL_take ((List.mem_erase_of_ne hjmd).2 (hJs jd hrd jm tDm)) $$ HJs with ⟨Hjm, -⟩
      imod WalFs.osNames_split_only (atCtxD L') R0 V' jd ⊤ (by simp) [go!"member"] [] (by simp) (by simp) $$ Hsi' Hjd
        with ⟨Hjd, Hjd1⟩
      icases BigSepL.bigSepL_singleton.1 $$ Hjd1 with Hjd1
      rw [List.nil_append]
      imod osCommitLb_zero (L := atCtxD L') with #Hlb'
      ihave Hs0m : iprop(osSpineDur (hG := ⟨G, atCtxD L'⟩) jm [] jm) $$ []
      · rw [osSpineDur_nil (hG := ⟨G, atCtxD L'⟩)]; ipureintro; rfl
      imod crashK.osNames_fresh_dur (hG := ⟨G, atCtxD L'⟩) V' hV2 jd jm go!"member" [] jm hjm1 $$ Hlb' Hjd1 Hs0m
        with ⟨Hkm, #Hsdm'⟩
      icases touch_crash Q (atCtxD L) (atCtxD L') Dc true V' jd (namesOf V' jd (.except [go!"member"]))
        (Robust.namesOf_cur_mem V' jd _ _ touch_mem_exceptMember) (by rw [eD _ (by decide)]; exact (ssd K).2)
        (fun i hi => hD jd hrd i hi jd _ .refl) $$ Hr with ⟨%D1, %hD1, Ht1, Hr⟩
      icases touch_crash Q (atCtxD L) (atCtxD L') (D1 ++ Dc) true V' jm (namesOf V' jm (.except []))
        (Robust.namesOf_except_cur' V' jm _) (by rw [eM]; exact hfm.2.1) (fun i hi => by
          rcases List.mem_append.1 hi with h | h
          · exact file_ne_of_ne hw (hD1 i h) (.inl hjmd.symm)
          · exact hD jd hrd i h jm _ tDm) $$ Hr with ⟨%D2, -, Ht2, -⟩
      icases touchLeft_kindK L' _ $$ Ht1 with ⟨%ht1, Ht1⟩
      icases touchLeft_kindK L' _ $$ Ht2 with ⟨%ht2, Ht2⟩
      imodintro
      ileft
      iunfold RestDBwP
      isplitr; · ipureintro; exact hpr
      iframe Hid'
      iexists R0, jd, namesOf V' jd (.except [go!"member"]), some (jm, namesOf V' jm (.except [])), none, M, E
      isplitr; · ipureintro; exact ⟨hrd, fun _ => rfl, hne, hsn1, probeAgree_none _ _ _ _⟩
      ihave Hcpy := linkCopy_of_spine L' jd go!"member" (some go!"snap") (jm, namesOf V' jm (.except []))
        (fun g e K' => by
          cases e
          exact lvlFactK_of (probeSettled_namesOf V' hV2 jm _ ht2) (fun K' b hb => by
            rw [namesOf_nil_settled V' hV2 jm _ K' b, Robust.namesOf_except_cur', eM] at hb
            exact hfm.2.2 b hb) K') $$ Hsdm'
      rw [lvlRow_some]
      isplitl [Hjd Ht1 Hkm]
      · ihave Hkm := linkKeep_of_fresh L' V' jd go!"member" (jm, namesOf V' jm (.except [])) hjm1
          (kq := memberKq none none) rfl $$ Hkm
        iframe Hjd Ht1 Hsdm' Hcpy Hkm
        ipureintro
        refine ⟨probeSettled_namesOf V' hV2 jd _ ht1, fun K' b hb => ?_⟩
        rw [namesOf_nil_settled V' hV2 jd _ K' b] at hb
        by_cases hbm : b = go!"member"
        · subst hbm; simp
        · rw [Robust.namesOf_cur_mem V' jd _ b (mem_exceptOne hbm), eD b hbm] at hb
          exact hn0 K b hb
      isplitl [Hjm Ht2]
      · rw [orow_some, lvlRow_none]
        iframe Hjm Ht2
        ipureintro
        refine ⟨trivial, ?_⟩
        rw [Robust.namesOf_except_cur', eM, hfm.1 _ (by decide)]; exact hs0
      isplitl [Hos]
      · rw [orow_none]; icases Hos with ⟨%hME, Ha, -⟩; rw [linkNew_none, orow_none]; iframe Ha; ipureintro; exact ⟨hME.1, hME.2.1, hW'⟩
      iapply dataRootW_of L' c R0 hRok jd hrd none $$ Hos' Hab Hsi' Hpath [Hcp]
      rw [orow_none]; iexact Hcp
  · ---------------------------------------------------------------- (Data/K1 lead 30) the snapshot link pending
    obtain ⟨rfl, hom0, rfl⟩ := hpa.2.2 rfl
    rcases om with _ | ⟨jm, hm⟩
    · exact absurd rfl hom0
    have e0 : linkAt (some (true, ow)) false = false := rfl
    have e1 : linkAt (some (true, ow)) true = true := rfl
    have hd0 : d.db = none ∧ d.snaps = ∅ := by
      by_cases hx1 : d.db = none
      · by_cases hx2 : d.snaps = ∅
        · exact ⟨hx1, hx2⟩
        · exact absurd rfl (hne (.inr hx2))
      · exact absurd rfl (hne (.inl hx1))
    isimp only [e0, probeAt_none, lvlRow_some] at Hl0
    icases Hl0 with ⟨⟨%ssd, %hn0⟩, Hcd, -, #Hsdm, Hcpy, -⟩
    isimp only [linkCopy] at Hcpy
    icases Hcpy with ⟨%hlk, %hlf, #Hlk⟩
    isimp only [orow_some, e1, probeAt_none, snapOf_none_true, snapGc_true, lvlRow_pend] at Hl1
    icases Hl1 with ⟨-, Hcm, -, %h1, ⟨%hlp, %hlf1⟩, Hc1⟩
    isimp only [orow_none, linkNew_true] at Hos
    icases Hos with ⟨%hME, Ha, Hnew⟩
    ihave Hn2 : ⌜∀ x, ow = some x → x.2.cur !! go!"db" = none⌝ ∗
        orow ow (fun x => osNames (L := atCtxD L) x.1 (.except []) (DFrac.own (1 : Qp).half) x.2) iprop(emp)
        $$ [Hnew]
    · rcases ow with _ | x
      · isplitr; · ipureintro; intro x hx; cases hx
        rw [orow_none]; iempintro
      · isimp only [orow_some] at Hnew
        rw [orow_some]
        icases Hnew with ⟨%hx, Hnew⟩
        iframe Hnew; ipureintro; intro y hy; cases hy; exact hx
    icases Hn2 with ⟨%hnew, Hnew⟩
    imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') Dc true V' R0 ⊤ (by simp) [go!"member"] jd jm
      $$ Hsi Hr Hsdm with ⟨%hwk, Hr⟩
    have hjm1 : V'.now.entry jd go!"member" = some (.dir jm) := walk_one hwk
    ihave Hcl : osClaims (atCtxD L) (((jd, NameSet.except [go!"member"], hd), lvlDq false) ::
        ((jm, NameSet.except [go!"snap"], hm.restrict jm (.except [go!"snap"])), lvlDq false) ::
        ((jd, NameSet.only [go!"member"], hlk), DFrac.discard) ::
        ((jm, NameSet.only [go!"snap"], h1), DFrac.own (1 : Qp).half) ::
        ow.toList.map (fun x => ((x.1, NameSet.except [], x.2), DFrac.own (1 : Qp).half))) $$ [Hcd Hcm Hc1 Hnew]
    · iunfold osClaims
      iapply BigSepL.bigSepL_cons.2
      isplitl [Hcd]; · iexact Hcd
      iapply BigSepL.bigSepL_cons.2
      isplitl [Hcm]; · iexact Hcm
      iapply BigSepL.bigSepL_cons.2
      isplitr; · iexact Hlk
      iapply BigSepL.bigSepL_cons.2
      isplitl [Hc1]; · iexact Hc1
      rcases ow with _ | x
      · simp only [Option.toList_none, List.map_nil]
        iapply BigSepL.bigSepL_nil.2; iempintro
      · simp only [Option.toList_some, List.map_cons, List.map_nil]
        isimp only [orow_some] at Hnew
        iapply BigSepL.bigSepL_cons.2
        isplitl [Hnew]; · iexact Hnew
        iapply BigSepL.bigSepL_nil.2; iempintro
    imod crashRest_region' Q (atCtxD L) (atCtxD L') Dc true V' R0 _ 0 ⊤ (by simp) $$ Hsi Hr Hcl Hlb
      with ⟨%hRC, Hr, -⟩
    obtain ⟨K, -, -, hK3⟩ := hRC
    have eD : ∀ b, b ≠ go!"member" → V'.now.entry jd b = hd.valAfter jd K b := fun b hb =>
      hK3 (jd, NameSet.except [go!"member"], hd) (by simp) b (mem_exceptOne hb)
    have eM : ∀ b, b ≠ go!"snap" → V'.now.entry jm b = hm.valAfter jm K b := fun b hb =>
      (hK3 (jm, NameSet.except [go!"snap"], hm.restrict jm (.except [go!"snap"])) (by simp) b (mem_exceptOne hb)).trans (NamesH.valAfter_restrict hm jm _ K b (mem_exceptOne hb))
    have eL : V'.now.entry jm go!"snap" = h1.valAfter jm K go!"snap" :=
      hK3 (jm, NameSet.only [go!"snap"], h1) (by simp) _ (by simp [NameSet.Mem])
    have hfm : lvlFactK jm hm go!"snap" K := hlf _ _ rfl rfl K trivial (by
      rw [← hK3 (jd, NameSet.only [go!"member"], hlk) (by simp) _ (by simp [NameSet.Mem])]; exact hjm1)
    have hjmd : jm ≠ jd := named_ne_root hw hrd hjm1
    have tDm : WalFs.TDesc V'.now jd jm := .step jd _ jm .refl hjm1
    have htm : touchP (V'.now.entry jm) := by
      have := hfm.2.1; unfold touchP at this ⊢; rw [eM _ (by decide)]; exact this
    have hnm : ∀ b, b ≠ go!"snap" → (V'.now.entry jm b).isSome → b ∈ [go!".touch", go!"snap"] := fun b hb h =>
      hfm.2.2 b (by rw [← eM b hb]; exact h)
    have hL : V'.now.entry jm go!"snap" = none ∨ ∃ x, ow = some x ∧ V'.now.entry jm go!"snap" = some (.dir x.1) := by
      rw [eL]
      rcases hlp.2.1 K hfm with h | h
      · exact .inl h
      · rw [h, hlp.1]; rcases ow with _ | x
        · exact .inl rfl
        · exact .inr ⟨x, rfl, rfl⟩
    icases bigSepL_take (hJs jd hrd jd .refl) $$ HJs with ⟨Hjd, HJs⟩
    icases bigSepL_take ((List.mem_erase_of_ne hjmd).2 (hJs jd hrd jm tDm)) $$ HJs with ⟨Hjm, HJs⟩
    rcases hL with hL0 | ⟨⟨js, hs⟩, rfl, hjs1⟩
    · ------------------------------------------------------------ the link lost: depth 1
      imod WalFs.osNames_split_only (atCtxD L') R0 V' jd ⊤ (by simp) [go!"member"] [] (by simp) (by simp) $$ Hsi' Hjd
        with ⟨Hjd, Hjd1⟩
      icases BigSepL.bigSepL_singleton.1 $$ Hjd1 with Hjd1
      rw [List.nil_append]
      imod osCommitLb_zero (L := atCtxD L') with #Hlb'
      ihave Hs0m : iprop(osSpineDur (hG := ⟨G, atCtxD L'⟩) jm [] jm) $$ []
      · rw [osSpineDur_nil (hG := ⟨G, atCtxD L'⟩)]; ipureintro; rfl
      imod crashK.osNames_fresh_dur (hG := ⟨G, atCtxD L'⟩) V' hV2 jd jm go!"member" [] jm hjm1 $$ Hlb' Hjd1 Hs0m
        with ⟨Hkm, #Hsdm'⟩
      icases touch_crash Q (atCtxD L) (atCtxD L') Dc true V' jd (namesOf V' jd (.except [go!"member"]))
        (Robust.namesOf_cur_mem V' jd _ _ touch_mem_exceptMember) (by rw [eD _ (by decide)]; exact (ssd K).2)
        (fun i hi => hD jd hrd i hi jd _ .refl) $$ Hr with ⟨%D1, %hD1, Ht1, Hr⟩
      icases touch_crash Q (atCtxD L) (atCtxD L') (D1 ++ Dc) true V' jm (namesOf V' jm (.except []))
        (Robust.namesOf_except_cur' V' jm _) htm (fun i hi => by
          rcases List.mem_append.1 hi with h | h
          · exact file_ne_of_ne hw (hD1 i h) (.inl hjmd.symm)
          · exact hD jd hrd i h jm _ tDm) $$ Hr with ⟨%D2, -, Ht2, -⟩
      icases touchLeft_kindK L' _ $$ Ht1 with ⟨%ht1, Ht1⟩
      icases touchLeft_kindK L' _ $$ Ht2 with ⟨%ht2, Ht2⟩
      imodintro
      ileft
      iunfold RestDBwP
      isplitr; · ipureintro; exact hpr
      iframe Hid'
      iexists R0, jd, namesOf V' jd (.except [go!"member"]), some (jm, namesOf V' jm (.except [])), none, M, E
      isplitr; · ipureintro; exact ⟨hrd, fun _ => rfl, hne, hsn1, probeAgree_none _ _ _ _⟩
      ihave Hcpy := linkCopy_of_spine L' jd go!"member" (some go!"snap") (jm, namesOf V' jm (.except []))
        (fun g e K' => by
          cases e
          exact lvlFactK_of (probeSettled_namesOf V' hV2 jm _ ht2) (fun K' b hb => by
            rw [namesOf_nil_settled V' hV2 jm _ K' b, Robust.namesOf_except_cur'] at hb
            by_cases hbm : b = go!"snap"
            · subst hbm; simp
            · exact hnm b hbm hb) K') $$ Hsdm'
      rw [lvlRow_some]
      isplitl [Hjd Ht1 Hkm]
      · ihave Hkm := linkKeep_of_fresh L' V' jd go!"member" (jm, namesOf V' jm (.except [])) hjm1
          (kq := memberKq none none) rfl $$ Hkm
        iframe Hjd Ht1 Hsdm' Hcpy Hkm
        ipureintro
        refine ⟨probeSettled_namesOf V' hV2 jd _ ht1, fun K' b hb => ?_⟩
        rw [namesOf_nil_settled V' hV2 jd _ K' b] at hb
        by_cases hbm : b = go!"member"
        · subst hbm; simp
        · rw [Robust.namesOf_cur_mem V' jd _ b (mem_exceptOne hbm), eD b hbm] at hb
          exact hn0 K b hb
      isplitl [Hjm Ht2]
      · rw [orow_some, lvlRow_none]
        iframe Hjm Ht2
        ipureintro
        refine ⟨trivial, ?_⟩
        rw [Robust.namesOf_except_cur']; exact hL0
      isplitl [Ha]
      · rw [orow_none, linkNew_none, orow_none]; iframe Ha; ipureintro; exact ⟨hME.1, hME.2.1, hW'⟩
      iapply dataRootW_of L' c R0 hRok jd hrd none $$ Hos' Hab Hsi' Hpath [Hcp]
      rw [orow_none]; iexact Hcp
    · ------------------------------------------------------------ the link kept: depth 2, the snapshot row fresh
      have hfs2 : lvlFactK js hs go!"db" K := hlf1 _ _ rfl rfl K hfm (by rw [← eL]; exact hjs1)
      have eS : ∀ b, V'.now.entry js b = hs.valAfter js K b := fun b =>
        hK3 (js, NameSet.except [], hs) (by simp) b (by simp [NameSet.Mem])
      have hnd : ∀ b, b ≠ go!".touch" → b ≠ go!"db" → V'.now.entry js b = none := by
        intro b hb1 hb2
        rw [eS b]
        rcases hv : hs.valAfter js K b with _ | v
        · rfl
        · have hb := hfs2.2.2 b (by rw [hv]; rfl)
          simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hb
          rcases hb with rfl | rfl
          · exact absurd rfl hb1
          · exact absurd rfl hb2
      have hdb0 : V'.now.entry js go!"db" = none := by
        rw [eS, hfs2.1 _ (by decide)]; exact hnew _ rfl
      obtain ⟨-, -, -, hdm, hdJ, hmJ⟩ := memberCrash.spineDirs hw hrd hjm1 hjs1
      have tDJ : WalFs.TDesc V'.now jd js := .step jm _ js tDm hjs1
      icases bigSepL_take ((List.mem_erase_of_ne (Ne.symm hmJ)).2 ((List.mem_erase_of_ne (Ne.symm hdJ)).2
        (hJs jd hrd js tDJ))) $$ HJs with ⟨HJ, -⟩
      have hk : callKey R0 (config.snapDirOf c.dd) = callKey R0 c.dd := by
        rw [hsd]; exact callKey_joinPath hRok hrd _
      ihave Hown : Robust.dataSnapOwnJ L' (c.toN R0) $$ [Hcp]
      · iunfold Robust.dataSnapOwnJ; iframe Hos'; simp only [DataNU.toN_R, DataNU.toN_dd]; rw [hk]; iexact Hcp
      icases touch_crash Q (atCtxD L) (atCtxD L') Dc true V' jd (namesOf V' jd (.except [go!"member"]))
        (Robust.namesOf_cur_mem V' jd _ _ touch_mem_exceptMember) (by rw [eD _ (by decide)]; exact (ssd K).2)
        (fun i hi => hD jd hrd i hi jd _ .refl) $$ Hr with ⟨%D1, %hD1, Ht1, Hr⟩
      icases touch_crash Q (atCtxD L) (atCtxD L') (D1 ++ Dc) true V' jm (namesOf V' jm (.except [go!"snap"]))
        (Robust.namesOf_cur_mem V' jm _ _ touch_mem_exceptSnap) htm (fun i hi => by
          rcases List.mem_append.1 hi with h | h
          · exact file_ne_of_ne hw (hD1 i h) (.inl hdm)
          · exact hD jd hrd i h jm _ tDm) $$ Hr with ⟨%D2, %hD2, Ht2, Hr⟩
      have hDt : ∀ x ∈ D2 ++ (D1 ++ Dc), V'.now.entry js go!".touch" ≠ some (.file x) := by
        intro x hx
        rcases List.mem_append.1 hx with h | h
        · exact file_ne_of_ne hw (hD2 x h) (.inl hmJ)
        rcases List.mem_append.1 h with h | h
        · exact file_ne_of_ne hw (hD1 x h) (.inl hdJ)
        · exact hD jd hrd x h js _ tDJ
      icases snapCrash.snapTouch_crash (nec := nec) Q (atCtxD L) (atCtxD L') (D2 ++ (D1 ++ Dc)) true V' js hDt
        $$ Hr with ⟨%D4, -, Hr, Ht3⟩
      have hso := dataSnapOpenU L' (c.toN R0) V' hV2 jd jm js hrd hjm1 hjs1 hsd hfit nec
      simp only [DataNU.toN_R, DataNU.toN_dd] at hso
      imod hso $$ Hsi' Hjd Hjm Hown HJ
        with ⟨Hjd', Hjm', #Hsp', #Hsm', #Hsdm', Hdo, Hslots, HdbN, Hcall'⟩
      imod snapCrash.snapDirRawNA_fresh (atCtxD L') V' hV2 R0 (config.snapDirOf c.dd) js hnd $$ Hdo Hslots Ht3
        with Hna
      ihave Hraw := snapCrash.snapDirRaw_joinNA (hG := ⟨G, atCtxD L'⟩) R0 (config.snapDirOf c.dd) c.γsd (img L')
        Rm' $$ Hna Ha
      ihave Hraw := (snapCrash.snapDirRaw_iff_M (hG := ⟨G, atCtxD L'⟩) R0 (config.snapDirOf c.dd) c.γsd (img L')
        Rm').1 $$ Hraw
      icases Hraw with ⟨%M', %E', Hraw⟩
      icases touchLeft_kindK L' _ $$ Ht1 with ⟨%ht1, Ht1⟩
      icases touchLeft_kindK L' _ $$ Ht2 with ⟨%ht2, Ht2⟩
      imodintro
      ileft
      iunfold RestDBwP
      isplitr; · ipureintro; exact hpr
      iframe Hid'
      iexists R0, jd, namesOf V' jd (.except [go!"member"]), some (jm, namesOf V' jm (.except [go!"snap"])),
        some (js, namesOf V' js (.only [go!"db"])), M', E'
      isplitr
      · ipureintro
        refine ⟨hrd, fun hn => by simp at hn, fun _ => by simp, fun j D' hj => ?_, probeAgree_none _ _ _ _⟩
        rw [hd0.2] at hj; simp at hj
      rw [lvlRow_some]
      isplitl [Hjd' Ht1]
      · ihave Hcpy := linkCopy_of_spine L' jd go!"member" (some go!"snap") (jm, namesOf V' jm (.except [go!"snap"]))
          (fun g e K' => by
            cases e
            exact lvlFactK_of (probeSettled_namesOf V' hV2 jm _ ht2) (fun K' b hb => by
              rw [namesOf_nil_settled V' hV2 jm _ K' b] at hb
              by_cases hbm : b = go!"snap"
              · subst hbm; simp
              · rw [Robust.namesOf_cur_mem V' jm _ b (mem_exceptOne hbm)] at hb; exact hnm b hbm hb) K') $$ Hsdm'
        simp only [memberKq_some, linkKeep_none]
        iframe Hjd' Ht1 Hsdm' Hcpy
        ipureintro
        refine ⟨probeSettled_namesOf V' hV2 jd _ ht1, fun K' b hb => ?_⟩
        rw [namesOf_nil_settled V' hV2 jd _ K' b] at hb
        by_cases hbm : b = go!"member"
        · subst hbm; simp
        · rw [Robust.namesOf_cur_mem V' jd _ b (mem_exceptOne hbm), eD b hbm] at hb
          exact hn0 K b hb
      isplitl [Hjm' Ht2]
      · rw [orow_some, lvlRow_some]
        iframe Hjm' Ht2 Hsm'
        simp only [linkCopy, linkKeep_none]; isplitr <;> iempintro
      isplitl [Hcall' HdbN Hraw]
      · rw [orow_some]
        iexists none, 0
        iframe Hsp' Hcall' Hraw
        isplitr; · ipureintro; exact ⟨hW' _, settledLb_of_settled (namesOf_nil_settled V' hV2 js _) 0⟩
        isplitr; · iunfold commitLbOr; ileft; ipureintro; rfl
        isplitl [HdbN]; · iunfold rmWinRow; rw [orow_none]; iexact HdbN
        iunfold dbRowP; rw [hd0.1, orow_none]; ipureintro
        rw [Perennial.EtcdGrove.memberCrash.namesOf_only_cur]; exact hdb0
      iapply dataRootW_of L' c R0 hRok jd hrd (some (js, namesOf V' js (.only [go!"db"]))) $$ Hos' Hab Hsi' Hpath
      rw [orow_some]; iexact Hsp'
  rcases om with _ | ⟨jm, hm⟩
  · ---------------------------------------------------------------- depth 0: no `member`
    obtain rfl : os = none := hmo rfl
    rw [lvlRow_none]
    icases Hl0 with ⟨⟨⟨%ssd, %hn0⟩, %hm0⟩, Hcd, -, -⟩
    isimp only [orow_none] at Hos
    ihave Hcl : osClaims (atCtxD L) [((jd, NameSet.except [], hd), lvlDq (probeAt P false))] $$ [Hcd]
    · iunfold osClaims
      iapply BigSepL.bigSepL_cons.2
      isplitl [Hcd]; · iexact Hcd
      iapply BigSepL.bigSepL_nil.2; iempintro
    imod crashRest_region' Q (atCtxD L) (atCtxD L') Dc true V' R0 _ 0 ⊤ (by simp) $$ Hsi Hr Hcl Hlb
      with ⟨%hRC, Hr, -⟩
    obtain ⟨K, -, -, hK3⟩ := hRC
    have eD : ∀ b, V'.now.entry jd b = hd.valAfter jd K b := fun b =>
      hK3 (jd, NameSet.except [], hd) (by simp) b (by simp [NameSet.Mem])
    icases bigSepL_take (hJs jd hrd jd .refl) $$ HJs with ⟨Hjd, -⟩
    icases touch_crash Q (atCtxD L) (atCtxD L') Dc true V' jd (namesOf V' jd (.except []))
      (Robust.namesOf_except_cur' V' jd _) (by rw [eD]; exact (ssd K).2) (fun i hi => hD jd hrd i hi jd _ .refl) $$ Hr
      with ⟨%D1, -, Ht1, -⟩
    icases touchLeft_kindK L' _ $$ Ht1 with ⟨%ht1, Ht1⟩
    imodintro
    ileft
    iunfold RestDBwP
    isplitr; · ipureintro; exact hpr
    iframe Hid'
    iexists R0, jd, namesOf V' jd (.except []), none, none, M, E
    isplitr; · ipureintro; exact ⟨hrd, hmo, hne, hsn1, probeAgree_none _ _ _ _⟩
    rw [lvlRow_none]
    isplitl [Hjd Ht1]
    · iframe Hjd Ht1
      ipureintro
      refine ⟨⟨probeSettled_namesOf V' hV2 jd _ ht1, fun K' b hb => ?_⟩, ?_⟩
      · rw [namesOf_nil_settled V' hV2 jd _ K' b, Robust.namesOf_except_cur', eD] at hb
        exact hn0 K b hb
      · rw [Robust.namesOf_except_cur', eD, (ssd K).1 _ (by decide)]; exact hm0
    isplitr; · rw [orow_none]; iempintro
    isplitl [Hos]
    · rw [orow_none]; icases Hos with ⟨%hME, Ha, -⟩; rw [linkNew_none, orow_none]; iframe Ha; ipureintro; exact ⟨hME.1, hME.2.1, hW'⟩
    iapply dataRootW_of L' c R0 hRok jd hrd none $$ Hos' Hab Hsi' Hpath [Hcp]
    rw [orow_none]; iexact Hcp
  rcases os with _ | ⟨js, hs⟩
  · ---------------------------------------------------------------- depth 1: `member` at `jm`, no `snap`
    rw [lvlRow_some]
    icases Hl0 with ⟨⟨%ssd, %hn0⟩, Hcd, -, #Hsdm, Hcpy, -⟩
    isimp only [linkCopy] at Hcpy
    icases Hcpy with ⟨%hlk, %hlf, #Hlk⟩
    isimp only [orow_none] at Hos
    isimp only [orow_some, lvlRow_none] at Hl1
    icases Hl1 with ⟨⟨-, %hs0⟩, Hcm, -, -⟩
    imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') Dc true V' R0 ⊤ (by simp) [go!"member"] jd jm
      $$ Hsi Hr Hsdm with ⟨%hwk, Hr⟩
    have hjm1 : V'.now.entry jd go!"member" = some (.dir jm) := walk_one hwk
    ihave Hcl : osClaims (atCtxD L) [((jd, NameSet.except [go!"member"], hd), lvlDq (probeAt P false)),
        ((jm, NameSet.except [], hm), lvlDq (probeAt P true)),
        ((jd, NameSet.only [go!"member"], hlk), DFrac.discard)] $$ [Hcd Hcm]
    · iunfold osClaims
      iapply BigSepL.bigSepL_cons.2
      isplitl [Hcd]; · iexact Hcd
      iapply BigSepL.bigSepL_cons.2
      isplitl [Hcm]; · iexact Hcm
      iapply BigSepL.bigSepL_cons.2
      isplitr; · iexact Hlk
      iapply BigSepL.bigSepL_nil.2; iempintro
    imod crashRest_region' Q (atCtxD L) (atCtxD L') Dc true V' R0 _ 0 ⊤ (by simp) $$ Hsi Hr Hcl Hlb
      with ⟨%hRC, Hr, -⟩
    obtain ⟨K, -, -, hK3⟩ := hRC
    have eD : ∀ b, b ≠ go!"member" → V'.now.entry jd b = hd.valAfter jd K b := fun b hb =>
      hK3 (jd, NameSet.except [go!"member"], hd) (by simp) b (mem_exceptOne hb)
    have eM : ∀ b, V'.now.entry jm b = hm.valAfter jm K b := fun b =>
      hK3 (jm, NameSet.except [], hm) (by simp) b (by simp [NameSet.Mem])
    -- (Data/K1 lead 27, addendum 4) the member level's facts at this crash, from the link's copy
    have hfm : lvlFactK jm hm go!"snap" K := hlf _ _ rfl rfl K trivial (by
      rw [← hK3 (jd, NameSet.only [go!"member"], hlk) (by simp) _ (by simp [NameSet.Mem])]; exact hjm1)
    have hjmd : jm ≠ jd := named_ne_root hw hrd hjm1
    have tDm : WalFs.TDesc V'.now jd jm := .step jd _ jm .refl hjm1
    icases bigSepL_take (hJs jd hrd jd .refl) $$ HJs with ⟨Hjd, HJs⟩
    icases bigSepL_take ((List.mem_erase_of_ne hjmd).2 (hJs jd hrd jm tDm)) $$ HJs with ⟨Hjm, -⟩
    -- the data directory's claim split at `member`, the link made durable at `L'`
    imod WalFs.osNames_split_only (atCtxD L') R0 V' jd ⊤ (by simp) [go!"member"] [] (by simp) (by simp) $$ Hsi' Hjd
      with ⟨Hjd, Hjd1⟩
    icases BigSepL.bigSepL_singleton.1 $$ Hjd1 with Hjd1
    rw [List.nil_append]
    imod osCommitLb_zero (L := atCtxD L') with #Hlb'
    ihave Hs0m : iprop(osSpineDur (hG := ⟨G, atCtxD L'⟩) jm [] jm) $$ []
    · rw [osSpineDur_nil (hG := ⟨G, atCtxD L'⟩)]; ipureintro; rfl
    imod crashK.osNames_fresh_dur (hG := ⟨G, atCtxD L'⟩) V' hV2 jd jm go!"member" [] jm hjm1 $$ Hlb' Hjd1 Hs0m
      with ⟨Hkm, #Hsdm'⟩
    icases touch_crash Q (atCtxD L) (atCtxD L') Dc true V' jd (namesOf V' jd (.except [go!"member"]))
      (Robust.namesOf_cur_mem V' jd _ _ touch_mem_exceptMember) (by rw [eD _ (by decide)]; exact (ssd K).2)
      (fun i hi => hD jd hrd i hi jd _ .refl) $$ Hr with ⟨%D1, %hD1, Ht1, Hr⟩
    icases touch_crash Q (atCtxD L) (atCtxD L') (D1 ++ Dc) true V' jm (namesOf V' jm (.except []))
      (Robust.namesOf_except_cur' V' jm _) (by rw [eM]; exact hfm.2.1) (fun i hi => by
        rcases List.mem_append.1 hi with h | h
        · exact file_ne_of_ne hw (hD1 i h) (.inl hjmd.symm)
        · exact hD jd hrd i h jm _ tDm) $$ Hr with ⟨%D2, -, Ht2, -⟩
    icases touchLeft_kindK L' _ $$ Ht1 with ⟨%ht1, Ht1⟩
    icases touchLeft_kindK L' _ $$ Ht2 with ⟨%ht2, Ht2⟩
    imodintro
    ileft
    iunfold RestDBwP
    isplitr; · ipureintro; exact hpr
    iframe Hid'
    iexists R0, jd, namesOf V' jd (.except [go!"member"]), some (jm, namesOf V' jm (.except [])), none, M, E
    isplitr; · ipureintro; exact ⟨hrd, fun _ => rfl, hne, hsn1, probeAgree_none _ _ _ _⟩
    ihave Hcpy := linkCopy_of_spine L' jd go!"member" (some go!"snap") (jm, namesOf V' jm (.except []))
      (fun g e K' => by
        cases e
        exact lvlFactK_of (probeSettled_namesOf V' hV2 jm _ ht2) (fun K' b hb => by
          rw [namesOf_nil_settled V' hV2 jm _ K' b, Robust.namesOf_except_cur', eM] at hb
          exact hfm.2.2 b hb) K') $$ Hsdm'
    rw [lvlRow_some]
    isplitl [Hjd Ht1 Hkm]
    · ihave Hkm := linkKeep_of_fresh L' V' jd go!"member" (jm, namesOf V' jm (.except [])) hjm1
          (kq := memberKq none none) rfl $$ Hkm
      iframe Hjd Ht1 Hsdm' Hcpy Hkm
      ipureintro
      refine ⟨probeSettled_namesOf V' hV2 jd _ ht1, fun K' b hb => ?_⟩
      rw [namesOf_nil_settled V' hV2 jd _ K' b] at hb
      by_cases hbm : b = go!"member"
      · subst hbm; simp
      · rw [Robust.namesOf_cur_mem V' jd _ b (mem_exceptOne hbm), eD b hbm] at hb
        exact hn0 K b hb
    isplitl [Hjm Ht2]
    · rw [orow_some, lvlRow_none]
      iframe Hjm Ht2
      ipureintro
      refine ⟨trivial, ?_⟩
      rw [Robust.namesOf_except_cur', eM, hfm.1 _ (by decide)]; exact hs0
    isplitl [Hos]
    · rw [orow_none]; icases Hos with ⟨%hME, Ha, -⟩; rw [linkNew_none, orow_none]; iframe Ha; ipureintro; exact ⟨hME.1, hME.2.1, hW'⟩
    iapply dataRootW_of L' c R0 hRok jd hrd none $$ Hos' Hab Hsi' Hpath [Hcp]
    rw [orow_none]; iexact Hcp
  ---------------------------------------------------------------- depth 2: `member/snap` at `js`
  rw [lvlRow_some]
  icases Hl0 with ⟨⟨%ssd, %hn0⟩, Hcd, -, #Hsdm, Hcpy, -⟩
  isimp only [linkCopy] at Hcpy
  icases Hcpy with ⟨%hlk, %hlf, #Hlk⟩
  isimp only [orow_some] at Hos
  isimp only [orow_some, lvlRow_some] at Hl1
  icases Hl1 with ⟨-, Hcm, -, #Hsm, -⟩
  icases Hos with ⟨%u, %nl, ⟨%huW, %sss⟩, #Hcl0, #Hsp, -, Hwin, Hdbr, Hraw⟩
  -- (Data/K1 step 4) the claim's commit bound, and the claim on `db` the store holds: whole, or half in the window
  ihave #Hlbn : osCommitLb (L := atCtxD L) nl $$ []
  · iunfold commitLbOr at Hcl0
    icases Hcl0 with (%h0 | #H)
    · subst h0; iexact Hlb
    · iexact H
  ihave Hwc : ∃ (hwc : NamesH) (dq : DFrac), ⌜rmWinH js hs hwc ∧ (W ∨ hwc = hs)⌝ ∗
      osNames (L := atCtxD L) js (.only [go!"db"]) dq hwc $$ [Hwin]
  · iunfold rmWinRow at Hwin
    rcases u with _ | hu
    · isimp only [orow_none] at Hwin
      iexists hs, DFrac.own 1; iframe Hwin; ipureintro; exact ⟨rmWinH_refl js hs, .inr rfl⟩
    · isimp only [orow_some] at Hwin
      icases Hwin with ⟨%hr, Hwin⟩
      iexists hu, DFrac.own (1 : Qp).half; iframe Hwin; ipureintro; exact ⟨hr, (hWo _ _ huW (by simp)).imp id (fun e => by simpa using e)⟩
  icases Hwc with ⟨%hwc, %dqw, %hwin, Hdbn⟩
  -- the spine at the crashed tree
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') Dc true V' R0 ⊤ (by simp) [go!"member", go!"snap"] jd js
    $$ Hsi Hr Hsp with ⟨%hwk, Hr⟩
  obtain ⟨jm', h1, h2⟩ := memberCrash.walk_two hwk
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') Dc true V' R0 ⊤ (by simp) [go!"snap"] jm js
    $$ Hsi Hr Hsm with ⟨%hwm, Hr⟩
  have ejm : jm' = jm := (hw.2.2.2.2 _ _ _ _ _ h2 (walk_one hwm)).1
  have h1m : V'.now.entry jd go!"member" = some (.dir jm) := ejm ▸ h1
  have hk : callKey R0 (config.snapDirOf c.dd) = callKey R0 c.dd := by
    rw [hsd]; exact callKey_joinPath hRok hrd _
  ihave Hown : Robust.dataSnapOwnJ L' (c.toN R0) $$ [Hcp]
  · iunfold Robust.dataSnapOwnJ; iframe Hos'; simp only [DataNU.toN_R, DataNU.toN_dd]; rw [hk]; iexact Hcp
  -- the probes, as the settled claims keep them
  ihave Hcl : osClaims (atCtxD L) [((jd, NameSet.except [go!"member"], hd), lvlDq (probeAt P false)),
      ((jm, NameSet.except [go!"snap"], hm), lvlDq (probeAt P true)), ((js, NameSet.only [go!"db"], hwc), dqw),
      ((jd, NameSet.only [go!"member"], hlk), DFrac.discard)]
      $$ [Hcd Hcm Hdbn]
  · iunfold osClaims
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcd]; · iexact Hcd
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcm]; · iexact Hcm
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hdbn]; · iexact Hdbn
    iapply BigSepL.bigSepL_cons.2
    isplitr; · iexact Hlk
    iapply BigSepL.bigSepL_nil.2; iempintro
  imod crashRest_region' Q (atCtxD L) (atCtxD L') Dc true V' R0 _ nl ⊤ (by simp) $$ Hsi Hr Hcl Hlbn
    with ⟨%hRC, Hr, -⟩
  obtain ⟨K, -, hK2, hK3⟩ := hRC
  have eD : V'.now.entry jd go!".touch" = hd.valAfter jd K go!".touch" :=
    hK3 (jd, NameSet.except [go!"member"], hd) (by simp) _ touch_mem_exceptMember
  have eM : V'.now.entry jm go!".touch" = hm.valAfter jm K go!".touch" :=
    hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) _ touch_mem_exceptSnap
  -- (Data/K1 step 4) `db` as the settled claim has it, or, in the removal window, gone
  have eDb : V'.now.entry js go!"db" = hs.cur !! go!"db" ∨ (V'.now.entry js go!"db" = none ∧ W) := by
    have e1 := hK3 (js, NameSet.only [go!"db"], hwc) (by simp) go!"db" (by simp [NameSet.Mem])
    have e0 : hs.valAfter js K go!"db" = hs.cur !! go!"db" :=
      sss K (fun y e E hm hy => hK2 ((js, NameSet.only [go!"db"], hwc)) (by simp) y e E (hwin.1.1 _ hm) hy) go!"db"
    rcases hwin.2 with hW | rfl
    · rcases hwin.1.2 K with h | h
      · exact .inl (e1.trans (h.trans e0))
      · exact .inr ⟨e1.trans h, hW⟩
    · exact .inl (e1.trans e0)
  have htd : touchP (V'.now.entry jd) := by
    simp only [touchP]; rw [eD]; exact (ssd K).2
  -- (Data/K1 lead 27, addendum 4) the member level's facts at this crash, from the link's copy
  have hfm : lvlFactK jm hm go!"snap" K := hlf _ _ rfl rfl K trivial (by
    rw [← hK3 (jd, NameSet.only [go!"member"], hlk) (by simp) _ (by simp [NameSet.Mem])]; exact h1m)
  have htm : touchP (V'.now.entry jm) := by
    simp only [touchP]; rw [eM]; exact hfm.2.1
  have hnms : (∀ b, (V'.now.entry jd b).isSome → b ∈ [go!".touch", go!"member"]) ∧
      (∀ b, (V'.now.entry jm b).isSome → b ∈ [go!".touch", go!"snap"]) :=
    ⟨namesIn_of_off _ _ (by simp)
      (fun b hb => (hK3 (jd, NameSet.except [go!"member"], hd) (by simp) b (mem_exceptOne hb))) (hn0 K),
     namesIn_of_off _ _ (by simp)
      (fun b hb => (hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) b (mem_exceptOne hb))) hfm.2.2⟩
  -- the rows at `L'`, the `db` row and the snapshot directory being this arm's
  have h3 := dataIdleU_crash3G Q L L' Dc true V' Js (c.toN R0) jd jm js
      (dbRowP c o L hs d)
      iprop(dbRowP c o' L' (namesOf V' js (.only [go!"db"])) d ∨
        (⌜W ∧ d.db ≠ none⌝ ∗ dbRowP c o' L' (namesOf V' js (.only [go!"db"])) d.removed))
      iprop(∃ M' : GMap w64 backend.Data, ⌜∀ k, M' !! k = snapCrash.keepM V' js E M k⌝ ∗
        snapCrash.snapDirRawM (hG := ⟨G, atCtxD L'⟩) R0 (config.snapDirOf c.dd) c.γsd (img L')
          Rm' M' E)
      hrd hfs hV2 hw h1m htd htm (hJs jd hrd) hsd hfit (hD jd hrd)
  simp only [DataNU.toN_R, DataNU.toN_dd] at h3
  imod h3 $$ Hr Hsi Hsi' HJs Hown Hsp Hdbr [] [Hraw]
    with ⟨%D', HP, Hdbr', #Hsp', #Hsm', #Hsdm', Hjd', Ht1, Hjm', Ht2, Hcall', HdbN, Hr⟩
  · iintro %Dx %hDx Hr Hdb
    iunfold dbRowP at Hdb
    rcases hX : d.db with _ | D
    · isimp only [orow_none] at Hdb
      icases Hdb with %hn
      imodintro
      iexists []
      simp only [List.nil_append]
      iframe Hr
      isplitr
      · ipureintro; intro x hx; exact ⟨fun k => hDx x hx _, hDx x hx _⟩
      ileft
      iunfold dbRowP
      rw [hX, orow_none]
      ipureintro; rw [memberCrash.namesOf_only_cur]
      rcases eDb with e | ⟨e, -⟩ <;> rw [e] <;> first | exact hn | rfl
    isimp only [hX, orow_some] at Hdb
    icases Hdb with ⟨%i, %hi, Hf, #Hdc⟩
    rcases eDb with eDb | ⟨eDb, hW⟩
    rotate_left
    · -- (Data/K1 step 4) the removal window's unlink survived: no `db`, the data at `d.removed`
      imodintro
      iexists []
      simp only [List.nil_append]
      iframe Hr
      isplitr
      · ipureintro; intro x hx; exact ⟨fun k => hDx x hx _, hDx x hx _⟩
      iright
      isplitr; · ipureintro; exact ⟨hW, by simp [hX]⟩
      iunfold dbRowP
      simp only [DA.removed, orow_none]
      ipureintro; rw [memberCrash.namesOf_only_cur]; exact eDb
    have hdbV : V'.now.entry js go!"db" = some (.file i) := by rw [eDb]; exact hi
    have hiD : i ∉ Dx := fun hm => hDx i hm _ hdbV
    icases bbolt.fileHoldsMDurCI_crash Q (atCtxD L) (atCtxD L') Dx true V' i hiD ⟨js, go!"db", hdbV⟩ D $$ Hr Hf
      with ⟨Hf, Hr⟩
    ihave #Hdc' := dbCertP_mono (hG := ⟨G, atCtxD L⟩) c.γ ho d.prov D $$ Hdc
    ihave #Hdc'' := (dbCertP_gen G L L' c.γ o' d.prov D) $$ Hdc'
    imodintro
    iexists [i]
    simp only [List.singleton_append]
    iframe Hr
    isplitr
    · ipureintro
      intro x hx
      rcases List.mem_cons.1 hx with rfl | h
      · exact ⟨fun k => file_ne_of_ne hw hdbV (.inr (Robust.snapDBName_ne_db k).symm),
          file_ne_of_ne hw hdbV (.inr (by decide))⟩
      · exact ⟨fun k => hDx x h _, hDx x h _⟩
    ileft
    iunfold dbRowP
    rw [hX, orow_some]
    iexists i
    iframe Hf Hdc''
    ipureintro; rw [memberCrash.namesOf_only_cur]; exact hdbV
  · iintro %Dx %hJ %hDx Hr #Hk Hdo Hslots
    imod snapCrash.rawRow_crash (nec := nec) Q (atCtxD L) (atCtxD L') Dx true V' hV2 R0 js
        (config.snapDirOf c.dd) c.γsd (img L) (img L') Rm Rm' M E Sp hJ
        (fun x hx => (hDx x hx).1) (fun x hx => (hDx x hx).2)
        $$ Hraw Hsi [] Himg Hk Hr Hdo Hslots with ⟨%D4, %M', %hM', Hraw', Hr⟩
    · iintro !> %j H; iapply HRm $$ H
    imodintro
    iexists D4
    iframe Hr
    iexists M'
    iframe Hraw'
    ipureintro; exact hM'
  icases HP with ⟨%M', %hM', Hraw'⟩
  -- (Data/K1 step 4) the crash's data: `d`, or `d.removed` when the removal window's unlink survived
  ihave Hx : ∃ (dx : DA) (Rmx : w64 → IProp GF), ⌜(dx = d ∧ Rmx = Rm') ∨ (W ∧ d.db ≠ none ∧ dx = d.removed ∧ Rmx = Rmr)⌝ ∗
      dbRowP c o' L' (namesOf V' js (.only [go!"db"])) dx ∗
      snapCrash.snapDirRawM (hG := ⟨G, atCtxD L'⟩) R0 (config.snapDirOf c.dd) c.γsd (img L') Rmx M' E $$ [Hdbr' Hraw']
  · icases Hdbr' with (Hdbr' | ⟨%hWr, Hdbr'⟩)
    · iexists d, Rm'; iframe Hdbr' Hraw'; ipureintro; exact .inl ⟨rfl, rfl⟩
    · iexists d.removed, Rmr; iframe Hdbr'
      isplitr; · ipureintro; exact .inr ⟨hWr.1, hWr.2, rfl, rfl⟩
      iapply (snapCrash.snapDirRawM_monoRm (hG := ⟨G, atCtxD L'⟩) R0 (config.snapDirOf c.dd) c.γsd (img L') Rm' Rmr M' E) $$ HRr Hraw'
  icases Hx with ⟨%dx, %Rmx, %hdx, Hdbr', Hraw'⟩
  have hpx : dx.pend = .none ∧ dx.ren = .none ∧ dx.snaps = d.snaps := by
    rcases hdx with ⟨rfl, -⟩ | ⟨-, -, rfl, -⟩
    · exact ⟨hpr.1, hpr.2, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  ihave HRx : RestDBwP c img eqD o' Wu' Rmx L' dx $$ [Hjd' Ht1 Hjm' Ht2 Hcall' HdbN Hdbr' Hraw' Hpath]
  rotate_left
  · imodintro
    rcases hdx with ⟨rfl, rfl⟩ | ⟨hW, hdb, rfl, rfl⟩
    · ileft; iexact HRx
    · iright; iframe HRx; ipureintro; exact ⟨hW, hdb⟩
  iunfold RestDBwP
  isplitr; · ipureintro; exact ⟨hpx.1, hpx.2.1⟩
  iframe Hid'
  iexists R0, jd, namesOf V' jd (.except [go!"member"]), some (jm, namesOf V' jm (.except [go!"snap"])),
    some (js, namesOf V' js (.only [go!"db"])), M', E
  have hln' := dataLeftNamesU_namesOf V' hV2 jd jm hnms.1 hnms.2
  isplitr
  · ipureintro
    refine ⟨hrd, fun hn => by simp at hn, fun _ => by simp, ?_, probeAgree_none _ _ _ _⟩
    intro j D' hj
    rw [hpx.2.2] at hj
    obtain ⟨k, D'', hk, hE, hMk, heq⟩ := hsn1 j D' hj
    exact ⟨k, D'', hk, hE, by rw [hM' k, keepM_of_E hE]; exact hMk, heq⟩
  icases touchLeft_kindK L' _ $$ Ht1 with ⟨%ht1, Ht1⟩
  icases touchLeft_kindK L' _ $$ Ht2 with ⟨%ht2, Ht2⟩
  rw [lvlRow_some]
  isplitl [Hjd' Ht1]
  · ihave Hcpy := linkCopy_of_spine L' jd go!"member" (some go!"snap") (jm, namesOf V' jm (.except [go!"snap"]))
      (fun g e K => by cases e; exact lvlFactK_of (probeSettled_namesOf V' hV2 jm _ ht2) (fun K b => (hln' K).2 b) K)
      $$ Hsdm'
    simp only [memberKq_some, linkKeep_none]
    iframe Hjd' Ht1 Hsdm' Hcpy
    ipureintro; exact ⟨probeSettled_namesOf V' hV2 jd _ ht1, fun K b => (hln' K).1 b⟩
  isplitl [Hjm' Ht2]
  · rw [orow_some, lvlRow_some]
    iframe Hjm' Ht2 Hsm'
    simp only [linkCopy, linkKeep_none]; isplitr <;> iempintro
  isplitl [Hcall' HdbN Hdbr' Hraw']
  · rw [orow_some]
    iexists none, 0
    iframe Hsp' Hcall' Hdbr' Hraw'
    isplitr; · ipureintro; exact ⟨hW' _, settledLb_of_settled (namesOf_nil_settled V' hV2 js _) 0⟩
    isplitr; · iunfold commitLbOr; ileft; ipureintro; rfl
    iunfold rmWinRow; rw [orow_none]; iexact HdbN
  iapply dataRootW_of L' c R0 hRok jd hrd (some (js, namesOf V' js (.only [go!"db"]))) $$ Hos' Hab Hsi' Hpath
  rw [orow_some]; iexact Hsp'


/-- (I-F, I-B, I-S; codex-1 #92 7680952183) **`RestDBwN` crosses a crash** under `NR w ⊢ NR' w'`. -/
theorem restDBwN_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (NR NR' : Perennial.EtcdGrove.Robust.WalAbs → IProp GF)
    {w w' : Perennial.EtcdGrove.Robust.WalAbs} (hc : Perennial.EtcdGrove.Robust.walAbsCrash w w')
    (hnr : NR w ⊢ NR' w') (d : DA) (R : Roots)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ RestDBwN c img eqD NR w L d -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      RestDBwN c img eqD NR' w' L' d := by
  iintro #Himg HR Hin Hic
  iunfold RestDBwN at HR
  iunfold RestDBwN
  imod restDBwP_crash Q L L' V' c img eqD (noRecord_crash hc) noWin noWin False
    (fun _ _ h hu => (hu h).elim) (fun _ => rfl) (rmLawWN NR w d) (rmLawWN NR' w' d)
    (rmLawWN NR' w' d.removed) d R hfs hdf $$ Himg [] [] HR Hin Hic with (H | ⟨%hF, -⟩)
  · iintro !> %k H
    iapply rmLawWN_crash NR NR' hc hnr; iexact H
  · iintro !> %k H
    iapply rmLawWN_mono NR' w' d d.removed (fun _ _ D hD => by simp [DA.removed] at hD) k $$ H
  · imodintro; iexact H
  · exact hF.1.elim

/-- (I-F, I-B, I-S; coordinator 2026-12-12, Data/K1 step 1) **The data directory at rest crosses a crash, keeping its
durable part**: `restDBwP_crash` beside the WAL's crash `hc` (`noRecord_crash`, `rmLawW_crash`). -/
theorem restDBw_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    {w w' : Perennial.EtcdGrove.Robust.WalAbs} (hc : Perennial.EtcdGrove.Robust.walAbsCrash w w') (d : DA) (R : Roots)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ RestDBw c img eqD w L d -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      RestDBw c img eqD w' L' d :=
  restDBwN_crash Q L L' V' c img eqD (fun _ => iprop(False)) (fun _ => iprop(False)) hc .rfl d R hfs hdf

/-- (I-F, I-B; 42423a0f48c) **The full-depth form is an instance of the one formula**: `RestDBR` at the data's
provenance (the strict certificate `dbCertS`) is `RestDBwP` at any guard `o` and the same removal row, at depth 2. -/
theorem restDBR_P (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (W : Ino × NamesH → Option NamesH → Prop) (hW : ∀ s, W s none)
    (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (d : DA) :
    RestDBR c img eqD d.prov Rm L d ⊢ RestDBwP c img eqD o W Rm L d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  iunfold RestDBR at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i, %hd, %hm, %hs, %D, %M, %E, %hf, #H1, #H2, #H3, Hcd, Htd,
    Hcm, Htm, Hsc, Hdbn, Hfile, #Hcert, Hraw, Hroot⟩, #Hid⟩
  obtain ⟨hR, s1, s2, s3, hln, hdb, hi, hsn1⟩ := hf
  iunfold dataRootU at Hroot
  icases Hroot with ⟨#Hos, #Hab, #Hsi, %jd', Hp, -⟩
  ihave ⟨%hj, Hp⟩ := osPathS_rootInoW L R c.dd (DFrac.own 1) jd' jd hR $$ Hp
  obtain ⟨rfl, hRok⟩ := hj
  iunfold RestDBwP
  isplitr; · ipureintro; exact hpr
  iframe Hid
  iexists R, jd', hd, some (jm, hm), some (js, hs), M, E
  isplitr
  · ipureintro; exact ⟨hR, fun h => by simp at h, fun _ => by simp, hsn1, probeAgree_none _ _ _ _⟩
  iframe
  icases touchLeft_kindK L hd $$ Htd with ⟨%htd, Htd⟩
  icases touchLeft_kindK L hm $$ Htm with ⟨%htm, Htm⟩
  rw [lvlRow_some]
  isplitl [Hcd Htd]
  · ihave Hcpy := linkCopy_of_spine L jd' go!"member" (some go!"snap") (jm, hm)
      (fun g e K => by cases e; exact lvlFactK_of s2 (fun K b => (hln K).2 b) K) $$ H1
    simp only [memberKq_some, linkKeep_none]
    iframe Hcd Htd H1 Hcpy; ipureintro; exact ⟨s1, fun K b => (hln K).1 b⟩
  isplitl [Hcm Htm]
  · rw [orow_some, lvlRow_some]; iframe Hcm Htm H2; simp only [linkCopy, linkKeep_none]; isplitr <;> iempintro
  isplitl [Hsc Hdbn Hfile Hraw]
  · rw [orow_some]
    iexists none, 0
    iframe H3 Hsc Hraw
    isplitr; · ipureintro; exact ⟨hW _, settledLb_of_settled s3 0⟩
    isplitr; · iunfold commitLbOr; ileft; ipureintro; rfl
    isplitl [Hdbn]; · iunfold rmWinRow; rw [orow_none]; iexact Hdbn
    iunfold dbRowP
    rw [hdb, orow_some]
    iexists i
    iframe Hfile
    isplitr; · ipureintro; exact hi
    iapply dbCertP_mono c.γ (o := False) (fun h => h.elim) d.prov D
    iapply (dbCertP_false c.γ (o := False) id d.prov D).2
    iexact Hcert
  iapply dataRootW_of L c R hRok jd' hR (some (js, hs)) $$ Hos Hab Hsi [Hp]
  · iexists jd'; iframe Hp; ipureintro; exact hR
  rw [orow_some]; iexact H3

/-- (I-F, I-B; Data/K1 P2) **The full-depth form at a guard is an instance of the one formula**: `RestDBRP` at the
guard `o0` and the data's provenance is `RestDBwP` at any weaker guard `o` and the same removal row, at depth 2. -/
theorem restDBRP_P (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o0 o : Prop) (ho : o0 → o) (W : Ino × NamesH → Option NamesH → Prop)
    (hW : ∀ s, W s none) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (d : DA) :
    RestDBRP c img eqD o0 d.prov Rm L d ⊢ RestDBwP c img eqD o W Rm L d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  iunfold RestDBRP at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i, %hd, %hm, %hs, %D, %M, %E, %hf, #H1, #H2, #H3, Hcd, Htd,
    Hcm, Htm, Hsc, Hdbn, Hfile, #Hcert, Hraw, Hroot⟩, #Hid⟩
  obtain ⟨hR, s1, s2, s3, hln, hdb, hi, hsn1⟩ := hf
  iunfold dataRootU at Hroot
  icases Hroot with ⟨#Hos, #Hab, #Hsi, %jd', Hp, -⟩
  ihave ⟨%hj, Hp⟩ := osPathS_rootInoW L R c.dd (DFrac.own 1) jd' jd hR $$ Hp
  obtain ⟨rfl, hRok⟩ := hj
  iunfold RestDBwP
  isplitr; · ipureintro; exact hpr
  iframe Hid
  iexists R, jd', hd, some (jm, hm), some (js, hs), M, E
  isplitr
  · ipureintro; exact ⟨hR, fun h => by simp at h, fun _ => by simp, hsn1, probeAgree_none _ _ _ _⟩
  iframe
  icases touchLeft_kindK L hd $$ Htd with ⟨%htd, Htd⟩
  icases touchLeft_kindK L hm $$ Htm with ⟨%htm, Htm⟩
  rw [lvlRow_some]
  isplitl [Hcd Htd]
  · ihave Hcpy := linkCopy_of_spine L jd' go!"member" (some go!"snap") (jm, hm)
      (fun g e K => by cases e; exact lvlFactK_of s2 (fun K b => (hln K).2 b) K) $$ H1
    simp only [memberKq_some, linkKeep_none]
    iframe Hcd Htd H1 Hcpy; ipureintro; exact ⟨s1, fun K b => (hln K).1 b⟩
  isplitl [Hcm Htm]
  · rw [orow_some, lvlRow_some]; iframe Hcm Htm H2; simp only [linkCopy, linkKeep_none]; isplitr <;> iempintro
  isplitl [Hsc Hdbn Hfile Hraw]
  · rw [orow_some]
    iexists none, 0
    iframe H3 Hsc Hraw
    isplitr; · ipureintro; exact ⟨hW _, settledLb_of_settled s3 0⟩
    isplitr; · iunfold commitLbOr; ileft; ipureintro; rfl
    isplitl [Hdbn]; · iunfold rmWinRow; rw [orow_none]; iexact Hdbn
    iunfold dbRowP
    rw [hdb, orow_some]
    iexists i
    iframe Hfile
    isplitr; · ipureintro; exact hi
    iapply dbCertP_mono c.γ ho d.prov D $$ Hcert
  iapply dataRootW_of L c R hRok jd' hR (some (js, hs)) $$ Hos Hab Hsi [Hp]
  · iexists jd'; iframe Hp; ipureintro; exact hR
  rw [orow_some]; iexact H3

/-- (I-F, I-B, I-S) **`RestDBRP` at `rmLawWN NR` is `RestDBwN`**. -/
theorem restDBRPN_w (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (NR : Perennial.EtcdGrove.Robust.WalAbs → IProp GF)
    (w : Perennial.EtcdGrove.Robust.WalAbs) (L : GooseLocalGS GF) (d : DA) :
    RestDBRP c img eqD (noRecord w) d.prov (rmLawWN NR w d) L d ⊢ RestDBwN c img eqD NR w L d := by
  unfold RestDBwN
  exact restDBRP_P c img eqD (noRecord w) (noRecord w) id noWin (fun _ => rfl) (rmLawWN NR w d) L d

/-- (I-F, I-B, I-S) **`RestDBN` is `RestDBwN`**. -/
theorem restDBN_w (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (NR : Perennial.EtcdGrove.Robust.WalAbs → IProp GF)
    (w : Perennial.EtcdGrove.Robust.WalAbs) (L : GooseLocalGS GF) (d : DA) :
    RestDBN c img eqD d.prov NR w L d ⊢ RestDBwN c img eqD NR w L d := by
  unfold RestDBN RestDBwN
  exact restDBR_P c img eqD (noRecord w) noWin (fun _ => rfl) (rmLawWN NR w d) L d

/-- (Data/K1 P2) **A born member's directory at its guard beside the WAL `w`** (`restDBRP_P` at `noRecord w`). -/
theorem restDBRP_w (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (w : Perennial.EtcdGrove.Robust.WalAbs) (L : GooseLocalGS GF) (d : DA) :
    RestDBRP c img eqD (noRecord w) d.prov (rmLawW w d) L d ⊢ RestDBw c img eqD w L d :=
  restDBRPN_w c img eqD (fun _ => iprop(False)) w L d

/-- (I-F, I-B, I-S) **A born member's directory at rest is an instance of the one formula** (`restDBR_P` at the
WAL's guard and removal law). -/
theorem restDB_w (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (w : Perennial.EtcdGrove.Robust.WalAbs) (L : GooseLocalGS GF) (d : DA) :
    RestDB c img eqD d.prov w L d ⊢ RestDBw c img eqD w L d :=
  restDBN_w c img eqD (fun _ => iprop(False)) w L d

end crash

end Skel
end etcd_dist
end EtcdGrove
end Perennial
