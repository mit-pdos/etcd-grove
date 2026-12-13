/- Lean-first (no Rocq counterpart).

**The raw snapshot directory crosses a crash with a revived index** (D1 (c), the born store's `ren j` arm losing the
rename; ledger 2026-12-12, D1 (c)): `snapDirRawM_crash` with `bodyCrashK`'s revival kit (`reviveG`, `ko`), the new
generation's files tracked (`keepMK`: the kept files and the revived one), and the revived index durably named (`E`:
the kit's half claim excludes a free name there, so it is in `E ∖ M`). Beside `SnapDirRaw` (which seals
`snapDirRawM`), so that its importers do not rebuild for it.

Defs tier: a lemma; no proof of a Go function. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirRaw
import all Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirRaw
import all Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace snapCrash

open Iris Iris.BI Iris.ProofMode Fs backend

section core
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext] [go.BasicIntoValInj]
variable [sem : go.Semantics]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [nec : FsNoErrAll]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The directory's contents across the crash, with a revived index and the files named** (`bodyCrashM` with
`bodyCrashK`'s kit; ledger "the live install's lend", data-r5 lead 4; I-S): the kit (`reviveG … ko`) puts its index back
among the files (`keepMK`), which is durably named (`E`); the removal facts are weakened once, by a wand that may own what
refutes them (`HW`), away from the revived index. Generic in the old files' invariants (`Oi`, `Sh`): the raw form's
(`snapDirRawM_crashK`) and the running invariant's (`snapDir_crashRawMK`). -/
theorem bodyCrashMK (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (γd : GName)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF) (ko : Option (w64 × Data))
    (hJ : lookupH R V' sd = some (.dir J))
    (hD : ∀ x ∈ D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x))
    (hDt : ∀ x ∈ D, V'.now.entry J go!".touch" ≠ some (.file x))
    (Oi : IProp GF) (Sh : Roots → IProp GF) (M : GMap w64 Data) (E F : GMap w64 Unit)
    (hMF : ∀ i, F !! i ≠ none ↔ (E !! i = none ∧ M !! i = none)) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      (∀ S : w64 → Prop, □ (∀ i, ⌜S i⌝ → Rm i) -∗ □ (∀ i, ⌜S i ∧ kidx ko ≠ some i⌝ → Rm' i)) -∗
      □ (∀ j Dt, img j Dt -∗ img' j Dt) -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      ghostMapAuth γd 1 E -∗ ([∗map] i ↦ D ∈ M, fileOldG (hG := ⟨G, L⟩) Oi Sh sd img E i D) -∗
      ([∗map] i ↦ _x ∈ F, freeG (hG := ⟨G, L⟩) Oi Sh (snap.snapDBPath sd i)) -∗
      □ (∀ i, ⌜E !! i ≠ none⌝ → snapSaved (hG := ⟨G, L⟩) γd i) -∗ □ (∀ i, ⌜E !! i ≠ none ∧ M !! i = none⌝ → Rm i) -∗
      ([∗list] i ∈ snap.allW64, slotR (hG := ⟨G, L'⟩) R sd J V' i) -∗
      reviveG (hG := ⟨G, L⟩) R sd V' img ko ={⊤}=∗
      ∃ (D' : List Ino) (M' : GMap w64 Data) (F' : GMap w64 Unit), ⌜(∀ i, M' !! i = keepMK V' J E M ko i) ∧
          ∀ j Dj, ko = some (j, Dj) → E !! j ≠ none⌝ ∗
        snapTouchOwn (hG := ⟨G, L'⟩) (namesOf V' J (.except snap.snapDirNames)) ∗
        ghostMapAuth γd 1 E ∗ ⌜∀ i, F' !! i ≠ none ↔ (E !! i = none ∧ M' !! i = none)⌝ ∗
        ([∗map] i ↦ D ∈ M', fileOldG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) sd img' E i D) ∗
        ([∗map] i ↦ _x ∈ F', freeG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) (snap.snapDBPath sd i)) ∗
        □ (∀ i, ⌜E !! i ≠ none⌝ → snapSaved (hG := ⟨G, L'⟩) γd i) ∗
        □ (∀ i, ⌜E !! i ≠ none ∧ M' !! i = none⌝ → Rm' i) ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D' ++ D) tt V' := by
  classical
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  iintro #Hk #Hsh #HE HW #Himg Hcr Ha HM HF #HEs #HRm Hslots Hkit
  imod crashRest_treeWf' Q L L' D tt V' R ⊤ CoPset.subseteq_top $$ Hsh Hcr with ⟨%hwf, Hcr⟩
  -- the kit's index: neither a file nor a free name of the old contents
  imod reviveG_notIn Q L L' D tt V' R J sd img E M F ko Oi Sh $$ Hk HE Hcr Hkit HM HF
    with ⟨%hko, Hcr, Hkit, HM, HF⟩
  -- the revived index is durably named (neither a file nor a free name: `E ∖ M`)
  have hkE : ∀ j Dj, ko = some (j, Dj) → E !! j ≠ none := by
    intro j Dj hj hE
    obtain ⟨hMj, hFj⟩ := hko j Dj hj
    exact ((hMF j).2 ⟨hE, hMj⟩) hFj
  -- the removal facts weakened, away from the revived index
  ihave #HRm2 := HW $$ %(fun i => E !! i ≠ none ∧ M !! i = none) HRm
  ihave HM := map_toList _ snap.allW64 M bootSnap.allW64_nodup (fun i _ => bootSnap.mem_allW64 i) $$ HM
  ihave HF := map_toList _ snap.allW64 F bootSnap.allW64_nodup (fun i _ => bootSnap.mem_allW64 i) $$ HF
  ihave Hold := BigSepL.bigSepL_sep_eqv_symm.1 $$ [HM HF]
  · iframe HM HF
  ihave Hall := BigSepL.bigSepL_sep_eqv_symm.1 $$ [Hold Hslots]
  · iframe Hold Hslots
  ihave Hkits := bigSepL_revive (hG := ⟨G, L⟩) R sd V' img ko snap.allW64 bootSnap.allW64_nodup
    (fun j _ _ => bootSnap.mem_allW64 j) $$ Hkit
  ihave Hall := BigSepL.bigSepL_sep_eqv_symm.1 $$ [Hall Hkits]
  · iframe Hall Hkits
  -- the leftover probe file: taken from `crashRest`, whole
  have hcurT : (namesOf V' J (.except snap.snapDirNames)).cur !! go!".touch" = V'.now.entry J go!".touch" := by
    unfold namesOf
    simp only
    rw [restrictN_lookup _ _ _ (show (NameSet.except snap.snapDirNames).Mem go!".touch" from
      fun hm => bootSnap.touch_not_snapName _ hm rfl), entsOf_lookup]
  have htouchName : ∀ i, snap.snapDBName i ≠ go!".touch" := by
    intro i h
    have hl := congrArg List.length h
    rw [bootSnap.snapDBName_length] at hl
    simp at hl
  ihave Htk : iprop(∃ Dt : List Ino, ⌜∀ x ∈ Dt, V'.now.entry J go!".touch" = some (.file x)⌝ ∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (Dt ++ D) tt V' ∗
      snapTouchOwn (hG := ⟨G, L'⟩) (namesOf V' J (.except snap.snapDirNames))) $$ [Hcr]
  · unfold snapTouchOwn
    rw [onFs_some hfs']
    by_cases hT : ∃ x, V'.now.entry J go!".touch" = some (.file x)
    · obtain ⟨x, hx⟩ := hT
      icases crashRest_take_named (gooseOsGS (L := L)) (gooseOsGS (L := L')) Q D tt V' [x]
        (by intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact fun hm => hDt _ hm hx)
        (List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩)
        (by intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact ⟨J, _, hx⟩)
        $$ Hcr with ⟨Hx, Hcr⟩
      icases BigSepL.bigSepL_singleton.1 $$ Hx with ⟨%f, Hf⟩
      iexists [x]
      iframe Hcr
      isplitr
      · ipureintro; intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact hx
      iright
      iexists x
      isplitr
      · ipureintro; rw [hcurT]; exact hx
      iapply osFileStart_trFile' L' x f
      iapply (fileStart_eq (L := L') x f).1 $$ Hf
    · iexists []
      rw [List.nil_append]
      iframe Hcr
      isplitr
      · ipureintro; intro y hy; cases hy
      ileft
      ipureintro
      intro i hi
      rw [hcurT] at hi
      exact hT ⟨i, hi⟩
  icases Htk with ⟨%Dt, %hDtT, Hcr, HtouchO⟩
  have hDl : ∀ x ∈ Dt ++ D, ∀ i ∈ snap.allW64, V'.now.entry J (snap.snapDBName i) ≠ some (.file x) := by
    intro x hx i _ hxi
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨-, hn⟩ := hwf.2.2.2.2 J _ J _ _ hxi (hDtT x hx)
      exact htouchName i hn
    · exact hD x hx i hxi
  imod loopGK Q L L' tt V' hV R J sd img E M F hMF ko hko hJ hwf.2.2.2.2 Oi Sh snap.allW64 (Dt ++ D)
    bootSnap.allW64_nodup hDl $$ Hk Hsh HE Hcr [Hall] with ⟨%D', Hcr, Hnew⟩
  · unfold oldAtG; iexact Hall
  -- the new generation's maps
  unfold newAtRK
  icases BigSepL.bigSepL_sep_eqv.1 $$ Hnew with ⟨HM', HF'⟩
  icases list_toMap _ _ snap.allW64 bootSnap.allW64_nodup $$ HM' with ⟨%M', %hM', -, HM'⟩
  icases list_toMap _ _ snap.allW64 bootSnap.allW64_nodup $$ HF' with ⟨%F', %hF', -, HF'⟩
  have hM'i : ∀ i, M' !! i = keepMK V' J E M ko i := fun i => hM' i (bootSnap.mem_allW64 i)
  have hF'i : ∀ i, F' !! i = keepF V' J E M F i := fun i => hF' i (bootSnap.mem_allW64 i)
  -- the image facts weakened, `img → img'`
  ihave HM' := BigSepM.bigSepM_impl (Ψ := fun i Dt =>
    fileOldG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) sd img' E i Dt) $$ HM' []
  · iintro !> %i %Dt %_ Hf
    iunfold fileOldG at Hf
    iunfold fileOldG
    icases Hf with ⟨Hf, #Hi⟩
    iframe Hf
    iintro !>
    iapply Himg $$ Hi
  imodintro
  iexists D' ++ Dt, M', F'
  rw [List.append_assoc]
  iframe Hcr HtouchO
  isplitr; · ipureintro; exact ⟨hM'i, hkE⟩
  iframe Ha HM' HF'
  isplitr
  · ipureintro
    intro i
    rw [hF'i, hM'i]
    by_cases hk : ∃ Dj, ko = some (i, Dj)
    · obtain ⟨Dj, hkd⟩ := hk
      obtain ⟨hMi, hFi⟩ := hko i Dj hkd
      subst hkd
      simp [keepMK, keepF, hMi, hFi]
    rw [keepMK_ne hk]
    unfold keepF keepM
    cases hMi : M !! i with
    | some Dt =>
      by_cases hk : keepP V' J E i
      · simp only [hk, ite_true]
        constructor
        · intro h; exact absurd rfl h
        · rintro ⟨-, h⟩; cases h
      · simp only [hk, ite_false]
        have hE : E !! i = none := by
          cases h : E !! i with
          | none => rfl
          | some _ => exact absurd (Or.inr (by rw [h]; simp)) hk
        simp [hE]
    | none =>
      simp only
      rw [hMF i, hMi]
      simp
  isplitr
  · iintro !> %i %hi
    iapply snapSaved_gen L L'
    iapply HEs $$ %i %hi
  iintro !> %i %hi
  obtain ⟨hEi, hMi'⟩ := hi
  rw [hM'i] at hMi'
  have hk : ¬ ∃ Dj, ko = some (i, Dj) := by
    rintro ⟨Dj, hkd⟩
    subst hkd
    simp [keepMK] at hMi'
  rw [keepMK_ne hk] at hMi'
  have hMi : M !! i = none := by
    unfold keepM at hMi'
    cases h : M !! i with
    | none => rfl
    | some Dt =>
      rw [h] at hMi'
      have hk : keepP V' J E i := Or.inr hEi
      simp [hk] at hMi'
  iapply HRm2 $$ %i %(⟨⟨hEi, hMi⟩, kidx_ne hk⟩)


/-- **The raw directory crosses a crash, reviving one index** (`snapDirRawM_crash` with `bodyCrashK`'s kit): a lent
`<j>.snap.db` whose rename the crash lost is a file of the new generation again (`keepMK`), its removal fact dropped
(`HW`: the removal facts weakened away from the revived index). -/
theorem snapDirRawM_crashK (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (γd : GName)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit)
    (ko : Option (w64 × Data))
    (hJ : lookupH R V' sd = some (.dir J))
    (hD : ∀ x ∈ D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x))
    (hDt : ∀ x ∈ D, V'.now.entry J go!".touch" ≠ some (.file x)) :
    ⊢ snapDirRawM (hG := ⟨G, L⟩) R sd γd img Rm M E -∗ osSharedInv (L := L) R -∗
      (∀ S : w64 → Prop, □ (∀ i, ⌜S i⌝ → Rm i) -∗ □ (∀ i, ⌜S i ∧ kidx ko ≠ some i⌝ → Rm' i)) -∗
      □ (∀ j Dt, img j Dt -∗ img' j Dt) -∗
      snapDirKeptF (hG := ⟨G, L⟩) R V' sd -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      dirOwnRawR (hG := ⟨G, L'⟩) R sd J V' -∗
      ([∗list] i ∈ snap.allW64, slotR (hG := ⟨G, L'⟩) R sd J V' i) -∗
      reviveG (hG := ⟨G, L⟩) R sd V' img ko ={⊤}=∗
      ∃ (D' : List Ino) (M' : GMap w64 Data), ⌜(∀ i, M' !! i = keepMK V' J E M ko i) ∧
          ∀ j Dj, ko = some (j, Dj) → E !! j ≠ none⌝ ∗
        snapDirRawM (hG := ⟨G, L'⟩) R sd γd img' Rm' M' E ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D' ++ D) tt V' := by
  classical
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  iintro Hraw #Hsh HW #Himg #Hkf Hcr Hown Hslots Hkit
  ihave #Hk : keptJ (hG := ⟨G, L⟩) R sd J $$ []
  · iunfold keptJ
    iintro !> %dq %j Hp
    iunfold snapDirKeptF at Hkf
    ihave %h := Hkf $$ Hp
    ipureintro; rw [hJ] at h; injection h with h; injection h with h; exact h.symm
  iunfold snapDirRawM at Hraw
  icases Hraw with ⟨%J0, %h0, %F, Hd0, -, Ha, %hMF, HM, HF, #HEs, #HRm⟩
  imod dirCrash Q L L' D tt V' hV R J J0 sd h0 hJ ⊤ CoPset.subseteq_top $$ Hk Hsh Hcr Hd0 Hown
    with ⟨-, Hcr, -, Hdn⟩
  ihave #HE : shEq (hG := ⟨G, L⟩) Q L L' tt V' R (rootsIs R) $$ []
  · iunfold shEq
    iintro !> %R0 %Dl Hr Hcr
    iunfold rootsIs at Hr
    icases Hr with %hr
    imodintro
    iframe Hcr
    ipureintro; exact hr
  imod bodyCrashMK Q L L' D tt V' hV R J sd γd img img' Rm Rm' ko hJ hD hDt iprop(emp) (rootsIs R) M E F hMF
    $$ Hk Hsh HE HW Himg Hcr Ha HM HF HEs HRm Hslots Hkit
    with ⟨%D', %M', %F', %hM', Ht, Ha, %hMF', HM', HF', #HEs', #HRm', Hcr⟩
  imodintro
  iexists D', M'
  iframe Hcr
  isplitr; · ipureintro; exact hM'
  iunfold snapDirRawM
  iexists J, namesOf V' J (.except snap.snapDirNames), F'
  iframe Hdn Ht Ha HM' HF' HEs' HRm'
  ipureintro; exact hMF'

/-- (ledger "the live install's lend", data-r5 lead 4; I-S) **`snapDir_crashRawM` with a revived index**: the running
generation's directory crosses a crash into the raw form with its contents named, and the kit (`reviveG … ko`: a lent
`<j>.snap.db` the store kept half of) puts its index back among the files (`keepMK`), durably named; the removal facts
are weakened once, by a wand that may own what refutes them (`HW`), away from the revived index (`bodyCrashMK`). -/
theorem snapDir_crashRawMK (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (γd : GName)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF) (ko : Option (w64 × Data))
    (hJ : lookupH R V' sd = some (.dir J))
    (hD : ∀ x ∈ D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x))
    (hDt : ∀ x ∈ D, V'.now.entry J go!".touch" ≠ some (.file x)) :
    ⊢ £ 1 -∗ snapDirKeep (hG := ⟨G, L⟩) sd γd img Rm -∗ crashed (hC := L.goose_crashGS) -∗
      (∀ S : w64 → Prop, □ (∀ i, ⌜S i⌝ → Rm i) -∗ □ (∀ i, ⌜S i ∧ kidx ko ≠ some i⌝ → Rm' i)) -∗
      □ (∀ j Dt, img j Dt -∗ img' j Dt) -∗
      snapDirKeptF (hG := ⟨G, L⟩) R V' sd -∗ osSharedInv (L := L) R -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      dirOwnRawR (hG := ⟨G, L'⟩) R sd J V' -∗
      ([∗list] i ∈ snap.allW64, slotR (hG := ⟨G, L'⟩) R sd J V' i) -∗
      reviveG (hG := ⟨G, L⟩) R sd V' img ko ={⊤}=∗
      ∃ (D' : List Ino) (M M' : GMap w64 Data) (E : GMap w64 Unit), ⌜(∀ i, M' !! i = keepMK V' J E M ko i) ∧
          ∀ j Dj, ko = some (j, Dj) → E !! j ≠ none⌝ ∗
        snapDirRawM (hG := ⟨G, L'⟩) R sd γd img' Rm' M' E ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D' ++ D) tt V' := by
  have hfs := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  have hfileO : ∀ (E : GMap w64 Unit) (i : w64) (Dt : Data),
      (iprop(snapFileAt (hG := ⟨G, L⟩) sd E i Dt ∗ □ img i Dt) : IProp GF) =
        fileOldG (hG := ⟨G, L⟩) (osInv (L := L)) (osSharedInv (L := L)) sd img E i Dt := by
    intro E i Dt
    unfold snapFileAt fileOldG fileAtDurS fileAtPend
    rw [onFs_some hfs, onFs_some hfs]
    rfl
  have hfreeO : ∀ (i : w64), fileFreeDur (hG := ⟨G, L⟩) (snap.snapDBPath sd i) =
      freeG (hG := ⟨G, L⟩) (osInv (L := L)) (osSharedInv (L := L)) (snap.snapDBPath sd i) := by
    intro i; unfold fileFreeDur; rw [onFs_some hfs]; rfl
  iintro Hlc Hkeep #Hcrd HW #Himg #Hk #Hsh Hcr Hown Hslots Hkit
  ihave #HkJ : keptJ (hG := ⟨G, L⟩) R sd J $$ []
  · iunfold keptJ
    iintro !> %dq %j Hp
    iunfold snapDirKeptF at Hk
    ihave %h := Hk $$ Hp
    ipureintro; rw [hJ] at h; injection h with h; injection h with h; exact h.symm
  unfold snapDirKeep
  icases Hkeep with ⟨%γk, %γl, %γh, #Hinv, Htok⟩
  iinv Hinv with Hi Hclose
  imod (lc_fupd_elim_later (P := snapDirInvK (hG := ⟨G, L⟩) sd γd γk γl γh img Rm)) $$ Hlc Hi with Hi
  iunfold snapDirInvK at Hi
  icases Hi with ⟨⟨%J0, %h0, Hown0, Harm0⟩, Hb⟩
  icases Hb with (Hb | ⟨-, Ht⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Htok Ht
  irevert Hown0
  unfold snap.snapDirOwnAt
  rw [onFs_some hfs]
  iintro ⟨%sd0, %R0, %q0, %qc0, %n0, %hp0, #Hosi0, #Hsh0, Hp0, Hc0, Hn0, #Hlb0, %hnd0, %hsh0⟩
  have hsd0 : sd0 = sd := by
    have h0' := congrFun hp0 0
    unfold snap.snapDBPath at h0'
    exact (List.append_cancel_right h0').symm
  subst sd0
  imod crashRest_roots Q L L' D tt V' R R0 (⊤ \ ↑snapDirN) osShN_snapDirN $$ Hsh Hsh0 Hcr
    with ⟨%hR0, Hcr⟩
  subst R0
  ihave Hd0 : dirR (hG := ⟨G, L⟩) R sd J0 h0 $$ [Hp0 Hc0 Hn0]
  · iunfold dirR
    iexists q0, qc0, n0
    iframe Hp0 Hc0 Hn0 Hlb0
    ipureintro; exact ⟨hnd0, hsh0⟩
  imod dirCrash Q L L' D tt V' hV R J J0 sd h0 hJ (⊤ \ ↑snapDirN) osShN_snapDirN $$ HkJ Hsh Hcr Hd0 Hown
    with ⟨%hJ0, Hcr, Hd0, Hdn⟩
  subst J0
  -- the old claim back into the old invariant, closed on its crashed arm
  iunfold dirR at Hd0
  icases Hd0 with ⟨%q2, %qc2, %n2, Hp2, Hc2, Hn2, #Hlb2, %hnd2, %hsh2⟩
  ihave Hown0 : snap.snapDirOwnAt (hG := ⟨G, L⟩) (snap.snapDBPath sd) J h0 $$ [Hp2 Hc2 Hn2]
  · iunfold snap.snapDirOwnAt
    rw [onFs_some hfs]
    iexists sd, R, q2, qc2, n2
    isplitr; · ipureintro; rfl
    isplitr; · iexact Hosi0
    isplitr; · iexact Hsh0
    iframe Hp2 Hc2 Hn2 Hlb2
    ipureintro; exact ⟨hnd2, hsh2⟩
  imod Hclose $$ [Hown0 Harm0 Htok] with -
  · inext
    iunfold snapDirInvK
    isplitl [Hown0 Harm0]
    · iexists J, h0
      iframe Hown0 Harm0
    iright
    iframe Hcrd Htok
  -- the contents, at the file system's invariants
  iunfold snapDirBody at Hb
  icases Hb with ⟨%M, %E, %F, Ha, %hMF, HM, HF, #HEs, #HRm⟩
  ihave HM := (BigSepM.bigSepM_mono_of_forall (Ψ := fun i Dt =>
    fileOldG (hG := ⟨G, L⟩) (osInv (L := L)) (osSharedInv (L := L)) sd img E i Dt)
    (fun {i Dt} => by rw [hfileO])) $$ HM
  ihave HF := (BigSepM.bigSepM_mono_of_forall (Ψ := fun i (_ : Unit) =>
    freeG (hG := ⟨G, L⟩) (osInv (L := L)) (osSharedInv (L := L)) (snap.snapDBPath sd i))
    (fun {i _} => by rw [hfreeO])) $$ HF
  ihave #HE : shEq (hG := ⟨G, L⟩) Q L L' tt V' R (osSharedInv (L := L)) $$ []
  · iunfold shEq
    iintro !> %R0 %Dl #Hr Hcr
    iapply crashRest_roots Q L L' Dl tt V' R R0 ⊤ CoPset.subseteq_top $$ Hsh Hr Hcr
  imod bodyCrashMK Q L L' D tt V' hV R J sd γd img img' Rm Rm' ko hJ hD hDt (osInv (L := L))
    (osSharedInv (L := L)) M E F hMF $$ HkJ Hsh HE HW Himg Hcr Ha HM HF HEs HRm Hslots Hkit
    with ⟨%D', %M', %F', %hM', Htouch, Ha, %hMF', HM', HF', #HEs', #HRm', Hcr⟩
  imodintro
  iexists D', M, M', E
  iframe Hcr
  isplitr; · ipureintro; exact hM'
  iunfold snapDirRawM
  iexists J, namesOf V' J (.except snap.snapDirNames), F'
  iframe Hdn Htouch Ha HM' HF' HEs' HRm'
  ipureintro; exact hMF'

end core

end snapCrash
end EtcdGrove
end Perennial
