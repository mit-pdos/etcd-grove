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
      cl.RmC cl.RmC hlkJ hDs hDt $$ Hraw Hsi [] [] Hk Hr Hown Hslots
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

end restCrash

end Robust
end EtcdGrove
end Perennial

end
