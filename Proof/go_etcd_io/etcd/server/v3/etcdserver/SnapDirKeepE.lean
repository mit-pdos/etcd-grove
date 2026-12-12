/- Lean-first (no Rocq counterpart).

**Live snapshot directory invariant `snapDirKeepE` / `snapDirInvHE` and D63/D64/D80 operations over `snapDirBodyE`**
(I-S, I-B, D63, D64, D80; v6 snapshot track, #92 7656277224, 7658242303).

Side module (0 existing specs edited, 0 TCB rows moved): wraps `SnapDirEntryDir.snapDirBodyE` in
the live crash-safe invariant `snapDirInvKE` (`snapDirN`), providing:
* `snapDirKeepE` (crash-side owner holding `token γk`) and `snapDirInvHE` (persistent caller handle);
* `snapDirKeepE_alloc`: allocates `snapDirKeepE ∗ snapDirInvHE` from `snapDirBodyE`;
* **D64 `SaveDBFrom` (`snapDirBodyE_link_fresh`, `snapDirBodyE_link_eexist`)**: atomic fresh link
  and `EEXIST` transitions on `snapDirBodyE` (extracting D80 `□ img k D_win` on `EEXIST` and
  combining with `SnapDirEntryDir.snapDirBodyE_fsyncDir_saved` for `SaveDBFrom.spec` verbatim);
* **D64 `ReleaseSnapDBs` (`snapDirBodyE_unlink`)**: atomic `os.Remove` transition given `□ Rm k`,
  keeping `S` certified across the unsynced pending-absence window (no premature `freeG`);
* **D63 `OpenSnapshotBackend` (`snapDirBodyE_take`)**: given `snapSaved γd k` and `Rm k -∗ False`,
  proves `k ∈ U`, `allowAbsent = false`, `h.cur !! snapDBName k = some (.file x)` with `S !! x = some D`,
  and extracts `osNames j (.only [snapDBName k]) 1 h ∗ fileHoldsMDurS x D ∗ □ img k D` for `os.Rename`;
* **Uniform crash (`snapDirKeepE_crash`)**: eliminates `▷` via `£ 1`, parks `crashed ∗ token γk` in
  `snapDirInvKE`, and crashes `snapDirBodyE osInv osSharedInv` into settled at-rest
  `snapDirBodyE emp (rootsIs R)` at `L'` via `SnapDirEntryDir.snapDirBodyE_crash`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirEntryDir

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace snapEntry

open Iris Iris.BI Iris.ProofMode Fs backend snapCrash

/-! ### Part 1: Live invariant `snapDirInvKE`, `snapDirKeepE`, `snapDirInvHE` -/

section liveInv
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- **Live snapshot directory invariant body** (I-S, I-B): holds either the live uniform
`snapDirBodyE osInv osSharedInv`, or `crashed ∗ token γk` after the crash law consumes the body. -/
def snapDirInvKE (sd : GoString) (γd γk : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) : IProp GF :=
  iprop(snapDirBodyE osInv osSharedInv sd γd img Rm ∨
    crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token γk)

/-- **Crash-side handle of the live snapshot directory** (I-S, I-B): invariant + crash token `token γk`. -/
def snapDirKeepE (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) : IProp GF :=
  iprop(∃ γk : GName, inv snapDirN (snapDirInvKE sd γd γk img Rm) ∗ token γk)

/-- **Persistent caller handle of the live snapshot directory** (I-S, I-B): for `SaveDBFrom`,
`ReleaseSnapDBs`, and `OpenSnapshotBackend`. -/
def snapDirInvHE (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) : IProp GF :=
  iprop(∃ γk : GName, inv snapDirN (snapDirInvKE sd γd γk img Rm))

instance snapDirInvHE_persistent (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) :
    Persistent (snapDirInvHE (GF := GF) sd γd img Rm) := by
  unfold snapDirInvHE; infer_instance

/-- Extract the persistent caller handle from `snapDirKeepE`. -/
theorem snapDirKeepE_handle (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) :
    snapDirKeepE (GF := GF) sd γd img Rm ⊢ snapDirInvHE sd γd img Rm ∗ snapDirKeepE sd γd img Rm := by
  unfold snapDirKeepE snapDirInvHE
  iintro ⟨%γk, #Hi, Ht⟩
  isplitr
  · iexists γk; iexact Hi
  · iexists γk; iframe Hi Ht

/-- **Allocate `snapDirKeepE ∗ snapDirInvHE` from `snapDirBodyE osInv osSharedInv`** (I-S). -/
theorem snapDirKeepE_alloc (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) :
    snapDirBodyE (GF := GF) osInv osSharedInv sd γd img Rm ⊢
      |={⊤}=> snapDirKeepE sd γd img Rm ∗ snapDirInvHE sd γd img Rm := by
  iintro Hb
  imod token_alloc with ⟨%γk, Htk⟩
  imod inv_alloc snapDirN ⊤ (snapDirInvKE sd γd γk img Rm) $$ [Hb] with #Hinv
  · inext; iunfold snapDirInvKE; ileft; iexact Hb
  imodintro
  isplitl [Htk]
  · iunfold snapDirKeepE; iexists γk; iframe Hinv Htk
  · iunfold snapDirInvHE; iexists γk; iexact Hinv

end liveInv

/-! ### Part 2: D64 (`SaveDBFrom` link/EEXIST, `ReleaseSnapDBs` unlink) and D63 (`OpenSnapshotBackend` take) -/

section bodyOps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- **D64 `SaveDBFrom` fresh-link step on `snapDirBodyE`** (I-S, I-B, D64):
given `k ∈ U`, `h'` binding `snapDBName k` to fresh `.file x_new` (`S !! x_new = none`) with
`fileHoldsMDurS x_new D_new ∗ □ img k D_new` and crash-step preservation `hstep`, updates
`snapEntryInv` into `snapEntryLinked` and returns `snapDirBodyE` (covering both fresh link at
`k ∉ E` and pending re-link at `k ∈ E` without prematurely claiming `durNamed`). -/
theorem snapDirBodyE_link_fresh (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E U : GMap w64 Unit) (k : w64)
    (R : Roots) (dq : DFrac) (j x_new : Ino) (qc : Qp) (h h' : NamesH) (S : GMap Ino Data)
    (everLinked allowAbsent : Bool) (D_new : Data)
    (hUk : U !! k = some ())
    (hfits : PathFits (snap.snapDBPath sd k))
    (hcard : snapEntrySCard S everLinked allowAbsent)
    (hfree : allowAbsent = false → everLinked = false)
    (hcur' : h'.cur !! snap.snapDBName k = some (.file x_new))
    (hfresh : S !! x_new = none)
    (hstep : ∀ P : Option Node → Prop, nameCrash (GF := GF) h j (snap.snapDBName k) P ⊢
      nameCrash h' j (snap.snapDBName k) (fun v => v = some (.file x_new) ∨ P v)) :
    ⊢ ghostMapAuth γd 1 E -∗
      ([∗map] k' ↦ _x ∈ U.delete k, snapEntryInv Oi Sh sd img Rm E k') -∗
      □ (∀ k' : w64, ⌜E !! k' ≠ none⌝ → snapSaved γd k') -∗
      □ (∀ k' : w64, ⌜U !! k' = none⌝ → ⌜E !! k' ≠ none⌝ ∗ Rm k') -∗
      Oi -∗ Sh R -∗ osPathS R sd dq j -∗ osCallPerm (callKey R sd) qc -∗
      osNames j (.only [snap.snapDBName k]) (DFrac.own 1) h' -∗
      ([∗map] x ↦ D ∈ S, fileHoldsMDurS x D ∗ □ img k D) -∗
      fileHoldsMDurS x_new D_new -∗ □ img k D_new -∗
      nameCrash h j (snap.snapDBName k) (entryCrashOk E k S allowAbsent) -∗
      □ (⌜allowAbsent = true⌝ → Rm k) -∗
      snapDirBodyE Oi Sh sd γd img Rm := by
  iintro Ha HUrest #HE #Hout HOi HSh Hp Hc Hn' HS Hfx #Himg #Hnc #Hrm
  icases snapEntryInv_link Oi Sh sd img Rm E k h h' j x_new D_new S allowAbsent hcur' hfresh hstep
    $$ HS Hfx Himg Hnc with ⟨HS', #Hnc', %hcurS⟩
  iunfold snapDirBodyE
  iexists E, U
  iframe Ha HE Hout
  iapply (BigSepM.bigSepM_delete (Φ := fun k' _ => snapEntryInv Oi Sh sd img Rm E k') hUk).2
  iframe HUrest
  iapply snapEntryLinked_to_inv
  iunfold snapEntryLinked
  iexists R, dq, j, qc, h', (S.insert x_new D_new), allowAbsent
  iframe HOi HSh Hp Hc Hn' HS' Hnc' Hrm
  ipureintro
  refine ⟨⟨hfits, snapEntrySCard_link hcard hfree x_new D_new⟩, hcurS, fun hn => by rw [hcur'] at hn; cases hn⟩

/-- **D64 + D80 `SaveDBFrom` `EEXIST` step on `snapDirBodyE`** (I-S, I-B, D64, D80):
when `os.Link` sees `EEXIST` (`h.cur !! snapDBName k = some (.file x_win)`), keeps `snapDirBodyE`
intact and extracts the **winning** file's certificate `∃ D_win, □ img k D_win` directly from `S !! x_win`. -/
theorem snapDirBodyE_link_eexist (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E U : GMap w64 Unit) (k : w64)
    (R : Roots) (dq : DFrac) (j x_win : Ino) (qc : Qp) (h : NamesH) (S : GMap Ino Data)
    (everLinked allowAbsent : Bool)
    (hUk : U !! k = some ())
    (hfits : PathFits (snap.snapDBPath sd k))
    (hcard : snapEntrySCard S true allowAbsent)
    (hcur : h.cur !! snap.snapDBName k = some (.file x_win))
    (hSwin : S !! x_win ≠ none) :
    ⊢ ghostMapAuth γd 1 E -∗
      ([∗map] k' ↦ _x ∈ U.delete k, snapEntryInv Oi Sh sd img Rm E k') -∗
      □ (∀ k' : w64, ⌜E !! k' ≠ none⌝ → snapSaved γd k') -∗
      □ (∀ k' : w64, ⌜U !! k' = none⌝ → ⌜E !! k' ≠ none⌝ ∗ Rm k') -∗
      Oi -∗ Sh R -∗ osPathS R sd dq j -∗ osCallPerm (callKey R sd) qc -∗
      osNames j (.only [snap.snapDBName k]) (DFrac.own 1) h -∗
      ([∗map] x ↦ D ∈ S, fileHoldsMDurS x D ∗ □ img k D) -∗
      nameCrash h j (snap.snapDBName k) (entryCrashOk E k S allowAbsent) -∗
      □ (⌜allowAbsent = true⌝ → Rm k) -∗
      snapDirBodyE Oi Sh sd γd img Rm ∗ (∃ D_win : Data, □ img k D_win) := by
  iintro Ha HUrest #HE #Hout HOi HSh Hp Hc Hn HS #Hnc #Hrm
  cases hSx : S !! x_win with
  | none => exact absurd hSx hSwin
  | some D_win =>
    icases (BigSepM.bigSepM_lookup_acc (Φ := fun x D => iprop(fileHoldsMDurS x D ∗ □ img k D)) hSx) $$ HS
      with ⟨⟨Hfx, #Himg⟩, Hback⟩
    ihave HS := Hback $$ [Hfx]
    · iframe Hfx Himg
    isplitl [Ha HUrest HOi HSh Hp Hc Hn HS]
    · iunfold snapDirBodyE
      iexists E, U
      iframe Ha HE Hout
      iapply (BigSepM.bigSepM_delete (Φ := fun k' _ => snapEntryInv Oi Sh sd img Rm E k') hUk).2
      iframe HUrest
      iunfold snapEntryInv
      iexists R, dq, j, qc, h, S, true, allowAbsent
      iframe HOi HSh Hp Hc Hn HS Hnc Hrm
      ipureintro
      refine ⟨⟨hfits, hcard⟩, ?_, fun ⟨_, hn⟩ => by rw [hcur] at hn; cases hn⟩
      rw [hcur]; exact ⟨rfl, x_win, rfl, hSwin⟩
    · iexists D_win; iexact Himg

/-- **D64 `ReleaseSnapDBs` atomic unlink step on `snapDirBodyE`** (I-S, D64; pending absence window):
given `k ∈ U`, `□ Rm k`, and `h'` after `os.Remove(<k>.snap.db)` (`h'.cur !! b = none`) with crash
step preservation `hstep`, sets `allowAbsent := true` while keeping `S` certified so crash cuts
dropping the unsynced unlink still certify every surviving file (no premature `freeG`!). -/
theorem snapDirBodyE_unlink (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E U : GMap w64 Unit) (k : w64)
    (R : Roots) (dq : DFrac) (j : Ino) (qc : Qp) (h h' : NamesH) (S : GMap Ino Data)
    (everLinked allowAbsent : Bool)
    (hUk : U !! k = some ())
    (hfits : PathFits (snap.snapDBPath sd k))
    (hcard : snapEntrySCard S everLinked allowAbsent)
    (hcur' : h'.cur !! snap.snapDBName k = none)
    (hstep : ∀ P : Option Node → Prop, nameCrash (GF := GF) h j (snap.snapDBName k) P ⊢
      nameCrash h' j (snap.snapDBName k) (fun v => v = none ∨ P v)) :
    ⊢ ghostMapAuth γd 1 E -∗
      ([∗map] k' ↦ _x ∈ U.delete k, snapEntryInv Oi Sh sd img Rm E k') -∗
      □ (∀ k' : w64, ⌜E !! k' ≠ none⌝ → snapSaved γd k') -∗
      □ (∀ k' : w64, ⌜U !! k' = none⌝ → ⌜E !! k' ≠ none⌝ ∗ Rm k') -∗
      □ Rm k -∗
      Oi -∗ Sh R -∗ osPathS R sd dq j -∗ osCallPerm (callKey R sd) qc -∗
      osNames j (.only [snap.snapDBName k]) (DFrac.own 1) h' -∗
      ([∗map] x ↦ D ∈ S, fileHoldsMDurS x D ∗ □ img k D) -∗
      nameCrash h j (snap.snapDBName k) (entryCrashOk E k S allowAbsent) -∗
      snapDirBodyE Oi Sh sd γd img Rm := by
  iintro Ha HUrest #HE #Hout #Hrmk HOi HSh Hp Hc Hn' HS #Hnc
  icases snapEntryInv_unlink E k h h' j S allowAbsent Rm hcur' hstep $$ Hrmk Hnc with ⟨#Hnc', -, #Hrm'⟩
  iunfold snapDirBodyE
  iexists E, U
  iframe Ha HE Hout
  iapply (BigSepM.bigSepM_delete (Φ := fun k' _ => snapEntryInv Oi Sh sd img Rm E k') hUk).2
  iframe HUrest
  iunfold snapEntryInv
  iexists R, dq, j, qc, h', S, everLinked, true
  iframe HOi HSh Hp Hc Hn' HS Hnc' Hrm'
  ipureintro
  refine ⟨⟨hfits, snapEntrySCard_unlink hcard⟩, ?_, fun _ => rfl⟩
  rw [hcur']; trivial

/-- **D63 `OpenSnapshotBackend` take step on `snapDirBodyE`** (I-S, I-B, D63):
given `snapSaved γd k` AND `Rm k -∗ False` (e.g., `k > applied ≥ floor`, refuting `bornRmLive γf WLb k`),
proves:
1. `k ∈ E` (by `ghostMapAuth` + `snapSaved`),
2. `k ∈ U` (since `U !! k = none` would yield `Rm k`, contradiction!),
3. `allowAbsent = false` (since `allowAbsent = true` would yield `Rm k`, contradiction!),
4. `h.cur !! snapDBName k = some (.file x)` with `S !! x = some D` (via `nameCrash` + `entryCrashOk`
   when `h` is non-empty, or directly from `everLinked = true` — wait: if `h.cur !! b = none` and
   `E !! k ≠ none`, `nameCrash` would allow `none` only if `allowAbsent = true`, contradiction whenever
   `h` has `CrashLeaves` admitting `h.cur !! b`!),
and extracts the full entry resources (`osNames j (.only [snapDBName k]) 1 h`, `fileHoldsMDurS x D`,
`□ img k D`) plus the rest of `snapDirBodyE` (`U.delete k`) ready for `os.Rename(<k>.snap.db, db)`
and `snapDirBodyE_drop_U`! -/
theorem snapDirBodyE_take (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (k : w64)
    (hcohAll : ∀ (j : Ino) (h : NamesH),
      osNames (GF := GF) j (.only [snap.snapDBName k]) (DFrac.own 1) h ⊢
        osNames j (.only [snap.snapDBName k]) (DFrac.own 1) h ∗ ⌜HistCoh h j (.only [snap.snapDBName k])⌝) :
    ⊢ snapDirBodyE Oi Sh sd γd img Rm -∗
      snapSaved γd k -∗ (Rm k -∗ False) -∗
      ∃ (E U : GMap w64 Unit) (R : Roots) (dq : DFrac) (j x : Ino) (qc : Qp) (h : NamesH)
          (S : GMap Ino Data) (D : Data),
        ⌜E !! k ≠ none ∧ U !! k = some () ∧ PathFits (snap.snapDBPath sd k) ∧
          snapEntrySCard S true false ∧
          h.cur !! snap.snapDBName k = some (.file x) ∧ S !! x = some D⌝ ∗
        ghostMapAuth γd 1 E ∗
        ([∗map] k' ↦ _x ∈ U.delete k, snapEntryInv Oi Sh sd img Rm E k') ∗
        □ (∀ k' : w64, ⌜E !! k' ≠ none⌝ → snapSaved γd k') ∗
        □ (∀ k' : w64, ⌜U !! k' = none⌝ → ⌜E !! k' ≠ none⌝ ∗ Rm k') ∗
        Oi ∗ Sh R ∗ osPathS R sd dq j ∗ osCallPerm (callKey R sd) qc ∗
        osNames j (.only [snap.snapDBName k]) (DFrac.own 1) h ∗
        fileHoldsMDurS x D ∗ □ img k D ∗
        ([∗map] x' ↦ D' ∈ S.delete x, fileHoldsMDurS x' D' ∗ □ img k D') ∗
        nameCrash h j (snap.snapDBName k) (entryCrashOk E k S false) ∗
        nameCrash h j (snap.snapDBName k) (backend.durNamed x) := by
  iintro Hb #Hsav HnoRm
  iunfold snapDirBodyE at Hb
  icases Hb with ⟨%E, %U, Ha, HU, #HE, #Hout⟩
  iunfold snapSaved at Hsav
  ihave %hEk := ghost_map_lookup $$ Ha Hsav
  have hEkNe : E !! k ≠ none := by rw [hEk]; simp
  cases hUk : U !! k with
  | none =>
    icases Hout $$ %k %hUk with ⟨-, Hrmk⟩
    iexfalso; iapply HnoRm $$ Hrmk
  | some u =>
    cases u
    icases (BigSepM.bigSepM_delete (Φ := fun k' _ => snapEntryInv Oi Sh sd img Rm E k') hUk).1 $$ HU
      with ⟨Hent, HUrest⟩
    iunfold snapEntryInv at Hent
    icases Hent with ⟨%R, %dq, %j, %qc, %h, %S, %ev, %aa, ⟨%hfits, %hcard⟩, HOi, HSh, Hp, Hc, Hn, HS, %hcur, #Hnc, %hel, #Hrm⟩
    cases aa with
    | true =>
      ihave Hrmk := Hrm $$ %rfl
      iexfalso; iapply HnoRm $$ Hrmk
    | false =>
      icases hcohAll j h $$ Hn with ⟨Hn, %hcoh⟩
      -- Prove `h.cur !! snapDBName k ≠ none`: if it were `none`, `CrashLeaves` (full-crash cut `h.cur`)
      -- gives `entryCrashOk E k S false none`, contradicting `E !! k ≠ none ∧ false = false`!
      cases hc : h.cur !! snap.snapDBName k with
      | none =>
        iunfold nameCrash at Hnc
        icases Hnc with ⟨%n, -, %hcl⟩
        have hok : entryCrashOk E k S false (h.cur !! snap.snapDBName k) := by
          have h1 := hcl (fun _ => True) (fun _ _ _ => trivial)
          rw [hcoh.2 (fun _ => True) (fun _ _ => trivial) (snap.snapDBName k) (by simp [NameSet.Mem])] at h1
          exact h1
        rw [hc] at hok
        rcases hok with ⟨_, hbad, _⟩ | ⟨-, hEbad | hfab⟩
        · cases hbad
        · exact absurd hEbad hEkNe
        · cases hfab
      | some v =>
        rw [hc] at hcur
        obtain ⟨hev, x, rfl, hSxne⟩ := hcur
        subst hev
        cases hSx : S !! x with
        | none => exact absurd hSx hSxne
        | some D =>
          icases (BigSepM.bigSepM_delete (Φ := fun x' D' => iprop(fileHoldsMDurS x' D' ∗ □ img k D')) hSx).1 $$ HS
            with ⟨⟨Hfx, #Himg⟩, HSrest⟩
          ihave #Hdur : nameCrash h j (snap.snapDBName k) (backend.durNamed x) $$ []
          · iapply nameCrash_entryCrashOk_durNamed hEkNe hSx (hcard.2 rfl) $$ Hnc
          iexists E, U, R, dq, j, x, qc, h, S, D
          iframe Ha HUrest HE Hout HOi HSh Hp Hc Hn Hfx Himg HSrest Hnc Hdur
          ipureintro
          exact ⟨hEkNe, hUk, hfits, hcard, hc, hSx⟩

end bodyOps

/-! ### Part 3: Uniform crash law for `snapDirKeepE` -/

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Uniform crash law for `snapDirKeepE`** (I-S, I-B):
opens `inv snapDirN (snapDirInvKE ...)`, strips `▷` with `£ 1`, parks `crashed ∗ token γk`, and
crashes `snapDirBodyE osInv osSharedInv` at `L` into settled at-rest `snapDirBodyE emp (rootsIs R)`
at `L'` via `SnapDirEntryDir.snapDirBodyE_crash` (zero `M`/`F` split). -/
theorem snapDirKeepE_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino)
    (tt : Bool) (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (γd : GName)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF)
    (hJ : lookupH R V' sd = some (.dir J))
    (huniq : ∀ j1 b1 j2 b2 n, V'.now.entry j1 b1 = some n → V'.now.entry j2 b2 = some n →
      j1 = j2 ∧ b1 = b2)
    (hDl : ∀ x ∈ Dl, ∀ k : w64, V'.now.entry J (snap.snapDBName k) ≠ some (.file x)) :
    ⊢ £ 1 -∗
      snapDirKeepE (hG := ⟨G, L⟩) sd γd img Rm -∗
      crashed (hC := L.goose_crashGS) -∗
      keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      □ (∀ k D, img k D -∗ img' k D) -∗
      □ (∀ k, Rm k -∗ Rm' k) -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      (∀ U : GMap w64 Unit, [∗map] k ↦ _x ∈ U, slotR (hG := ⟨G, L'⟩) R sd J V' k) ={⊤}=∗
      ∃ (D' : List Ino) (E U : GMap w64 Unit),
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D' ++ Dl) tt V' ∗
        snapDirBodyE (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) sd γd img' Rm' ∗
        ([∗map] k ↦ _x ∈ U,
          (⌜V'.now.entry J (snap.snapDBName k) = none⌝ ∗ (⌜E !! k ≠ none⌝ -∗ Rm' k)) ∨
          (∃ (x : Ino) (D : Data), ⌜V'.now.entry J (snap.snapDBName k) = some (.file x)⌝ ∗
            □ img' k D)) := by
  iintro Hlc Hkeep #Hcr #Hk #HshR #Himg' #HRm' HcrRest Hslots
  iunfold snapDirKeepE at Hkeep
  icases Hkeep with ⟨%γk, #Hinv, Htk⟩
  iinv Hinv with Hbody Hclose
  imod lc_fupd_elim_later $$ Hlc Hbody with Hbody
  iunfold snapDirInvKE at Hbody
  icases Hbody with (Hbody | ⟨-, Htk2⟩)
  · imod Hclose $$ [Htk] with -
    · inext; iunfold snapDirInvKE; iright; iframe Hcr Htk
    iapply snapDirBodyE_crash Q L L' Dl tt V' hV R J sd γd img img' Rm Rm' hJ huniq hDl
      (osInv (L := L)) (osSharedInv (L := L)) $$ Hk HshR [] Himg' HRm' HcrRest Hbody Hslots
    iunfold shEq
    iintro !> %R0 %Dl0 #Hsh0 Hcr0
    iapply crashRest_roots Q L L' Dl0 tt V' R R0 ⊤ CoPset.subseteq_top $$ HshR Hsh0 Hcr0
  · iexfalso
    iapply token_exclusive $$ Htk Htk2

end crash

end snapEntry
end EtcdGrove
end Perennial
