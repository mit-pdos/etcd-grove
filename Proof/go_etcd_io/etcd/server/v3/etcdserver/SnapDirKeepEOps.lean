/- Lean-first (no Rocq counterpart).

**Live invariant-level D63 (`OpenSnapshotBackend`) and D64 (`SaveDBFrom` / `ReleaseSnapDBs`) operations over
`snapDirKeepE` / `snapDirInvHE`** (I-S, I-B, D63, D64, D80; v6 snapshot track, #92 7656277224, 7658242303).

Side module (0 existing specs edited, 0 TCB rows moved):
1. **D63 `OpenSnapshotBackend` rollback and post-rename drop (`snapDirBodyE_putBack`, `snapDirBodyE_drop_taken`)**:
   - `snapDirBodyE_putBack`: returns an untouched taken entry (`snapDirBodyE_take`) on `os.Rename` error.
   - `snapDirBodyE_drop_taken`: closes `snapDirBodyE` at `U.delete k` after `os.Rename(<k>.snap.db, db)` + `syncDir`
     succeeds (given `Rm k`, from `bornFloor_renDone`).
2. **Mask-generic live invariant opener (`snapDirInvHE_withBody`)**:
   - Opens `inv snapDirN (snapDirInvKE ...)` under `notCrashed` + `£ 1`, refutes the crashed disjunct, and runs an
     arbitrary body update over `snapDirBodyE osInv osSharedInv`.
3. **D64 `SaveDBFrom` `fsyncDir(sd)` invariant step (`snapDirInvHE_fsync_saved`)**:
   - Wraps `SnapDirEntryDir.snapDirBodyE_fsyncDir_saved` inside `snapDirInvHE`: unconditionally mints `snapSaved γd k`
     (keeping `Snapshotter.SaveDBFrom.spec:96` verbatim with 0 TCB moves) even when racing `ReleaseSnapDBs` unlinked
     `<k>.snap.db` before `fsyncDir(sd)`.
4. **D64 `ReleaseSnapDBs` released-key ghost-map batch insertion (`ghostMapAuth_insert_below`) and `j = W64 0` seam
   (`rmRunB0`, `rmRunB0_below_release`, `rmRunB0_pos`)**:
   - `ghostMapAuth_insert_below`: in one `|==>` step, inserts all `w64` keys `< n` into the `.run` arm's released-key
     map `ghostMapAuth γrm 1 relSet` (preserving disjointness from `daRelease d (uint.nat n)`'s `snaps`) and mints
     `□ ∀ j : w64, ⌜uint.Z j < uint.Z n⌝ -∗ ghostMapElem γrm j DFrac.discard ()`.
   - `rmRunB0_below_release`: discharges `Snapshotter.ReleaseSnapDBs.spec:75`'s exact precondition
     `□ ∀ j : w64, ⌜uint.Z j < uint.Z md.Index'⌝ -∗ rmRunB0 γf γrm WLb j` (including `j = W64 0`), while `rmRunB0_pos`
     recovers the full positive `bornRmLive` fact for every positive snapshot index `0 < uint.nat k`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirKeepE

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace snapEntry

open Iris Iris.BI Iris.ProofMode Fs backend snapCrash

/-! ### Part 1: D63 `OpenSnapshotBackend` rollback and post-rename drop on `snapDirBodyE` -/

section d63
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- **D63 `OpenSnapshotBackend` rollback (`snapDirBodyE_putBack`)** (I-S, D63):
returns an untouched taken `<k>.snap.db` entry (from `snapDirBodyE_take`) back into `snapDirBodyE`
when `os.Rename` returns an error without moving `<k>.snap.db`. -/
theorem snapDirBodyE_putBack (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E U : GMap w64 Unit) (k : w64)
    (R : Roots) (dq : DFrac) (j x : Ino) (qc : Qp) (h : NamesH) (S : GMap Ino Data) (D : Data)
    (hUk : U !! k = some ())
    (hfits : PathFits (snap.snapDBPath sd k))
    (hcard : snapEntrySCard S true false)
    (hcur : h.cur !! snap.snapDBName k = some (.file x))
    (hSx : S !! x = some D) :
    ⊢ ghostMapAuth γd 1 E -∗
      ([∗map] k' ↦ _x ∈ U.delete k, snapEntryInv Oi Sh sd img Rm E k') -∗
      □ (∀ k' : w64, ⌜E !! k' ≠ none⌝ → snapSaved γd k') -∗
      □ (∀ k' : w64, ⌜U !! k' = none⌝ → ⌜E !! k' ≠ none⌝ ∗ Rm k') -∗
      Oi -∗ Sh R -∗ osPathS R sd dq j -∗ osCallPerm (callKey R sd) qc -∗
      osNames j (.only [snap.snapDBName k]) (DFrac.own 1) h -∗
      fileHoldsMDurS x D -∗ □ img k D -∗
      ([∗map] x' ↦ D' ∈ S.delete x, fileHoldsMDurS x' D' ∗ □ img k D') -∗
      nameCrash h j (snap.snapDBName k) (entryCrashOk E k S false) -∗
      snapDirBodyE Oi Sh sd γd img Rm := by
  iintro Ha HUrest #HE #Hout HOi HSh Hp Hc Hn Hfx #Himg HSrest #Hnc
  ihave HS : ([∗map] x' ↦ D' ∈ S, fileHoldsMDurS x' D' ∗ □ img k D') $$ [Hfx HSrest]
  · iapply (BigSepM.bigSepM_delete (Φ := fun x' D' => iprop(fileHoldsMDurS x' D' ∗ □ img k D')) hSx).2
    iframe Hfx Himg HSrest
  ihave Hent : snapEntryInv Oi Sh sd img Rm E k $$ [HOi HSh Hp Hc Hn HS]
  · iunfold snapEntryInv
    iexists R, dq, j, qc, h, S, true, false
    iframe HOi HSh Hp Hc Hn HS Hnc
    isplitr; · ipureintro; exact ⟨hfits, hcard⟩
    isplitr
    · ipureintro
      rw [hcur]
      exact ⟨rfl, x, rfl, by rw [hSx]; simp⟩
    isplitr
    · ipureintro; intro ⟨_, hnone⟩; rw [hcur] at hnone; cases hnone
    · iintro !> %hbad; cases hbad
  iunfold snapDirBodyE
  iexists E, U
  iframe Ha HE Hout
  iapply (BigSepM.bigSepM_delete (Φ := fun k' _ => snapEntryInv Oi Sh sd img Rm E k') hUk).2
  iframe Hent HUrest

/-- **D63 `OpenSnapshotBackend` post-rename drop (`snapDirBodyE_drop_taken`)** (I-S, D63):
after `os.Rename(<k>.snap.db, db)` + `syncDir` succeeds (`E !! k ≠ none` and `Rm k` holds via `bornFloor_renDone`),
closes `snapDirBodyE` at `U.delete k` (dropping slot `k` permanently from `U`). -/
theorem snapDirBodyE_drop_taken (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E U : GMap w64 Unit) (k : w64)
    (hEk : E !! k ≠ none) :
    ⊢ ghostMapAuth γd 1 E -∗
      ([∗map] k' ↦ _x ∈ U.delete k, snapEntryInv Oi Sh sd img Rm E k') -∗
      □ (∀ k' : w64, ⌜E !! k' ≠ none⌝ → snapSaved γd k') -∗
      □ (∀ k' : w64, ⌜U !! k' = none⌝ → ⌜E !! k' ≠ none⌝ ∗ Rm k') -∗
      □ Rm k -∗
      snapDirBodyE Oi Sh sd γd img Rm := by
  iintro Ha HUrest #HE #Hout #Hrmk
  iunfold snapDirBodyE
  iexists E, U.delete k
  iframe Ha HUrest HE
  iintro !> %k' %hdel
  by_cases heq : k' = k
  · subst heq
    iframe Hrmk
    ipureintro; exact hEk
  · have hUk' : U !! k' = none := by
      have hne : k ≠ k' := fun h => heq h.symm
      rwa [GMap.lookup_delete_ne U hne] at hdel
    iapply Hout $$ %k' %hUk'

end d63

/-! ### Part 2: Live invariant opener and D64 `fsyncDir(sd)` wrapper on `snapDirInvHE` -/

section liveOps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- **Open `snapDirInvHE` for any body update under `notCrashed` + `£ 1`** (I-S, D63, D64):
eliminates `▷` via `£ 1`, refutes the crashed disjunct via `notCrashed_crashed`, runs the caller's
update `Hupd` on `snapDirBodyE osInv osSharedInv`, and closes `inv snapDirN`. -/
theorem snapDirInvHE_withBody (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) (E : CoPset) (hE : (↑snapDirN : CoPset) ⊆ E) (Q : IProp GF) :
    ⊢ £ 1 -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      snapDirInvHE sd γd img Rm -∗
      (snapDirBodyE osInv osSharedInv sd γd img Rm ={E ∖ ↑snapDirN}=∗
        snapDirBodyE osInv osSharedInv sd γd img Rm ∗ Q) ={E}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q := by
  iintro Hlc Hnc #HinvH Hupd
  iunfold snapDirInvHE at HinvH
  icases HinvH with ⟨%γk, #Hinv⟩
  iinv Hinv with Hbody Hclose
  imod lc_fupd_elim_later $$ Hlc Hbody with Hbody
  iunfold snapDirInvKE at Hbody
  icases Hbody with (Hbody | ⟨#Hcr, -⟩)
  · imod Hupd $$ Hbody with ⟨Hbody', HQ⟩
    imod Hclose $$ [Hbody'] with -
    · inext; iunfold snapDirInvKE; ileft; iexact Hbody'
    imodintro
    iframe Hnc HQ
  · iexfalso
    iapply notCrashed_crashed $$ Hnc Hcr

/-- **Persistent witness that `<k>.snap.db` was linked (`everLinked = true`)** (I-S, D64):
minted by `SaveDBFrom` at `os.Link` (fresh or `EEXIST`) and carried across concurrent goroutines to
`fsyncDir(sd)`, where it proves `snapEntryLinked` holds (so `snapEntryInv_fsyncDir_saved` unconditionally
mints `snapSaved γd k` even if a racing `ReleaseSnapDBs` unlinked `<k>.snap.db` in between). -/
def snapLinked (γlink : GName) (k : w64) : IProp GF :=
  ghostMapElem (GF := GF) γlink k DFrac.discard ()

instance snapLinked_persistent (γlink : GName) (k : w64) : Persistent (snapLinked (GF := GF) γlink k) := by
  unfold snapLinked; infer_instance

/-- **Live snapshot directory body with monotone `everLinked` witness map `γlink`** (I-S, D64):
identical to `snapDirBodyE`, except entries in `Lset` (`ghostMapAuth γlink 1 Lset`) carry `snapEntryLinked`
(`everLinked = true`), enabling `SaveDBFrom`'s two-step `os.Link` → `fsyncDir(sd)` to survive a racing
`ReleaseSnapDBs` unlink while keeping `SaveDBFrom.spec:96` verbatim (0 TCB moves). -/
def snapDirBodyEL (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd γlink : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) : IProp GF :=
  iprop(∃ (E U Lset : GMap w64 Unit),
    ghostMapAuth γd 1 E ∗
    ghostMapAuth γlink 1 Lset ∗
    ([∗map] k ↦ _x ∈ U,
      if (Lset !! k).isSome then snapEntryLinked Oi Sh sd img Rm E k
      else snapEntryInv Oi Sh sd img Rm E k) ∗
    □ (∀ k : w64, ⌜E !! k ≠ none⌝ → snapSaved γd k) ∗
    □ (∀ k : w64, ⌜Lset !! k ≠ none⌝ → snapLinked γlink k) ∗
    □ (∀ k : w64, ⌜U !! k = none⌝ → ⌜E !! k ≠ none⌝ ∗ Rm k))

/-- **Weaken `snapDirBodyEL` to `snapDirBodyE`** (I-S; used directly by the crash law):
forgets `γlink` via `snapEntryLinked_to_inv`. -/
theorem snapDirBodyEL_to_E (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd γlink : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) :
    snapDirBodyEL (GF := GF) Oi Sh sd γd γlink img Rm ⊢ snapDirBodyE Oi Sh sd γd img Rm := by
  iintro H
  iunfold snapDirBodyEL at H
  icases H with ⟨%E, %U, %Lset, Ha, -, HU, #HE, -, #Hout⟩
  iunfold snapDirBodyE
  iexists E, U
  iframe Ha HE Hout
  iapply (BigSepM.bigSepM_mono (Φ := fun k _ =>
      if (Lset !! k).isSome then snapEntryLinked Oi Sh sd img Rm E k else snapEntryInv Oi Sh sd img Rm E k)
    (Ψ := fun k _ => snapEntryInv Oi Sh sd img Rm E k) (fun {k _} _ => by
      cases h : Lset !! k with
      | none => simp
      | some _ => simp; exact snapEntryLinked_to_inv Oi Sh sd img Rm E k)) $$ HU

/-- **Allocate `snapDirBodyEL` from `snapDirBodyE`** (I-S; at initial `Lset = ∅`). -/
theorem snapDirBodyEL_alloc (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) :
    snapDirBodyE (GF := GF) Oi Sh sd γd img Rm ⊢
      |==> ∃ γlink : GName, snapDirBodyEL Oi Sh sd γd γlink img Rm := by
  iintro H
  iunfold snapDirBodyE at H
  icases H with ⟨%E, %U, Ha, HU, #HE, #Hout⟩
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Unit) with ⟨%γlink, HL⟩
  imodintro
  iexists γlink
  iunfold snapDirBodyEL
  iexists E, U, ∅
  iframe Ha HL HE Hout
  isplitl [HU]
  · iapply (BigSepM.bigSepM_mono (Φ := fun k _ => snapEntryInv Oi Sh sd img Rm E k)
      (Ψ := fun k _ => if ((∅ : GMap w64 Unit) !! k).isSome then snapEntryLinked Oi Sh sd img Rm E k
        else snapEntryInv Oi Sh sd img Rm E k) (fun {k _} => by
        simp [GMap.lookup_empty])) $$ HU
  · iintro !> %k %hbad
    exact absurd (GMap.lookup_empty k) hbad

/-- **`snapEntryLinked` is preserved when inserting a distinct key `k ≠ k'` into `E`** (I-S). -/
theorem snapEntryLinked_insert_E_ne (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E : GMap w64 Unit) {k k' : w64}
    (hne : k ≠ k') :
    snapEntryLinked (GF := GF) Oi Sh sd img Rm E k' ⊢
      snapEntryLinked Oi Sh sd img Rm (E.insert k ()) k' := by
  iintro H
  iunfold snapEntryLinked at H
  icases H with ⟨%R, %dq, %j, %qc, %h, %S, %aa, %hfits, HOi, HSh, Hp, Hc, Hn, HS, %hcur, #Hnc, %hel, #Hrm⟩
  iunfold snapEntryLinked
  iexists R, dq, j, qc, h, S, aa
  iframe HOi HSh Hp Hc Hn HS Hrm
  isplitr; · ipureintro; exact hfits
  isplitr; · ipureintro; exact hcur
  isplitr
  · iunfold nameCrash at Hnc
    icases Hnc with ⟨%n, #Hlb, %hcl⟩
    iunfold nameCrash
    iexists n
    iframe Hlb
    ipureintro
    intro K hK
    rcases hcl K hK with h1 | ⟨h2, h3⟩
    · exact .inl h1
    · refine .inr ⟨h2, ?_⟩
      rcases h3 with h3 | h3
      · left; rw [GMap.lookup_insert_eq_iff, ite_eq_right hne]; exact h3
      · exact .inr h3
  · ipureintro; exact hel

/-- **D64 `SaveDBFrom` `fsyncDir(sd)` step over `snapDirBodyEL` preserving `SaveDBFrom.spec:96` verbatim** (I-S, D64, D80):
given `snapLinked γlink k` (minted at Step 1 `os.Link` / `EEXIST`) and `osCommitLb n` past `h.ents`,
unconditionally mints **`snapSaved γd k`** (0 TCB moves) even when a racing `ReleaseSnapDBs` unlinked
`<k>.snap.db` between `os.Link` and `fsyncDir(sd)`, while keeping `snapEntryLinked` at `k`. -/
theorem snapDirBodyEL_fsync_saved (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd γlink : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (k : w64) (n : Nat)
    (hcohAll : ∀ (j : Ino) (h : NamesH),
      osNames (GF := GF) j (.only [snap.snapDBName k]) (DFrac.own 1) h ⊢
        osNames j (.only [snap.snapDBName k]) (DFrac.own 1) h ∗
          ⌜HistCoh h j (.only [snap.snapDBName k]) ∧ ∀ xe ∈ h.ents, xe.1 < n⌝) :
    ⊢ snapDirBodyEL Oi Sh sd γd γlink img Rm -∗
      snapLinked γlink k -∗
      osCommitLb n ={⊤}=∗
      snapDirBodyEL Oi Sh sd γd γlink img Rm ∗ snapSaved γd k := by
  iintro Hb #Hlnk #Hlb
  iunfold snapDirBodyEL at Hb
  icases Hb with ⟨%E, %U, %Lset, Ha, HL, HU, #HE, #HLwit, #Hout⟩
  iunfold snapLinked at Hlnk
  ihave %hLk := ghost_map_lookup $$ HL Hlnk
  cases hUk : U !! k with
  | none =>
    icases Hout $$ %k %hUk with ⟨%hEk, -⟩
    ihave #Hsav := HE $$ %k %hEk
    imodintro
    iframe Hsav
    iunfold snapDirBodyEL
    iexists E, U, Lset
    iframe Ha HL HU HE HLwit Hout
  | some u =>
    cases u
    icases (BigSepM.bigSepM_delete (Φ := fun k' _ =>
        if (Lset !! k').isSome then snapEntryLinked Oi Sh sd img Rm E k' else snapEntryInv Oi Sh sd img Rm E k') hUk).1
      $$ HU with ⟨Hent, HUrest⟩
    rw [hLk]; simp only [Option.isSome_some, ↓reduceIte]
    iunfold snapEntryLinked at Hent
    icases Hent with ⟨%R, %dq, %j, %qc, %h, %S, %aa, %hfits, HOi, HSh, Hp, Hc, Hn, HS, %hcur, #Hnc, %hel, #Hrm⟩
    icases hcohAll j h $$ Hn with ⟨Hn, %hch⟩
    have hcl : CrashLeaves h j (snap.snapDBName k) (· = h.cur !! snap.snapDBName k) n :=
      crashLeaves_of_coh hch.1 (by simp [NameSet.Mem]) hch.2
    -- Update `E` (inserting `k ↦ ()` if absent) and mint `snapSaved γd k`.
    ihave HupdE : |==> ∃ E' : GMap w64 Unit,
        ⌜E' = E ∨ (E !! k = none ∧ E' = E.insert k ())⌝ ∗
        ghostMapAuth γd 1 E' ∗
        □ (∀ i, ⌜E' !! i ≠ none⌝ → snapSaved γd i) ∗
        snapSaved γd k $$ [Ha]
    · by_cases hE : E !! k = none
      · imod ghost_map_insert_persist (GF := GF) (γ := γd) k () hE $$ Ha with ⟨Ha', #Hsk⟩
        imodintro
        iexists (E.insert k ())
        iframe Ha'
        isplitr; · ipureintro; exact .inr ⟨hE, rfl⟩
        isplitr
        · iintro !> %i %hi
          by_cases he : k = i
          · subst he; iunfold snapSaved; iexact Hsk
          · iapply HE $$ %i
            ipureintro
            have hi' : (E.insert k ()).lookup i ≠ none := hi
            rw [GMap.lookup_insert_eq_iff, ite_eq_right he] at hi'; exact hi'
        · iunfold snapSaved; iexact Hsk
      · ihave #Hsk := HE $$ %k %hE
        imodintro
        iexists E
        iframe Ha HE Hsk
        ipureintro; exact .inl rfl
    imod HupdE with ⟨%E', %hE', Ha', #HE', #Hsav⟩
    -- Build the new `nameCrash` at `E'` from `hcl` and `Hlb`.
    ihave #Hnc' : nameCrash h j (snap.snapDBName k) (entryCrashOk E' k S aa) $$ []
    · iunfold nameCrash
      iexists n
      iframe Hlb
      ipureintro
      intro K hK
      have heq := hcl K hK
      rw [heq]
      cases hc : h.cur !! snap.snapDBName k with
      | none => exact .inr ⟨rfl, .inr (hel hc)⟩
      | some v =>
        rw [hc] at hcur
        obtain ⟨x, rfl, hSx⟩ := hcur
        exact .inl ⟨x, rfl, hSx⟩
    imodintro
    iframe Hsav
    iunfold snapDirBodyEL
    iexists E', U, Lset
    iframe Ha' HL HE' HLwit
    isplitl [HUrest HOi HSh Hp Hc Hn HS]
    · iapply (BigSepM.bigSepM_delete (Φ := fun k' _ =>
        if (Lset !! k').isSome then snapEntryLinked Oi Sh sd img Rm E' k' else snapEntryInv Oi Sh sd img Rm E' k') hUk).2
      isplitl [HOi HSh Hp Hc Hn HS]
      · rw [hLk]; simp only [Option.isSome_some, ↓reduceIte]
        iunfold snapEntryLinked
        iexists R, dq, j, qc, h, S, aa
        iframe HOi HSh Hp Hc Hn HS Hnc' Hrm
        ipureintro; exact ⟨hfits, hcur, hel⟩
      · rcases hE' with rfl | ⟨-, rfl⟩
        · iexact HUrest
        · iapply BigSepM.bigSepM_impl
            (Ψ := fun k' _ =>
              if (Lset !! k').isSome then snapEntryLinked Oi Sh sd img Rm (E.insert k ()) k'
              else snapEntryInv Oi Sh sd img Rm (E.insert k ()) k') $$ HUrest []
          iintro !> %k' %_ %hk' Hk'
          have hne : k ≠ k' := by
            intro heq; subst heq
            have hk'' : (U.delete k) !! k = some () := hk'
            rw [GMap.lookup_delete_eq] at hk''; cases hk''
          cases hLk' : Lset !! k' with
          | none =>
            isimp only [hLk', Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at Hk'
            isimp only [hLk', Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            iapply snapEntryInv_insert_E_ne Oi Sh sd img Rm E hne $$ Hk'
          | some _ =>
            isimp only [hLk', Option.isSome_some, ↓reduceIte] at Hk'
            isimp only [hLk', Option.isSome_some, ↓reduceIte]
            iapply snapEntryLinked_insert_E_ne Oi Sh sd img Rm E hne $$ Hk'
    · iintro !> %k' %hUk'
      icases Hout $$ %k' %hUk' with ⟨%hEk', Hrk'⟩
      iframe Hrk'
      ipureintro
      rcases hE' with rfl | ⟨-, rfl⟩
      · exact hEk'
      · by_cases hkk' : k = k'
        · subst hkk'; simp [GMap.lookup_insert_eq_iff]
        · rw [GMap.lookup_insert_eq_iff, ite_eq_right hkk']; exact hEk'

end liveOps

/-! ### Part 3: D64 `ReleaseSnapDBs` released-key batch insert and `j = W64 0` seam (`rmRunB0`) -/

section releaseOps
variable [GooseExts] {GF : BundledGFunctors} [AllG GF]

/-- **Batch-insert all `w64` keys `< m` into a monotone `ghostMapAuth γrm 1 relSet`** (I-S, D64):
inductive helper for `ghostMapAuth_insert_below`. -/
private theorem ghostMapAuth_insert_below_nat (γrm : GName) (m : Nat) (hm : m ≤ 2 ^ 64) :
    ∀ (relSet : GMap w64 Unit),
      ghostMapAuth (GF := GF) γrm 1 relSet ∗
        □ (∀ k : w64, ⌜relSet !! k ≠ none⌝ → ghostMapElem (GF := GF) γrm k DFrac.discard ()) ⊢ |==>
      ∃ relSet' : GMap w64 Unit,
        ghostMapAuth (GF := GF) γrm 1 relSet' ∗
        □ (∀ k : w64, ⌜relSet' !! k ≠ none⌝ → ghostMapElem (GF := GF) γrm k DFrac.discard ()) ∗
        ⌜∀ k : w64, relSet' !! k ≠ none ↔ relSet !! k ≠ none ∨ uint.nat k < m⌝ := by
  induction m with
  | zero =>
    intro relSet
    iintro ⟨Ha, #He⟩
    imodintro
    iexists relSet
    iframe Ha He
    ipureintro
    intro k; simp
  | succ m IH =>
    intro relSet
    iintro ⟨Ha, #He⟩
    imod IH (Nat.le_of_succ_le hm) relSet $$ [Ha] with ⟨%rel1, Ha, #He1, %hdom1⟩
    · iframe Ha He
    let km : w64 := BitVec.ofNat 64 m
    have hkm : uint.nat km = m := Nat.mod_eq_of_lt hm
    cases hlk : rel1 !! km with
    | some u =>
      cases u
      imodintro
      iexists rel1
      iframe Ha He1
      ipureintro
      intro k
      rw [hdom1 k]
      constructor
      · intro h
        rcases h with h | h
        · exact .inl h
        · exact .inr (Nat.lt_succ_of_lt h)
      · intro h
        rcases h with h | h
        · exact .inl h
        · by_cases hlt : uint.nat k < m
          · exact .inr hlt
          · have heq : uint.nat k = m := by omega
            have ek : k = km := BitVec.eq_of_toNat_eq (heq.trans hkm.symm)
            subst ek
            have : rel1 !! km ≠ none := by rw [hlk]; simp
            exact (hdom1 km).1 this
    | none =>
      imod ghost_map_insert_persist (GF := GF) (γ := γrm) km () hlk $$ Ha with ⟨Ha, #Hkm⟩
      imodintro
      iexists rel1.insert km ()
      iframe Ha
      isplitr
      · iintro !> %k %hins
        by_cases ek : km = k
        · subst ek; iexact Hkm
        · have h1 : rel1 !! k ≠ none := by
            have hins' : (rel1.insert km ()).lookup k ≠ none := hins
            rw [GMap.lookup_insert_eq_iff, ite_eq_right ek] at hins'
            exact hins'
          iapply He1 $$ %k %h1
      · ipureintro
        intro k
        by_cases ek : km = k
        · subst ek
          rw [GMap.lookup_insert]
          constructor
          · intro _; exact .inr (by rw [hkm]; exact Nat.lt_succ_self m)
          · intro _; simp
        · change (rel1.insert km ()).lookup k ≠ none ↔ _
          rw [GMap.lookup_insert_eq_iff, ite_eq_right ek]
          change rel1 !! k ≠ none ↔ _
          rw [hdom1 k]
          have hne : uint.nat k ≠ m := fun h => ek (BitVec.eq_of_toNat_eq (hkm.trans h.symm))
          constructor
          · intro h; exact Or.elim h .inl (fun hlt => .inr (Nat.lt_succ_of_lt hlt))
          · intro h; exact Or.elim h .inl (fun hlt => .inr (by omega))

/-- **D64 `ReleaseSnapDBs` released-key batch update (`ghostMapAuth_insert_below`)** (I-S, D64):
after `daRelease (uint.nat n) d` deletes all `j < uint.nat n` from `d.snaps`, updates the `.run` arm's
released-key map `ghostMapAuth γrm 1 relSet` in ONE `|==>` step to insert every `k < n`, preserving
`∀ k, d'.snaps !! uint.nat k ≠ none → relSet' !! k = none` and minting
`□ ∀ k : w64, ⌜uint.Z k < uint.Z n⌝ -∗ ghostMapElem γrm k DFrac.discard ()`. -/
theorem ghostMapAuth_insert_below (γrm : GName) (n : w64) (relSet : GMap w64 Unit) :
    ghostMapAuth (GF := GF) γrm 1 relSet ∗
      □ (∀ k : w64, ⌜relSet !! k ≠ none⌝ → ghostMapElem (GF := GF) γrm k DFrac.discard ()) ⊢ |==>
    ∃ relSet' : GMap w64 Unit,
      ghostMapAuth (GF := GF) γrm 1 relSet' ∗
      □ (∀ k : w64, ⌜relSet' !! k ≠ none⌝ → ghostMapElem (GF := GF) γrm k DFrac.discard ()) ∗
      ⌜∀ k : w64, relSet' !! k ≠ none ↔ relSet !! k ≠ none ∨ uint.nat k < uint.nat n⌝ ∗
      □ (∀ k : w64, ⌜uint.Z k < uint.Z n⌝ -∗ ghostMapElem (GF := GF) γrm k DFrac.discard ()) := by
  iintro ⟨Ha, #He⟩
  have hm : uint.nat n ≤ 2 ^ 64 := by word
  imod ghostMapAuth_insert_below_nat γrm (uint.nat n) hm relSet $$ [Ha] with ⟨%relSet', Ha, #He', %hdom⟩
  · iframe Ha He
  imodintro
  iexists relSet'
  iframe Ha He'
  isplitr; · ipureintro; exact hdom
  iintro !> %k %hlt
  have hltN : uint.nat k < uint.nat n := by word
  have hin : relSet' !! k ≠ none := (hdom k).2 (.inr hltN)
  iapply He' $$ %k %hin

/-- **D64 `ReleaseSnapDBs` removal predicate including the `k = W64 0` boundary** (I-S, D64):
matches `Snapshotter.ReleaseSnapDBs.spec:75` (`∀ j : w64, uint.Z j < uint.Z md.Index' -∗ Rm j`,
which includes `j = W64 0` whenever `md.Index' > 0`), while `rmRunB0_pos` recovers the strict positive
`WLb (uint.nat k) ∗ 0 < uint.nat k ∗ monoNatLbOwn γf (uint.nat k)` for every real snapshot index `0 < uint.nat k`. -/
def rmRunB0 (γf γrm : GName) (WLb : Nat → IProp GF) (k : w64) : IProp GF :=
  iprop((⌜uint.nat k = 0⌝ ∨ (□ WLb (uint.nat k) ∗ ⌜0 < uint.nat k⌝ ∗ monoNatLbOwn (GF := GF) γf (uint.nat k))) ∗
    ghostMapElem (GF := GF) γrm k DFrac.discard ())

instance rmRunB0_persistent (γf γrm : GName) (WLb : Nat → IProp GF) (k : w64) :
    Persistent (rmRunB0 (GF := GF) γf γrm WLb k) := by
  unfold rmRunB0; infer_instance

instance rmRunB0_timeless (γf γrm : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (k : w64) :
    Timeless (rmRunB0 (GF := GF) γf γrm WLb k) := by
  unfold rmRunB0; infer_instance

/-- **Discharge `Snapshotter.ReleaseSnapDBs.spec:75` for `rmRunB0`** (I-S, D64):
given the WAL commit lower bound `WLb` below `n`, the floor lower bound `monoNatLbOwn γf (uint.nat n)`,
and the released-key witnesses below `n` (from `ghostMapAuth_insert_below`), proves
`□ ∀ j : w64, ⌜uint.Z j < uint.Z n⌝ -∗ rmRunB0 γf γrm WLb j` (including `j = W64 0`). -/
theorem rmRunB0_below_release (γf γrm : GName) (WLb : Nat → IProp GF) (n : w64) :
    (□ ∀ j : Nat, ⌜0 < j ∧ j < uint.nat n⌝ → WLb j) ∗
      monoNatLbOwn (GF := GF) γf (uint.nat n) ∗
      □ (∀ j : w64, ⌜uint.Z j < uint.Z n⌝ -∗ ghostMapElem (GF := GF) γrm j DFrac.discard ()) ⊢
      □ (∀ j : w64, ⌜uint.Z j < uint.Z n⌝ -∗ rmRunB0 (GF := GF) γf γrm WLb j) := by
  iintro ⟨#Hwl, #Hfl, #Hrel⟩ !> %j %hlt
  have hltN : uint.nat j < uint.nat n := by word
  ihave #Hrj := Hrel $$ %j %hlt
  iunfold rmRunB0
  iframe Hrj
  by_cases h0 : uint.nat j = 0
  · ileft; ipureintro; exact h0
  · iright
    have hpos : 0 < uint.nat j := by omega
    have hjn : 0 < uint.nat j ∧ uint.nat j < uint.nat n := ⟨hpos, hltN⟩
    ihave #Hwj := Hwl $$ %(uint.nat j) %hjn
    isplitr
    · iintro !>; iexact Hwj
    isplitr; · ipureintro; exact hpos
    iapply monoNatLbOwn_le (uint.nat j) (Nat.le_of_lt hltN) $$ Hfl

/-- **For every positive snapshot index `0 < uint.nat k`, `rmRunB0` gives the full live removal law** (I-S, D64). -/
theorem rmRunB0_pos (γf γrm : GName) (WLb : Nat → IProp GF) (k : w64) (hpos : 0 < uint.nat k) :
    rmRunB0 (GF := GF) γf γrm WLb k ⊢
      □ WLb (uint.nat k) ∗ ⌜0 < uint.nat k⌝ ∗ monoNatLbOwn (GF := GF) γf (uint.nat k) ∗
        ghostMapElem (GF := GF) γrm k DFrac.discard () := by
  iintro H
  iunfold rmRunB0 at H
  icases H with ⟨(%h0 | ⟨#Hwl, %hpos', #Hlb⟩), #Hrk⟩
  · exact absurd h0 (by omega)
  · iframe Hwl Hlb Hrk
    ipureintro; exact hpos'

end releaseOps

end snapEntry
end EtcdGrove
end Perennial
