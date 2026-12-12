/-
**Invariant-first directory-level snapshot directory over `snapEntryInv`** (I-S, I-B; v6 snapshot
track, #92 7656277224, 7656423597, 7658242303). Lean-first side module (no existing spec edited).

Lifts `SnapDirEntry.snapEntryInv` across the whole snapshot directory:
* `snapDirBodyE Oi Sh sd γd img Rm`: ONE uniform body over a domain map `U : GMap w64 Unit` and
  monotone historical durability map `E : GMap w64 Unit`, replacing the 3-way `M`/`F` +
  `durNamed`/`pendNamed`/`freeG` split of `SnapDirRaw.bodyG` and `api/rafthttp/Net.snapDirBody`.
  Every index `k ∈ U` holds `snapEntryInv Oi Sh sd img Rm E k`; any index `k ∉ U` (e.g. permanently
  taken for rename or embedded from an old `bodyG` that dropped `osNames` on `E \ M`) satisfies
  `E !! k ≠ none ∧ Rm k`.
* `snapDirRawE`: raw at-rest form (`dirR ∗ snapTouchOwn ∗ snapDirBodyE emp (rootsIs R)`), timeless
  (`snapDirRawE_timeless`).
* `bodyG_to_snapDirBodyE` and `snapDirRaw_to_snapDirRawE`: unconditional embeddings from the
  existing `bodyG` / `snapDirRaw`.
* Directory-level operations:
  - `snapDirBodyE_mono`: monotone in `img` and `Rm`.
  - `snapDirBodyE_fsyncDir_sd`: directory-level `fsyncDir(sd)` for `SaveDBFrom`, returning
    `snapSaved γd k ∨ Rm k` (specializing to `srvSnapSd γd γf k` via `snapDirBodyE_fsyncDir_srvSnapSd`),
    inserting `k` into `E` ONLY when `h.cur !! b = some (.file x)` and returning D80 `□ img k D_win`.
  - `snapDirBodyE_take_absent`: permanently removing `k ∈ E` from `U` under `Rm k`.
  - `loopE` and `snapDirBodyE_crash`: ONE uniform crash lemma over any `l : List w64`, producing the
    new generation's `snapDirBodyE iprop(emp) (rootsIs R)` with every surviving file certified and
    every missing file at `k ∈ E` covered by `Rm' k`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirEntry

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace snapEntry

open Iris Iris.BI Iris.ProofMode Fs backend snapCrash

/-! ### Directory-level uniform body and raw at-rest form -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- **One uniform snapshot directory body over `snapEntryInv`** (I-S, I-B): replaces `bodyG` /
`snapDirBody` without any `M`/`F` or `durNamed`/`pendNamed`/`freeG` split.
* `E : GMap w64 Unit` is the monotone historical durability set (`snapSaved γd k`).
* `U : GMap w64 Unit` is the set of indices whose `osNames` claim is held here in `snapEntryInv`.
* Any index outside `U` (taken for rename or previously dropped on `E \ M`) carries `E !! k ≠ none ∧ Rm k`. -/
def snapDirBodyE (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) : IProp GF :=
  iprop(∃ (E U : GMap w64 Unit),
    ghostMapAuth γd 1 E ∗
    ([∗map] k ↦ _x ∈ U, snapEntryInv Oi Sh sd img Rm E k) ∗
    □ (∀ k : w64, ⌜E !! k ≠ none⌝ → snapSaved γd k) ∗
    □ (∀ k : w64, ⌜U !! k = none⌝ → ⌜E !! k ≠ none⌝ ∗ Rm k))

/-- **The raw at-rest snapshot directory over `snapDirBodyE`** (I-S, I-B): timeless when `img` and
`Rm` are (`snapDirRawE_timeless`). -/
def snapDirRawE (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) : IProp GF :=
  iprop(∃ (J : Ino) (h : NamesH), dirR R sd J h ∗ snapTouchOwn h ∗
    snapDirBodyE iprop(emp) (rootsIs R) sd γd img Rm)

/-- **Timelessness of `snapDirBodyE` at rest** (I-S). -/
instance snapDirBodyE_raw_timeless (R : Roots) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF)
    [hi : ∀ i D, Timeless (img i D)] [hr : ∀ i, Timeless (Rm i)] :
    Timeless (snapDirBodyE (GF := GF) iprop(emp) (rootsIs R) sd γd img Rm) := by
  haveI : ∀ E k, Timeless (snapEntryInv (GF := GF) iprop(emp) (rootsIs R) sd img Rm E k) :=
    fun E k => snapEntryInv_raw_timeless R sd img Rm E k
  haveI : ∀ (E U : GMap w64 Unit),
      Timeless iprop([∗map] k ↦ _x ∈ U, snapEntryInv (GF := GF) iprop(emp) (rootsIs R) sd img Rm E k) :=
    fun _ _ => BigSepM.bigSepM_timeless fun {_} {_} _ => inferInstance
  haveI : ∀ k, Timeless (snapSaved (GF := GF) γd k) := fun _ => by unfold snapSaved; infer_instance
  haveI : ∀ (E U : GMap w64 Unit),
      Timeless iprop(ghostMapAuth (GF := GF) γd 1 E ∗
        ([∗map] k ↦ _x ∈ U, snapEntryInv (GF := GF) iprop(emp) (rootsIs R) sd img Rm E k) ∗
        □ (∀ k : w64, ⌜E !! k ≠ none⌝ → snapSaved γd k) ∗
        □ (∀ k : w64, ⌜U !! k = none⌝ → ⌜E !! k ≠ none⌝ ∗ Rm k)) := by
    intro E U
    infer_instance
  unfold snapDirBodyE
  infer_instance

/-- **Timelessness of `snapDirRawE`** (I-S). -/
instance snapDirRawE_timeless (R : Roots) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF)
    [hi : ∀ i D, Timeless (img i D)] [hr : ∀ i, Timeless (Rm i)] :
    Timeless (snapDirRawE (GF := GF) R sd γd img Rm) := by
  haveI : ∀ j cs dq j', Timeless (osSpine (GF := GF) j cs dq j') := osSpine_timelessR
  haveI : ∀ R0 p dq j, Timeless (osPathS (GF := GF) R0 p dq j) := fun R0 p dq j => by
    unfold osPathS; infer_instance
  haveI : ∀ h, Timeless (snapTouchOwn (GF := GF) h) := snapTouchOwn_timeless
  haveI : ∀ J h, Timeless (dirR (GF := GF) R sd J h) := fun J h => by
    unfold dirR; infer_instance
  unfold snapDirRawE
  infer_instance

/-! ### Monotonicity and unconditional embedding from `bodyG` / `snapDirRaw` -/

/-- **Monotonicity of `snapDirBodyE`** (I-S) in `img` and `Rm`. -/
theorem snapDirBodyE_mono (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd : GName)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF) :
    ⊢ □ (∀ k D, img k D -∗ img' k D) -∗ □ (∀ k, Rm k -∗ Rm' k) -∗
      snapDirBodyE Oi Sh sd γd img Rm -∗ snapDirBodyE Oi Sh sd γd img' Rm' := by
  iintro #Himg #HRm Hb
  iunfold snapDirBodyE at Hb
  icases Hb with ⟨%E, %U, Ha, HU, #HE, #Hout⟩
  iunfold snapDirBodyE
  iexists E, U
  iframe Ha HE
  isplitl [HU]
  · iapply BigSepM.bigSepM_impl
      (Ψ := fun k _ => snapEntryInv Oi Sh sd img' Rm' E k) $$ HU []
    iintro !> %k %_ %_ Hent
    iapply snapEntryInv_mono $$ Himg HRm Hent
  · iintro !> %k %hu
    icases Hout $$ %k %hu with ⟨%hE, Hrk⟩
    isplitr; · ipureintro; exact hE
    iapply HRm $$ Hrk

/-- **Unconditional embedding from `SnapDirRaw.bodyG` into `snapDirBodyE`** (I-S): merges `M` and `F`
into one uniform map `U` of `snapEntryInv`, covering `E \ M` via `□ (E !! k ≠ none ∧ M !! k = none → Rm k)`. -/
theorem bodyG_to_snapDirBodyE (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) :
    bodyG (GF := GF) Oi Sh sd γd img Rm ⊢ snapDirBodyE Oi Sh sd γd img Rm := by
  unfold bodyG snapDirBodyE
  iintro ⟨%M, %E, %F, Ha, %hMF, HM, HF, #HE, #HRm⟩
  -- Build `U` as the disjoint union of `M`'s keys and `F`'s keys.
  have hdisj : ∀ k, M !! k ≠ none → F !! k = none := by
    intro k hM
    cases hF : F !! k with
    | none => rfl
    | some _ => exact absurd ((hMF k).1 (by simp [hF])).2 hM
  let MU : GMap w64 Unit := GMap.fmap (fun _ => ()) M
  have hMU_F : ∀ k, MU !! k = none ∨ F !! k = none := by
    intro k
    cases hM : M !! k with
    | none => left; show (GMap.fmap (fun _ => ()) M) !! k = none; rw [GMap.lookup_fmap, hM]; rfl
    | some D => right; exact hdisj k (by simp [hM])
  -- Convert `M` entries to `snapEntryInv` over `MU` and `F` entries to `snapEntryInv` over `F`, then union.
  ihave HMU : iprop([∗map] k ↦ _x ∈ MU, snapEntryInv Oi Sh sd img Rm E k) $$ [HM]
  · have hfm : ∀ M0 : GMap w64 Data,
        ([∗map] k ↦ D ∈ M0, fileOldG (GF := GF) Oi Sh sd img E k D) ⊢
          [∗map] k ↦ _x ∈ GMap.fmap (fun _ => ()) M0, snapEntryInv Oi Sh sd img Rm E k := by
      refine GMap.map_ind (P := fun M0 =>
        ([∗map] k ↦ D ∈ M0, fileOldG (GF := GF) Oi Sh sd img E k D) ⊢
          [∗map] k ↦ _x ∈ GMap.fmap (fun _ => ()) M0, snapEntryInv Oi Sh sd img Rm E k) ?_ ?_
      · iintro -
        have he : GMap.fmap (fun _ : Data => ()) (∅ : GMap w64 Data) = ∅ := by
          apply GMap.ext; intro k; rw [GMap.lookup_fmap]; rfl
        rw [he]; iapply BigSepM.bigSepM_empty.2; iempintro
      · intro k D M0 hk IH
        iintro HM0
        icases (BigSepM.bigSepM_insert (Φ := fun k D => fileOldG (GF := GF) Oi Sh sd img E k D) hk).1 $$ HM0
          with ⟨Hf, HM0⟩
        have hfins : GMap.fmap (fun _ : Data => ()) (<[k := D]> M0) =
            <[k := ()]> (GMap.fmap (fun _ : Data => ()) M0) := by
          apply GMap.ext; intro k'
          rw [GMap.lookup_fmap]
          by_cases hkk' : k' = k
          · subst hkk'; simp [GMap.lookup_insert_eq_iff]
          · simp [GMap.lookup_insert_eq_iff, ite_eq_right (Ne.symm hkk'), GMap.lookup_fmap]
        have hfk : (GMap.fmap (fun _ : Data => ()) M0) !! k = none := by
          rw [GMap.lookup_fmap, hk]; rfl
        rw [hfins]
        iapply (BigSepM.bigSepM_insert (Φ := fun k _ => snapEntryInv (GF := GF) Oi Sh sd img Rm E k) hfk).2
        isplitl [Hf]
        · iapply snapEntryInv_of_fileOldG $$ Hf
        · iapply IH $$ HM0
    iapply hfm M $$ HM
  ihave HF' : iprop([∗map] k ↦ _x ∈ F, snapEntryInv Oi Sh sd img Rm E k) $$ [HF]
  · iapply BigSepM.bigSepM_impl
      (Ψ := fun k _ => snapEntryInv Oi Sh sd img Rm E k) $$ HF []
    iintro !> %k %_ %hFk Hfr
    have hFk' : F !! k ≠ none := by
      have : F !! k = some () := hFk
      rw [this]; simp
    iapply snapEntryInv_of_freeG $$ Hfr []
    iintro !> %hEk
    exact absurd ((hMF k).1 hFk').1 hEk
  iexists E, (MU ∪ F)
  iframe Ha HE
  isplitl [HMU HF']
  · have hun : ∀ (m1 m2 : GMap w64 Unit) (Φ : w64 → Unit → IProp GF),
        (∀ k, m1 !! k = none ∨ m2 !! k = none) →
        ([∗map] k ↦ v ∈ m1, Φ k v) ∗ ([∗map] k ↦ v ∈ m2, Φ k v) ⊢
          [∗map] k ↦ v ∈ m1 ∪ m2, Φ k v := by
      intro m1 m2 Φ
      refine GMap.map_ind (P := fun m1 => (∀ k, m1 !! k = none ∨ m2 !! k = none) →
        ([∗map] k ↦ v ∈ m1, Φ k v) ∗ ([∗map] k ↦ v ∈ m2, Φ k v) ⊢
          [∗map] k ↦ v ∈ m1 ∪ m2, Φ k v) ?_ ?_ m1
      · intro _
        iintro ⟨-, Hm2⟩
        have heu : (∅ : GMap w64 Unit) ∪ m2 = m2 := by
          apply GMap.ext; intro k; simp [GMap.lookup_union]
        rw [heu]; iexact Hm2
      · intro k v m1 hk IH hd
        iintro ⟨Hm1, Hm2⟩
        icases (BigSepM.bigSepM_insert (Φ := Φ) hk).1 $$ Hm1 with ⟨Hk, Hm1⟩
        have hm2k : m2 !! k = none := by
          rcases hd k with h | h
          · simp [GMap.lookup_insert_eq_iff] at h
          · exact h
        have hd' : ∀ k', m1 !! k' = none ∨ m2 !! k' = none := by
          intro k'
          by_cases hkk' : k' = k
          · subst hkk'; left; exact hk
          · rcases hd k' with h | h
            · left; rw [GMap.lookup_insert_eq_iff, ite_eq_right (Ne.symm hkk')] at h; exact h
            · right; exact h
        have hku : (m1 ∪ m2) !! k = none := by
          rw [GMap.lookup_union, hk, hm2k]; rfl
        have hins : (<[k := v]> m1) ∪ m2 = <[k := v]> (m1 ∪ m2) := by
          apply GMap.ext; intro k'
          rw [GMap.lookup_union]
          by_cases hkk' : k' = k
          · subst hkk'; simp [GMap.lookup_insert_eq_iff]
          · simp [GMap.lookup_insert_eq_iff, ite_eq_right (Ne.symm hkk'), GMap.lookup_union]
        rw [hins]
        iapply (BigSepM.bigSepM_insert (Φ := Φ) hku).2
        iframe Hk
        iapply IH hd'
        iframe Hm1 Hm2
    iapply hun MU F _ hMU_F
    iframe HMU HF'
  · iintro !> %k %hU
    have hnone : MU !! k = none ∧ F !! k = none := by
      rw [GMap.lookup_union] at hU
      cases h1 : MU !! k <;> cases h2 : F !! k <;> simp [h1, h2] at hU
      exact ⟨rfl, rfl⟩
    have hMnone : M !! k = none := by
      have h1 : (GMap.fmap (fun _ : Data => ()) M) !! k = none := hnone.1
      rw [GMap.lookup_fmap] at h1
      cases hM : M !! k with
      | none => rfl
      | some D => rw [hM] at h1; cases h1
    have hEne : E !! k ≠ none := by
      intro hE
      have := (hMF k).2 ⟨hE, hMnone⟩
      exact this hnone.2
    isplitr; · ipureintro; exact hEne
    iapply HRm $$ %k %(And.intro hEne hMnone)

/-- **Directory-level `fsyncDir(sd)` for `SaveDBFrom`** (I-S, D64, D80):
Given `snapDirBodyE` with `k ∈ U` currently held in `snapEntryLinked` (with `HistCoh h j (.only [snapDBName k])`
and `osCommitLb n` past `h.ents`, the result of `fsyncDir(sd)`), updates `snapDirBodyE` and returns:
* `snapSaved γd k` (with D80 `∃ D_win, □ img k D_win` when `<k>.snap.db` is present at `fsyncDir`), OR
* `Rm k` (if a racing `ReleaseSnapDBs` unlinked `<k>.snap.db` before `fsyncDir`, WITHOUT polluting `E`!). -/
theorem snapDirBodyE_fsyncDir_sd (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E U : GMap w64 Unit) (k : w64)
    (R : Roots) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH) (S : GMap Ino Data)
    (allowAbsent : Bool) (n : Nat)
    (hUk : U !! k = some ())
    (hcoh : HistCoh h j (.only [snap.snapDBName k]))
    (hn : ∀ xe ∈ h.ents, xe.1 < n)
    (hfits : PathFits (snap.snapDBPath sd k))
    (hcard : snapEntrySCard S true allowAbsent)
    (hcur : match h.cur !! snap.snapDBName k with
      | none => True
      | some v => ∃ x : Ino, v = .file x ∧ S !! x ≠ none)
    (hel : h.cur !! snap.snapDBName k = none → allowAbsent = true) :
    ⊢ ghostMapAuth γd 1 E -∗
      ([∗map] k' ↦ _x ∈ U.delete k, snapEntryInv Oi Sh sd img Rm E k') -∗
      □ (∀ k' : w64, ⌜E !! k' ≠ none⌝ → snapSaved γd k') -∗
      □ (∀ k' : w64, ⌜U !! k' = none⌝ → ⌜E !! k' ≠ none⌝ ∗ Rm k') -∗
      Oi -∗ Sh R -∗ osPathS R sd dq j -∗ osCallPerm (callKey R sd) qc -∗
      osNames j (.only [snap.snapDBName k]) (DFrac.own 1) h -∗
      ([∗map] x ↦ D ∈ S, fileHoldsMDurS x D ∗ □ img k D) -∗
      □ (⌜allowAbsent = true⌝ → Rm k) -∗
      osCommitLb n ={⊤}=∗
      snapDirBodyE Oi Sh sd γd img Rm ∗
      ((snapSaved γd k ∗ (⌜(h.cur !! snap.snapDBName k).isSome⌝ -∗ ∃ D_win : Data, □ img k D_win)) ∨
        (⌜h.cur !! snap.snapDBName k = none⌝ ∗ Rm k)) := by
  iintro Ha HUrest #HE #Hout HOi HSh Hp Hc Hn HS #Hrm #Hlb
  ihave #HEw : □ (∀ i, ⌜E !! i ≠ none⌝ -∗ snapSaved γd i) $$ []
  · iintro !> %i %hi; iapply HE $$ %i %hi
  imod snapEntryInv_fsyncDir_sd Oi Sh sd γd img Rm E k R dq j qc h S allowAbsent n hcoh hn hfits hcard hcur hel
    $$ Ha HEw Hlb HOi HSh Hp Hc Hn HS Hrm with ⟨%E', %hE', Ha', #HE', Hent', Hres⟩
  imodintro
  isplitr [Hres]
  · iunfold snapDirBodyE
    iexists E', U
    iframe Ha'
    isplitl [HUrest Hent']
    · iapply (BigSepM.bigSepM_delete (Φ := fun k' _ => snapEntryInv Oi Sh sd img Rm E' k') hUk).2
      iframe Hent'
      rcases hE' with rfl | ⟨-, rfl, -⟩
      · iexact HUrest
      · iapply BigSepM.bigSepM_impl
          (Ψ := fun k' _ => snapEntryInv Oi Sh sd img Rm (E.insert k ()) k') $$ HUrest []
        iintro !> %k' %_ %hk' Hk'
        have hne : k' ≠ k := by
          intro heq; subst heq
          have hk'' : (U.delete k') !! k' = some () := hk'
          rw [GMap.lookup_delete_eq] at hk''; cases hk''
        iapply snapEntryInv_insert_E_ne Oi Sh sd img Rm E (Ne.symm hne) $$ Hk'
    isplitr
    · iintro !> %k' %hEk'
      iapply HE' $$ %k' %hEk'
    · iintro !> %k' %hUk'
      icases Hout $$ %k' %hUk' with ⟨%hEk', Hrk'⟩
      isplitr
      · ipureintro
        rcases hE' with rfl | ⟨-, rfl, -⟩
        · exact hEk'
        · by_cases hkk' : k' = k
          · subst hkk'; simp [GMap.lookup_insert_eq_iff]
          · rw [GMap.lookup_insert_eq_iff, ite_eq_right (Ne.symm hkk')]; exact hEk'
      · iexact Hrk'
  · icases Hres with (H1 | ⟨⟨-, %hn0⟩, Hrmk⟩)
    · ileft; iexact H1
    · iright; iframe Hrmk; ipureintro; exact hn0

/-- **Directory-level `fsyncDir(sd)` for `SaveDBFrom` preserving `SaveDBFrom.spec` verbatim (0 TCB changes)** (I-S, D64, D80):
Wraps `snapEntryInv_fsyncDir_saved`: unconditionally returns **`snapSaved γd k`** (matching
`Spec/.../api/snap/Snapshotter__SaveDBFrom.lean:96` without editing `SaveDBFrom.spec`, `Net.lean`,
`snapshotHandler__ServeHTTP.lean`, `InvNet.lean`, or `InvNode.lean`), while still providing
D80 `∃ D_win, □ img k D_win` when present and `Rm k` (no fake receipt, no phantom file) when a racing
`ReleaseSnapDBs` unlinked `<k>.snap.db` before `fsyncDir`. -/
theorem snapDirBodyE_fsyncDir_saved (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E U : GMap w64 Unit) (k : w64)
    (R : Roots) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH) (S : GMap Ino Data)
    (allowAbsent : Bool) (n : Nat)
    (hUk : U !! k = some ())
    (hcoh : HistCoh h j (.only [snap.snapDBName k]))
    (hn : ∀ xe ∈ h.ents, xe.1 < n)
    (hfits : PathFits (snap.snapDBPath sd k))
    (hcard : snapEntrySCard S true allowAbsent)
    (hcur : match h.cur !! snap.snapDBName k with
      | none => True
      | some v => ∃ x : Ino, v = .file x ∧ S !! x ≠ none)
    (hel : h.cur !! snap.snapDBName k = none → allowAbsent = true) :
    ⊢ ghostMapAuth γd 1 E -∗
      ([∗map] k' ↦ _x ∈ U.delete k, snapEntryInv Oi Sh sd img Rm E k') -∗
      □ (∀ k' : w64, ⌜E !! k' ≠ none⌝ → snapSaved γd k') -∗
      □ (∀ k' : w64, ⌜U !! k' = none⌝ → ⌜E !! k' ≠ none⌝ ∗ Rm k') -∗
      Oi -∗ Sh R -∗ osPathS R sd dq j -∗ osCallPerm (callKey R sd) qc -∗
      osNames j (.only [snap.snapDBName k]) (DFrac.own 1) h -∗
      ([∗map] x ↦ D ∈ S, fileHoldsMDurS x D ∗ □ img k D) -∗
      □ (⌜allowAbsent = true⌝ → Rm k) -∗
      osCommitLb n ={⊤}=∗
      snapDirBodyE Oi Sh sd γd img Rm ∗
      snapSaved γd k ∗
      (⌜(h.cur !! snap.snapDBName k).isSome⌝ -∗ ∃ D_win : Data, □ img k D_win) ∗
      (⌜h.cur !! snap.snapDBName k = none⌝ -∗ Rm k) := by
  iintro Ha HUrest #HE #Hout HOi HSh Hp Hc Hn HS #Hrm #Hlb
  ihave #HEw : □ (∀ i, ⌜E !! i ≠ none⌝ -∗ snapSaved γd i) $$ []
  · iintro !> %i %hi; iapply HE $$ %i %hi
  imod snapEntryInv_fsyncDir_saved Oi Sh sd γd img Rm E k R dq j qc h S allowAbsent n hcoh hn hfits hcard hcur hel
    $$ Ha HEw Hlb HOi HSh Hp Hc Hn HS Hrm with ⟨%E', %hE', Ha', #HE', Hent', #Hsav, Hwin, HrmOut⟩
  imodintro
  isplitr [Hwin HrmOut]
  · iunfold snapDirBodyE
    iexists E', U
    iframe Ha'
    isplitl [HUrest Hent']
    · iapply (BigSepM.bigSepM_delete (Φ := fun k' _ => snapEntryInv Oi Sh sd img Rm E' k') hUk).2
      iframe Hent'
      rcases hE' with rfl | ⟨-, rfl⟩
      · iexact HUrest
      · iapply BigSepM.bigSepM_impl
          (Ψ := fun k' _ => snapEntryInv Oi Sh sd img Rm (E.insert k ()) k') $$ HUrest []
        iintro !> %k' %_ %hk' Hk'
        have hne : k' ≠ k := by
          intro heq; subst heq
          have hk'' : (U.delete k') !! k' = some () := hk'
          rw [GMap.lookup_delete_eq] at hk''; cases hk''
        iapply snapEntryInv_insert_E_ne Oi Sh sd img Rm E (Ne.symm hne) $$ Hk'
    isplitr
    · iintro !> %k' %hEk'
      iapply HE' $$ %k' %hEk'
    · iintro !> %k' %hUk'
      icases Hout $$ %k' %hUk' with ⟨%hEk', Hrk'⟩
      isplitr
      · ipureintro
        rcases hE' with rfl | ⟨-, rfl⟩
        · exact hEk'
        · by_cases hkk' : k' = k
          · subst hkk'; simp [GMap.lookup_insert_eq_iff]
          · rw [GMap.lookup_insert_eq_iff, ite_eq_right (Ne.symm hkk')]; exact hEk'
      · iexact Hrk'
  · iframe Hsav Hwin HrmOut

/-- **Specialization of `snapDirBodyE_fsyncDir_sd` to `srvSnapSd`'s disjunction** (I-S, D64):
when `Rm k ⊢ monoNatLbOwn γf (uint.nat k)` (e.g. `Rm_live(k) := 0 < k ∗ □ WLb k ∗ monoNatLbOwn γf k`),
`fsyncDir(sd)` yields `snapSaved γd k ∨ monoNatLbOwn γf (uint.nat k)` (definitionally `bkImage.srvSnapSd γd γf k`). -/
theorem snapDirBodyE_fsyncDir_floor (γd γf : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) (k : w64) (P : Prop)
    (hRm : ∀ i, Rm i ⊢ monoNatLbOwn γf (uint.nat i)) :
    ((snapSaved (GF := GF) γd k ∗ (⌜P⌝ -∗ ∃ D_win : Data, □ img k D_win)) ∨ (⌜¬ P⌝ ∗ Rm k)) ⊢
      snapSaved γd k ∨ monoNatLbOwn γf (uint.nat k) := by
  iintro (⟨Hsav, -⟩ | ⟨-, Hrm⟩)
  · ileft; iexact Hsav
  · iright; iapply hRm $$ Hrm

/-- **Permanently removing an index `k ∈ E` from `U`** (I-S, D63): e.g. when `<k>.snap.db` is taken
for `os.Rename` and its removal is covered by `Rm k`. -/
theorem snapDirBodyE_drop_U (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd : GName)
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
  iexists E, (U.delete k)
  iframe Ha HUrest HE
  iintro !> %k' %hdel
  by_cases hkk' : k' = k
  · subst hkk'
    isplitr; · ipureintro; exact hEk
    iexact Hrmk
  · rw [GMap.lookup_delete_ne _ (Ne.symm hkk')] at hdel
    iapply Hout $$ %k' %hdel

end defs

/-! ### Uniform directory-level crash lemma over `snapEntryInv` -/

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Per-list uniform crash loop over `snapEntryInv`** (I-S): replaces `SnapDirRaw.loopG`'s
3-way case split with one uniform loop over `snapEntryInv_crash`. Returns for every `k ∈ l`:
* the settled `snapEntryInv iprop(emp) (rootsIs R)` at `L'`, AND
* the crash outcome (`none` with `E !! k ≠ none → Rm' k`, or `some (.file x)` with `□ img' k D`). -/
theorem loopE (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF) (E : GMap w64 Unit)
    (hJ : lookupH R V' sd = some (.dir J))
    (huniq : ∀ j1 b1 j2 b2 n, V'.now.entry j1 b1 = some n → V'.now.entry j2 b2 = some n →
      j1 = j2 ∧ b1 = b2)
    (Oi : IProp GF) (Sh : Roots → IProp GF) :
    ∀ (l : List w64) (Dl : List Ino), l.Nodup →
    (∀ x ∈ Dl, ∀ i ∈ l, V'.now.entry J (snap.snapDBName i) ≠ some (.file x)) →
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      □ (∀ k D, img k D -∗ img' k D) -∗
      □ (∀ k, Rm k -∗ Rm' k) -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      ([∗list] k ∈ l, snapEntryInv (hG := ⟨G, L⟩) Oi Sh sd img Rm E k ∗
        slotR (hG := ⟨G, L'⟩) R sd J V' k) ={⊤}=∗
      ∃ D' : List Ino, crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D' ++ Dl) tt V' ∗
        [∗list] k ∈ l, snapEntryInv (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) sd img' Rm' E k ∗
          ((⌜V'.now.entry J (snap.snapDBName k) = none⌝ ∗ (⌜E !! k ≠ none⌝ -∗ Rm' k)) ∨
            (∃ (x : Ino) (D : Data), ⌜V'.now.entry J (snap.snapDBName k) = some (.file x)⌝ ∗
              □ img' k D))
  | [], Dl, _, _ => by
    iintro #Hk #HshR #HE #Himg' #HRm' Hcr -
    imodintro
    iexists []
    rw [List.nil_append]
    iframe Hcr
    iapply BigSepL.bigSepL_nil.2; iempintro
  | k :: l, Dl, hl, hDl => by
    have hl' := List.nodup_cons.1 hl
    iintro #Hk #HshR #HE #Himg' #HRm' Hcr H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨Ho, Hs⟩, H⟩
    imod snapEntryInv_crash Q L L' Dl tt V' hV R J sd k hJ
      (fun x hx => hDl x hx k (List.mem_cons_self ..)) Oi Sh img img' Rm Rm' E
      $$ Hk HshR HE [] [] Hcr Ho Hs with ⟨%Dn, %hDn, Hcr, Hnew, Hout⟩
    · iintro !> %D Hi; iapply Himg' $$ Hi
    · iintro !> Hr; iapply HRm' $$ Hr
    imod loopE Q L L' tt V' hV R J sd img img' Rm Rm' E hJ huniq Oi Sh l (Dn ++ Dl) hl'.2
      (fun x hx k' hk' he => by
        rcases List.mem_append.1 hx with hx | hx
        · have h1 := hDn x hx
          obtain ⟨-, hb⟩ := huniq _ _ _ _ _ he h1
          have := bootSnap.snapDBName_inj hb
          subst this; exact hl'.1 hk'
        · exact hDl x hx k' (List.mem_cons_of_mem _ hk') he)
      $$ Hk HshR HE Himg' HRm' Hcr H with ⟨%D', Hcr, Hrest⟩
    imodintro
    iexists D' ++ Dn
    rw [List.append_assoc]
    iframe Hcr
    iapply BigSepL.bigSepL_cons.2
    iframe Hnew Hout Hrest

/-- **Uniform map-level crash lemma for `snapEntryInv` over `U : GMap w64 Unit`** (I-S):
crashes every entry in `U` in one induction over `U` via `snapEntryInv_crash`, without converting to
lists or splitting `M` and `F`. -/
theorem snapEntryInv_map_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF) (E : GMap w64 Unit)
    (hJ : lookupH R V' sd = some (.dir J))
    (huniq : ∀ j1 b1 j2 b2 n, V'.now.entry j1 b1 = some n → V'.now.entry j2 b2 = some n →
      j1 = j2 ∧ b1 = b2)
    (Oi : IProp GF) (Sh : Roots → IProp GF) (U : GMap w64 Unit) :
    ∀ (Dl : List Ino),
    (∀ x ∈ Dl, ∀ k, U !! k ≠ none → V'.now.entry J (snap.snapDBName k) ≠ some (.file x)) →
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      □ (∀ k D, img k D -∗ img' k D) -∗
      □ (∀ k, Rm k -∗ Rm' k) -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      ([∗map] k ↦ _x ∈ U, snapEntryInv (hG := ⟨G, L⟩) Oi Sh sd img Rm E k) -∗
      ([∗map] k ↦ _x ∈ U, slotR (hG := ⟨G, L'⟩) R sd J V' k) ={⊤}=∗
      ∃ D' : List Ino, crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D' ++ Dl) tt V' ∗
        ([∗map] k ↦ _x ∈ U, snapEntryInv (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) sd img' Rm' E k) ∗
        ([∗map] k ↦ _x ∈ U,
          (⌜V'.now.entry J (snap.snapDBName k) = none⌝ ∗ (⌜E !! k ≠ none⌝ -∗ Rm' k)) ∨
          (∃ (x : Ino) (D : Data), ⌜V'.now.entry J (snap.snapDBName k) = some (.file x)⌝ ∗
            □ img' k D)) := by
  refine GMap.map_ind
    (P := fun U => ∀ (Dl : List Ino),
      (∀ x ∈ Dl, ∀ k, U !! k ≠ none → V'.now.entry J (snap.snapDBName k) ≠ some (.file x)) →
      ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
        shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
        □ (∀ k D, img k D -∗ img' k D) -∗
        □ (∀ k, Rm k -∗ Rm' k) -∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
        ([∗map] k ↦ _x ∈ U, snapEntryInv (hG := ⟨G, L⟩) Oi Sh sd img Rm E k) -∗
        ([∗map] k ↦ _x ∈ U, slotR (hG := ⟨G, L'⟩) R sd J V' k) ={⊤}=∗
        ∃ D' : List Ino, crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D' ++ Dl) tt V' ∗
          ([∗map] k ↦ _x ∈ U, snapEntryInv (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) sd img' Rm' E k) ∗
          ([∗map] k ↦ _x ∈ U,
            (⌜V'.now.entry J (snap.snapDBName k) = none⌝ ∗ (⌜E !! k ≠ none⌝ -∗ Rm' k)) ∨
            (∃ (x : Ino) (D : Data), ⌜V'.now.entry J (snap.snapDBName k) = some (.file x)⌝ ∗
              □ img' k D))) ?_ ?_ U
  · intro Dl _
    iintro #Hk #HshR #HE #Himg' #HRm' Hcr - -
    imodintro
    iexists []
    rw [List.nil_append]
    iframe Hcr
    isplitr
    · iapply BigSepM.bigSepM_empty.2; iempintro
    · iapply BigSepM.bigSepM_empty.2; iempintro
  · intro k _ U hk IH Dl hDl
    iintro #Hk #HshR #HE #Himg' #HRm' Hcr HU Hsl
    icases (BigSepM.bigSepM_insert
      (Φ := fun k _ => snapEntryInv (hG := ⟨G, L⟩) Oi Sh sd img Rm E k) hk).1 $$ HU with ⟨Hk0, HU⟩
    icases (BigSepM.bigSepM_insert
      (Φ := fun k _ => slotR (hG := ⟨G, L'⟩) R sd J V' k) hk).1 $$ Hsl with ⟨Hs0, Hsl⟩
    imod snapEntryInv_crash Q L L' Dl tt V' hV R J sd k hJ
      (fun x hx => hDl x hx k (by simp [GMap.lookup_insert_eq_iff])) Oi Sh img img' Rm Rm' E
      $$ Hk HshR HE [] [] Hcr Hk0 Hs0 with ⟨%Dn, %hDn, Hcr, Hnew0, Hout0⟩
    · iintro !> %D Hi; iapply Himg' $$ Hi
    · iintro !> Hr; iapply HRm' $$ Hr
    imod IH (Dn ++ Dl) (fun x hx k' hk' he => by
        rcases List.mem_append.1 hx with hx | hx
        · have h1 := hDn x hx
          obtain ⟨-, hb⟩ := huniq _ _ _ _ _ he h1
          have := bootSnap.snapDBName_inj hb
          subst this; exact hk' hk
        · exact hDl x hx k' (by
            by_cases hkk' : k' = k
            · subst hkk'; exact absurd hk hk'
            · rw [GMap.lookup_insert_eq_iff, ite_eq_right (Ne.symm hkk')]; exact hk') he)
      $$ Hk HshR HE Himg' HRm' Hcr HU Hsl with ⟨%D', Hcr, HnewU, HoutU⟩
    imodintro
    iexists D' ++ Dn
    rw [List.append_assoc]
    iframe Hcr
    isplitl [Hnew0 HnewU]
    · iapply (BigSepM.bigSepM_insert
        (Φ := fun k _ => snapEntryInv (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) sd img' Rm' E k) hk).2
      iframe Hnew0 HnewU
    · iapply (BigSepM.bigSepM_insert
        (Φ := fun k _ => iprop((⌜V'.now.entry J (snap.snapDBName k) = none⌝ ∗ (⌜E !! k ≠ none⌝ -∗ Rm' k)) ∨
          (∃ (x : Ino) (D : Data), ⌜V'.now.entry J (snap.snapDBName k) = some (.file x)⌝ ∗
            □ img' k D))) hk).2
      iframe Hout0 HoutU

/-- **Uniform directory-level crash lemma for `snapDirBodyE`** (I-S): crashes `snapDirBodyE Oi Sh`
into the settled raw `snapDirBodyE iprop(emp) (rootsIs R)` at `L'`, keeping `E` and `U` intact and
returning for every `k ∈ U` the crash outcome (`none` → `E !! k ≠ none → Rm' k`; `some (.file x)` →
`□ img' k D`). -/
theorem snapDirBodyE_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino)
    (tt : Bool) (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (γd : GName)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF)
    (hJ : lookupH R V' sd = some (.dir J))
    (huniq : ∀ j1 b1 j2 b2 n, V'.now.entry j1 b1 = some n → V'.now.entry j2 b2 = some n →
      j1 = j2 ∧ b1 = b2)
    (hDl : ∀ x ∈ Dl, ∀ k : w64, V'.now.entry J (snap.snapDBName k) ≠ some (.file x))
    (Oi : IProp GF) (Sh : Roots → IProp GF) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      □ (∀ k D, img k D -∗ img' k D) -∗
      □ (∀ k, Rm k -∗ Rm' k) -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      snapDirBodyE (hG := ⟨G, L⟩) Oi Sh sd γd img Rm -∗
      (∀ U : GMap w64 Unit, [∗map] k ↦ _x ∈ U, slotR (hG := ⟨G, L'⟩) R sd J V' k) ={⊤}=∗
      ∃ (D' : List Ino) (E U : GMap w64 Unit),
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D' ++ Dl) tt V' ∗
        snapDirBodyE (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) sd γd img' Rm' ∗
        ([∗map] k ↦ _x ∈ U,
          (⌜V'.now.entry J (snap.snapDBName k) = none⌝ ∗ (⌜E !! k ≠ none⌝ -∗ Rm' k)) ∨
          (∃ (x : Ino) (D : Data), ⌜V'.now.entry J (snap.snapDBName k) = some (.file x)⌝ ∗
            □ img' k D)) := by
  iintro #Hk #HshR #HE #Himg' #HRm' Hcr Hb Hslots
  iunfold snapDirBodyE at Hb
  icases Hb with ⟨%E, %U, Ha, HU, #HEsav, #Hout⟩
  ihave Hsl := Hslots $$ %U
  imod snapEntryInv_map_crash Q L L' tt V' hV R J sd img img' Rm Rm' E hJ huniq Oi Sh U Dl
    (fun x hx k _ => hDl x hx k) $$ Hk HshR HE Himg' HRm' Hcr HU Hsl with ⟨%D', Hcr, HnewU, HoutU⟩
  imodintro
  iexists D', E, U
  iframe Hcr HoutU
  iunfold snapDirBodyE
  iexists E, U
  iframe Ha HnewU
  isplitr
  · iintro !> %k %hEk
    ihave Hs := HEsav $$ %k %hEk
    iunfold snapSaved at Hs
    iunfold snapSaved
    iexact Hs
  iintro !> %k %hUk
  icases Hout $$ %k %hUk with ⟨%hEk, Hrk⟩
  isplitr; · ipureintro; exact hEk
  iapply HRm' $$ Hrk

end crash

end snapEntry
end EtcdGrove
end Perennial
