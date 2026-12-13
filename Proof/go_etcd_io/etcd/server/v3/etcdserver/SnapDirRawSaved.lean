/- Lean-first (no Rocq counterpart).

**A saved index of the raw snapshot directory names a file** (D10 Q2, ledger 2026-12-11 "D10 Q2"): `snapDirRawM_saved`.
Beside `SnapDirRaw` (which seals `snapDirRawM`), so that its 1400 importers do not rebuild for it.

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

section gdefs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- (D10 Q2, ledger 2026-12-11) **A saved index whose removal is refuted names a file of the raw directory** (I-S: a
received image `j ∈ d.snaps` was recorded at `SaveDBFrom`'s return, `snap/db.go:39-98`, and is never removed while the
store holds it): the snapshot map's fragment `snapSaved γd k` gives `E !! k ≠ none` against the authority, and the
removal fact `Rm k`, which `E ∖ M` would give, is refuted by `U`; so `M !! k = some D` with its image's certificate. -/
theorem snapDirRawM_saved (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) (k : w64) (U : IProp GF) :
    ⊢ (U -∗ Rm k -∗ False) -∗ U -∗ snapSaved γd k -∗ snapDirRawM R sd γd img Rm M E -∗
      snapDirRawM R sd γd img Rm M E ∗ U ∗
        ∃ D : Data, ⌜E !! k ≠ none ∧ M !! k = some D⌝ ∗ □ img k D := by
  iintro Hnr HU #Hs H
  iunfold snapDirRawM at H
  icases H with ⟨%J, %h, %F, Hd, Ht, Ha, %hF, HM, HF, #HE, #HR⟩
  iunfold snapSaved at Hs
  icombine Ha Hs gives %hl
  have hE : E !! k ≠ none := by
    intro h; simp_all
  rcases hM : M !! k with _ | D
  · have hEM : E !! k ≠ none ∧ M !! k = none := ⟨hE, hM⟩
    ihave HRk := HR $$ %k %hEM
    iexfalso
    iapply Hnr $$ HU HRk
  · icases (BigSepM.bigSepM_lookup_acc
      (Φ := fun (i : w64) (D : Data) => fileOldG iprop(emp) (rootsIs R) sd img E i D) hM).1 $$ HM
      with ⟨Hx, HMr⟩
    iunfold fileOldG at Hx
    icases Hx with ⟨Hf, #Hi⟩
    ihave HM := HMr $$ [Hf]
    · iunfold fileOldG; iframe Hf Hi
    iframe HU
    isplitl [Hd Ht Ha HM HF]
    · iunfold snapDirRawM
      iexists J, h, F
      iframe Hd Ht Ha HM HF HE HR
      ipureintro; exact hF
    · iexists D; iframe Hi; ipureintro; exact ⟨hE, rfl⟩

/-- (D10 Q2) **Every recorded image names a file of the raw directory, up to `eqD`** (`RestDB`'s snapshot row, ledger
2026-12-11 "D10 Q2"): for each `j` of the store's record `S` (its `d.snaps`), the body's saved fragment at an index
`k` with `uint.nat k = j` and the image's certificate at `k`; the removal refuted (`U`); images certified at one index
agree up to `eqD` (`Hdet`: K1's level, `Img_of_imageOn`). -/
theorem snapDirRawM_savedAll (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) (U : IProp GF)
    (S : Nat → Option Data) (eqD : Data → Data → Prop) :
    ⊢ □ (∀ (j : Nat) (D' : Data), ⌜S j = some D'⌝ →
          ∃ k : w64, ⌜uint.nat k = j⌝ ∗ snapSaved γd k ∗ □ img k D') -∗
      □ (∀ (k : w64) (D1 D2 : Data), img k D1 -∗ img k D2 -∗ ⌜eqD D1 D2⌝) -∗
      □ (∀ k : w64, U -∗ Rm k -∗ False) -∗ U -∗ snapDirRawM R sd γd img Rm M E -∗
      snapDirRawM R sd γd img Rm M E ∗ U ∗
        ⌜∀ (j : Nat) (D' : Data), S j = some D' →
          ∃ (k : w64) (D'' : Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D'⌝ := by
  -- `P` holds the persistent facts and the resources; `keep` reads the pure conclusion off it.
  have hone : ∀ (j : Nat) (D' : Data), S j = some D' →
      (iprop((□ (∀ (j : Nat) (D' : Data), ⌜S j = some D'⌝ →
          ∃ k : w64, ⌜uint.nat k = j⌝ ∗ snapSaved γd k ∗ □ img k D')) ∗
        (□ (∀ (k : w64) (D1 D2 : Data), img k D1 -∗ img k D2 -∗ ⌜eqD D1 D2⌝)) ∗
        (□ (∀ k : w64, U -∗ Rm k -∗ False)) ∗ snapDirRawM R sd γd img Rm M E ∗ U) ⊢
        ⌜∃ (k : w64) (D'' : Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D'⌝) := by
    intro j D' hj
    iintro ⟨#Hsv, #Hdet, #Hnr, Hraw, HU⟩
    icases Hsv $$ %j %D' %hj with ⟨%k, %hk, #Hs, #Hi⟩
    icases snapDirRawM_saved R sd γd img Rm M E k U $$ [] HU Hs Hraw with ⟨-, -, %D'', ⟨%hE, %hM⟩, #Hi''⟩
    · iintro HU HR; iapply Hnr $$ %k HU HR
    ihave %he := Hdet $$ %k %D'' %D' Hi'' Hi
    ipureintro; exact ⟨k, D'', hk, hE, hM, he⟩
  have hall : iprop((□ (∀ (j : Nat) (D' : Data), ⌜S j = some D'⌝ →
          ∃ k : w64, ⌜uint.nat k = j⌝ ∗ snapSaved γd k ∗ □ img k D')) ∗
        (□ (∀ (k : w64) (D1 D2 : Data), img k D1 -∗ img k D2 -∗ ⌜eqD D1 D2⌝)) ∗
        (□ (∀ k : w64, U -∗ Rm k -∗ False)) ∗ snapDirRawM R sd γd img Rm M E ∗ U) ⊢
      ⌜∀ (j : Nat) (D' : Data), S j = some D' →
        ∃ (k : w64) (D'' : Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D'⌝ := by
    refine (BI.forall_intro fun (j : Nat) => BI.forall_intro fun (D' : Data) => ?_).trans
      ((BI.forall_mono fun _ => BI.pure_forall.2).trans BI.pure_forall.2)
    by_cases hj : S j = some D'
    · exact (hone j D' hj).trans (BI.pure_mono fun h _ => h)
    · iintro -; ipureintro; intro h; exact absurd h hj
  iintro #Hsv #Hdet #Hnr HU Hraw
  icases (BI.and_intro hall .rfl) $$ [Hraw HU] with ⟨%h, ⟨-, -, -, Hraw, HU⟩⟩
  · iframe Hsv Hdet Hnr Hraw HU
  iframe Hraw HU
  ipureintro; exact h

/-- The raw directory's removal facts weakened (`□ (Rm i -∗ Rm' i)`): its contents unchanged. -/
theorem snapDirRawM_monoRm (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm Rm' : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) :
    ⊢ □ (∀ i, Rm i -∗ Rm' i) -∗ snapDirRawM R sd γd img Rm M E -∗ snapDirRawM R sd γd img Rm' M E := by
  iintro #Hm H
  iunfold snapDirRawM at H
  icases H with ⟨%J, %h, %F, Hd, Ht, Ha, %hF, HM, HF, #HE, #HR⟩
  iunfold snapDirRawM
  iexists J, h, F
  iframe Hd Ht Ha HM HF HE
  isplitr; · ipureintro; exact hF
  iintro !> %i %hi
  iapply Hm
  iapply HR $$ %i %hi

/-- (ledger 2026-12-12, "born store rows for the crash law", (3)) **A durably named index is saved**: the raw
directory's `□ (E !! i ≠ none → snapSaved γd i)`, read off it. -/
theorem snapDirRawM_savedE (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) :
    ⊢ snapDirRawM R sd γd img Rm M E -∗
      snapDirRawM R sd γd img Rm M E ∗ □ (∀ i, ⌜E !! i ≠ none⌝ → snapSaved γd i) := by
  iintro H
  iunfold snapDirRawM at H
  icases H with ⟨%J, %h, %F, Hd, Ht, Ha, %hF, HM, HF, #HE, #HR⟩
  isplitl
  · iunfold snapDirRawM
    iexists J, h, F
    iframe Hd Ht Ha HM HF HE HR
    ipureintro; exact hF
  · iexact HE

/-- (ledger 2026-12-12, "`RestDB`'s removal facts") **Removal facts refuted by a resource are any removal facts**
(`snapDirRaw_refuteRm` at `M`, `E`): `U` refutes every removal fact, so no saved index has lost its file, and the
directory holds at any `Rm'` (`U` given back). -/
theorem snapDirRawM_refuteRm (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm Rm' : w64 → IProp GF) (U : IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) :
    ⊢ □ (∀ i, U -∗ Rm i -∗ False) -∗ U -∗ snapDirRawM R sd γd img Rm M E -∗ snapDirRawM R sd γd img Rm' M E ∗ U := by
  iintro #Hnr HU H
  iunfold snapDirRawM at H
  icases H with ⟨%J, %h, %F, Hd, Ht, Ha, %hF, HM, HF, #HE, #HR⟩
  by_cases hex : ∃ i, E !! i ≠ none ∧ M !! i = none
  · obtain ⟨i, hi⟩ := hex
    iexfalso
    iapply Hnr $$ HU
    iapply HR $$ %i %hi
  · iframe HU
    iunfold snapDirRawM
    iexists J, h, F
    iframe Hd Ht Ha HM HF HE
    isplitr; · ipureintro; exact hF
    iintro !> %i %hi
    exact absurd ⟨i, hi⟩ hex

/-- (β, kveq-data 2026-12-12, ledger dcfe8e551e) **The raw directory's image certificates split off**: the directory at
the trivial certificate `True`, and each file's `□ img`. The former is timeless (`snapDirRawM_timeless` at `True`), so
a store invariant can hold it with no later credit; the certificates, persistent, are kept beside it. -/
theorem snapDirRawM_imgSplit (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) :
    snapDirRawM (GF := GF) R sd γd img Rm M E ⊣⊢
      snapDirRawM R sd γd (fun _ _ => iprop(True)) Rm M E ∗ [∗map] i ↦ D ∈ M, □ img i D := by
  have hf : ∀ (i : w64) (D : Data), fileOldG (GF := GF) iprop(emp) (rootsIs R) sd img E i D ⊣⊢
      iprop(fileOldG iprop(emp) (rootsIs R) sd (fun _ _ => iprop(True)) E i D ∗ □ img i D) := by
    intro i D
    unfold fileOldG
    constructor
    · iintro ⟨Hf, #Hi⟩
      iframe Hf Hi
      imodintro; ipureintro; trivial
    · iintro ⟨⟨Hf, -⟩, #Hi⟩
      iframe Hf Hi
  have hM : ([∗map] i ↦ D ∈ M, fileOldG (GF := GF) iprop(emp) (rootsIs R) sd img E i D) ⊣⊢
      iprop(([∗map] i ↦ D ∈ M, fileOldG iprop(emp) (rootsIs R) sd (fun _ _ => iprop(True)) E i D) ∗
        [∗map] i ↦ D ∈ M, □ img i D) := by
    constructor
    · exact (BigSepM.bigSepM_mono (fun _ => (hf _ _).1)).trans (BiEntails.of_eq BigSepM.bigSepM_sep_eq).1
    · exact (BiEntails.of_eq BigSepM.bigSepM_sep_eq).2.trans (BigSepM.bigSepM_mono (fun _ => (hf _ _).2))
  constructor
  · iintro H
    iunfold snapDirRawM at H
    icases H with ⟨%J, %h, %F, Hd, Ht, Ha, %hF, HM, HF, #HE, #HR⟩
    icases hM.1 $$ HM with ⟨HM, Hi⟩
    iframe Hi
    iunfold snapDirRawM
    iexists J, h, F
    iframe Hd Ht Ha HM HF HE HR
    ipureintro; exact hF
  · iintro ⟨H, Hi⟩
    iunfold snapDirRawM at H
    icases H with ⟨%J, %h, %F, Hd, Ht, Ha, %hF, HM, HF, #HE, #HR⟩
    ihave HM := hM.2 $$ [HM Hi]
    · iframe HM Hi
    iunfold snapDirRawM
    iexists J, h, F
    iframe Hd Ht Ha HM HF HE HR
    ipureintro; exact hF

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- (β, kveq-data 2026-12-12) **The raw directory at timeless certificates and removal facts is timeless**
(`snapDirRaw_timeless` at `M`, `E`). -/
instance snapDirRawM_timeless (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) [hi : ∀ i D, Timeless (img i D)]
    [hr : ∀ i, Timeless (Rm i)] :
    Timeless (snapDirRawM (GF := GF) R sd γd img Rm M E) := by
  haveI : ∀ j cs dq j', Timeless (osSpine (GF := GF) j cs dq j') := osSpine_timelessR
  haveI : ∀ R p dq j, Timeless (osPathS (GF := GF) R p dq j) := fun R p dq j => by
    unfold osPathS; infer_instance
  haveI : ∀ h, Timeless (snapTouchOwn (GF := GF) h) := snapTouchOwn_timeless
  haveI : ∀ J h, Timeless (dirR (GF := GF) R sd J h) := fun J h => by
    unfold dirR; infer_instance
  haveI : ∀ p D P, Timeless (fileG (GF := GF) iprop(emp) (rootsIs R) p D P) := fun p D P => by
    unfold fileG nameCrash rootsIs; infer_instance
  haveI : ∀ p, Timeless (freeG (GF := GF) iprop(emp) (rootsIs R) p) := fun p => by
    unfold freeG nameCrash rootsIs; infer_instance
  haveI : ∀ E i D, Timeless (fileOldG (GF := GF) iprop(emp) (rootsIs R) sd img E i D) := fun E i D => by
    unfold fileOldG; infer_instance
  haveI : ∀ i, Timeless (snapSaved (GF := GF) γd i) := fun i => by unfold snapSaved; infer_instance
  unfold snapDirRawM
  infer_instance

/-- (I-S, D64) **Every recorded image in `S` names a file of the raw directory when `U` refutes removal on `dom S`**:
generalizes `snapDirRawM_savedAll` to allow removals of indices outside `S` (released snapshots). -/
theorem snapDirRawM_savedAll_dom (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) (U : IProp GF)
    (S : Nat → Option Data) (eqD : Data → Data → Prop) :
    ⊢ □ (∀ (j : Nat) (D' : Data), ⌜S j = some D'⌝ →
          ∃ k : w64, ⌜uint.nat k = j⌝ ∗ snapSaved γd k ∗ □ img k D') -∗
      □ (∀ (k : w64) (D1 D2 : Data), img k D1 -∗ img k D2 -∗ ⌜eqD D1 D2⌝) -∗
      □ (∀ k : w64, ⌜S (uint.nat k) ≠ none⌝ -∗ U -∗ Rm k -∗ False) -∗ U -∗ snapDirRawM R sd γd img Rm M E -∗
      snapDirRawM R sd γd img Rm M E ∗ U ∗
        ⌜∀ (j : Nat) (D' : Data), S j = some D' →
          ∃ (k : w64) (D'' : Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D'⌝ := by
  have hone : ∀ (j : Nat) (D' : Data), S j = some D' →
      (iprop((□ (∀ (j : Nat) (D' : Data), ⌜S j = some D'⌝ →
          ∃ k : w64, ⌜uint.nat k = j⌝ ∗ snapSaved γd k ∗ □ img k D')) ∗
        (□ (∀ (k : w64) (D1 D2 : Data), img k D1 -∗ img k D2 -∗ ⌜eqD D1 D2⌝)) ∗
        (□ (∀ k : w64, ⌜S (uint.nat k) ≠ none⌝ -∗ U -∗ Rm k -∗ False)) ∗ snapDirRawM R sd γd img Rm M E ∗ U) ⊢
        ⌜∃ (k : w64) (D'' : Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D'⌝) := by
    intro j D' hj
    iintro ⟨#Hsv, #Hdet, #Hnr, Hraw, HU⟩
    icases Hsv $$ %j %D' %hj with ⟨%k, %hk, #Hs, #Hi⟩
    icases snapDirRawM_saved R sd γd img Rm M E k U $$ [] HU Hs Hraw with ⟨-, -, %D'', ⟨%hE, %hM⟩, #Hi''⟩
    · iintro HU HR
      have hne : S (uint.nat k) ≠ none := by rw [hk, hj]; simp
      iapply Hnr $$ %k %hne HU HR
    ihave %he := Hdet $$ %k %D'' %D' Hi'' Hi
    ipureintro; exact ⟨k, D'', hk, hE, hM, he⟩
  have hall : iprop((□ (∀ (j : Nat) (D' : Data), ⌜S j = some D'⌝ →
          ∃ k : w64, ⌜uint.nat k = j⌝ ∗ snapSaved γd k ∗ □ img k D')) ∗
        (□ (∀ (k : w64) (D1 D2 : Data), img k D1 -∗ img k D2 -∗ ⌜eqD D1 D2⌝)) ∗
        (□ (∀ k : w64, ⌜S (uint.nat k) ≠ none⌝ -∗ U -∗ Rm k -∗ False)) ∗ snapDirRawM R sd γd img Rm M E ∗ U) ⊢
      ⌜∀ (j : Nat) (D' : Data), S j = some D' →
        ∃ (k : w64) (D'' : Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D'⌝ := by
    refine (BI.forall_intro fun (j : Nat) => BI.forall_intro fun (D' : Data) => ?_).trans
      ((BI.forall_mono fun _ => BI.pure_forall.2).trans BI.pure_forall.2)
    by_cases hj : S j = some D'
    · exact (hone j D' hj).trans (BI.pure_mono fun h _ => h)
    · iintro -; ipureintro; intro h; exact absurd h hj
  iintro #Hsv #Hdet #Hnr HU Hraw
  icases (BI.and_intro hall .rfl) $$ [Hraw HU] with ⟨%h, ⟨-, -, -, Hraw, HU⟩⟩
  · iframe Hsv Hdet Hnr Hraw HU
  iframe Hraw HU
  ipureintro; exact h

/-- (I-S, D64) **Extract the monotone floor bound `uint.nat i ≤ f` into `snapDirRawM`'s removal row** without
consuming `monoNatAuthOwn γf 1 f`. -/
theorem snapDirRawM_rm_monoNat (R : Roots) (sd : GoString) (γd γf : GName) (f : Nat)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF)
    (M : GMap w64 Data) (E : GMap w64 Unit) :
    ⊢ □ (∀ k, Rm k -∗ monoNatLbOwn (GF := GF) γf (uint.nat k)) -∗
      monoNatAuthOwn (GF := GF) γf 1 f -∗
      snapDirRawM R sd γd img Rm M E -∗
      monoNatAuthOwn (GF := GF) γf 1 f ∗
      snapDirRawM R sd γd img (fun k => iprop(Rm k ∗ ⌜uint.nat k ≤ f⌝)) M E := by
  iintro #HrmF Hauth H
  iunfold snapDirRawM at H
  icases H with ⟨%J, %h, %F, Hd, Ht, Ha, %hF, HM, HF, #HE, #HR⟩
  by_cases hbad : ∃ i : w64, E !! i ≠ none ∧ M !! i = none ∧ ¬ (uint.nat i ≤ f)
  · obtain ⟨i, hE, hM, hgt⟩ := hbad
    iexfalso
    have hEM : E !! i ≠ none ∧ M !! i = none := ⟨hE, hM⟩
    ihave Hri := HR $$ %i %hEM
    ihave #Hlb := HrmF $$ %i Hri
    ihave %hv := monoNatLbOwn_valid γf 1 f (uint.nat i) $$ Hauth Hlb
    ipureintro; omega
  · iframe Hauth
    iunfold snapDirRawM
    iexists J, h, F
    iframe Hd Ht Ha HM HF HE
    isplitr; · ipureintro; exact hF
    iintro !> %i %hi
    ihave Hri := HR $$ %i %hi
    iframe Hri
    ipureintro
    exact Classical.byContradiction fun hgt => hbad ⟨i, hi.1, hi.2, hgt⟩

end gdefs

end snapCrash
end EtcdGrove
end Perennial
