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
          ∃ (k : w64) (V : Data), ⌜uint.nat k = j ∧ ∀ D0, eqD D0 V → eqD D0 D'⌝ ∗ snapSaved γd k ∗ □ img k V) -∗
      □ (∀ (k : w64) (D1 D2 : Data), img k D1 -∗ img k D2 -∗ ⌜eqD D1 D2⌝) -∗
      □ (∀ k : w64, ⌜S (uint.nat k) ≠ none⌝ -∗ U -∗ Rm k -∗ False) -∗ U -∗ snapDirRawM R sd γd img Rm M E -∗
      snapDirRawM R sd γd img Rm M E ∗ U ∗
        ⌜∀ (j : Nat) (D' : Data), S j = some D' →
          ∃ (k : w64) (D'' : Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D'⌝ := by
  have hone : ∀ (j : Nat) (D' : Data), S j = some D' →
      (iprop((□ (∀ (j : Nat) (D' : Data), ⌜S j = some D'⌝ →
          ∃ (k : w64) (V : Data), ⌜uint.nat k = j ∧ ∀ D0, eqD D0 V → eqD D0 D'⌝ ∗ snapSaved γd k ∗ □ img k V)) ∗
        (□ (∀ (k : w64) (D1 D2 : Data), img k D1 -∗ img k D2 -∗ ⌜eqD D1 D2⌝)) ∗
        (□ (∀ k : w64, ⌜S (uint.nat k) ≠ none⌝ -∗ U -∗ Rm k -∗ False)) ∗ snapDirRawM R sd γd img Rm M E ∗ U) ⊢
        ⌜∃ (k : w64) (D'' : Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D'⌝) := by
    intro j D' hj
    iintro ⟨#Hsv, #Hdet, #Hnr, Hraw, HU⟩
    icases Hsv $$ %j %D' %hj with ⟨%k, %V, ⟨%hk, %hrel⟩, #Hs, #Hi⟩
    icases snapDirRawM_saved R sd γd img Rm M E k U $$ [] HU Hs Hraw with ⟨-, -, %D'', ⟨%hE, %hM⟩, #Hi''⟩
    · iintro HU HR
      have hne : S (uint.nat k) ≠ none := by rw [hk, hj]; simp
      iapply Hnr $$ %k %hne HU HR
    ihave %he := Hdet $$ %k %D'' %V Hi'' Hi
    ipureintro; exact ⟨k, D'', hk, hE, hM, hrel _ he⟩
  have hall : iprop((□ (∀ (j : Nat) (D' : Data), ⌜S j = some D'⌝ →
          ∃ (k : w64) (V : Data), ⌜uint.nat k = j ∧ ∀ D0, eqD D0 V → eqD D0 D'⌝ ∗ snapSaved γd k ∗ □ img k V)) ∗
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

/-- (I-S; Data/K1 lead 34, ledger "store-held mode, (d)" step 3) **The raw directory pinned at its claim `(J, h)`**
(sealed): `snapDirRawM`'s body at a fixed claim, without the leftover probe file `snapTouchOwn h`, which the pin's
holder has. The directory's claim (`dirR`) stays with the rest of the row, so a crash ignores the pin. -/
@[no_expose] def snapDirRawPin (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) (J : Ino) (h : NamesH) : IProp GF :=
  iprop(∃ (F : GMap w64 Unit), dirR R sd J h ∗
    ghostMapAuth γd 1 E ∗ ⌜∀ i, F !! i ≠ none ↔ (E !! i = none ∧ M !! i = none)⌝ ∗
    ([∗map] i ↦ D ∈ M, fileOldG iprop(emp) (rootsIs R) sd img E i D) ∗
    ([∗map] i ↦ _x ∈ F, freeG iprop(emp) (rootsIs R) (snap.snapDBPath sd i)) ∗
    □ (∀ i, ⌜E !! i ≠ none⌝ → snapSaved γd i) ∗
    □ (∀ i, ⌜E !! i ≠ none ∧ M !! i = none⌝ → Rm i))

/-- (I-S; Data/K1 lead 34) **The raw row at the pin `S`**: unpinned (`snapDirRawM`), or pinned at `(J, h)`
(`snapDirRawPin`). -/
@[reducible] def rawRow (S : Option (Ino × NamesH)) (R : Roots) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) : IProp GF :=
  match S with
  | none => snapDirRawM R sd γd img Rm M E
  | some p => snapDirRawPin R sd γd img Rm M E p.1 p.2

/-- (Data/K1 lead 34) **Pinning the raw directory**: its claim's `(J, h)`, the leftover probe file out. -/
theorem snapDirRawM_pin (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) :
    snapDirRawM R sd γd img Rm M E ⊢ ∃ (J : Ino) (h : NamesH), snapDirRawPin R sd γd img Rm M E J h ∗ snapTouchOwn h := by
  iintro H
  iunfold snapDirRawM at H
  icases H with ⟨%J, %h, %F, Hd, Ht, Ha, %hF, HM, HF, #HE, #HR⟩
  iexists J, h
  iframe Ht
  iunfold snapDirRawPin
  iexists F
  iframe Hd Ha HM HF HE HR
  ipureintro; exact hF

/-- (Data/K1 lead 34) **Unpinning the raw directory**: the leftover probe file back at the claim's `h`. -/
theorem snapDirRawM_unpin (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) (J : Ino) (h : NamesH) :
    snapDirRawPin R sd γd img Rm M E J h ∗ snapTouchOwn h ⊢ snapDirRawM R sd γd img Rm M E := by
  iintro ⟨H, Ht⟩
  iunfold snapDirRawPin at H
  icases H with ⟨%F, Hd, Ha, %hF, HM, HF, #HE, #HR⟩
  iunfold snapDirRawM
  iexists J, h, F
  iframe Hd Ht Ha HM HF HE HR
  ipureintro; exact hF

/-- (Data/K1 lead 34) **The pinned directory's claim**: `dirR` at `(J, h)` out, and back at any `h'`. -/
theorem snapDirRawPin_acc (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) (J : Ino) (h : NamesH) :
    snapDirRawPin R sd γd img Rm M E J h ⊢
      dirR R sd J h ∗ ∀ h' : NamesH, dirR R sd J h' -∗ snapDirRawPin R sd γd img Rm M E J h' := by
  iintro H
  iunfold snapDirRawPin at H
  icases H with ⟨%F, Hd, Ha, %hF, HM, HF, #HE, #HR⟩
  iframe Hd
  iintro %h' Hd
  iunfold snapDirRawPin
  iexists F
  iframe Hd Ha HM HF HE HR
  ipureintro; exact hF

/-- (Data/K1 lead 34) The raw row, its pin forgotten: some claim pinned. -/
theorem rawRow_pin (S : Option (Ino × NamesH)) (R : Roots) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) :
    rawRow S R sd γd img Rm M E ⊢ ∃ (J : Ino) (h : NamesH), snapDirRawPin R sd γd img Rm M E J h := by
  rcases S with _ | ⟨J, h⟩
  · iintro H
    icases snapDirRawM_pin R sd γd img Rm M E $$ H with ⟨%J, %h, Hp, -⟩
    iexists J, h; iexact Hp
  · iintro H
    iexists J, h; iexact H

/-- (Data/K1 lead 34) `snapDirRawM_imgSplit` at the pin. -/
theorem snapDirRawPin_imgSplit (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) (J : Ino) (h : NamesH) :
    snapDirRawPin (GF := GF) R sd γd img Rm M E J h ⊣⊢
      snapDirRawPin R sd γd (fun _ _ => iprop(True)) Rm M E J h ∗ [∗map] i ↦ D ∈ M, □ img i D := by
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
    iunfold snapDirRawPin at H
    icases H with ⟨%F, Hd, Ha, %hF, HM, HF, #HE, #HR⟩
    icases hM.1 $$ HM with ⟨HM, Hi⟩
    iframe Hi
    iunfold snapDirRawPin
    iexists F
    iframe Hd Ha HM HF HE HR
    ipureintro; exact hF
  · iintro ⟨H, Hi⟩
    iunfold snapDirRawPin at H
    icases H with ⟨%F, Hd, Ha, %hF, HM, HF, #HE, #HR⟩
    ihave HM := hM.2 $$ [HM Hi]
    · iframe HM Hi
    iunfold snapDirRawPin
    iexists F
    iframe Hd Ha HM HF HE HR
    ipureintro; exact hF

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- (Data/K1 lead 34) The pinned raw directory is timeless (`snapDirRawM_timeless`). -/
instance snapDirRawPin_timeless (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) (J : Ino) (h : NamesH) [hi : ∀ i D, Timeless (img i D)]
    [hr : ∀ i, Timeless (Rm i)] :
    Timeless (snapDirRawPin (GF := GF) R sd γd img Rm M E J h) := by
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
  unfold snapDirRawPin
  infer_instance

/-- (Data/K1 lead 34) The raw row at any pin is timeless. -/
instance rawRow_timeless (S : Option (Ino × NamesH)) (R : Roots) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit)
    [hi : ∀ i D, Timeless (img i D)] [hr : ∀ i, Timeless (Rm i)] :
    Timeless (rawRow (GF := GF) S R sd γd img Rm M E) := by
  rcases S with _ | ⟨J, h⟩ <;> simp only [rawRow] <;> infer_instance

/-- (Data/K1 lead 34) `snapDirRawM_imgSplit` at any pin. -/
theorem rawRow_imgSplit (S : Option (Ino × NamesH)) (R : Roots) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) :
    rawRow (GF := GF) S R sd γd img Rm M E ⊣⊢
      rawRow S R sd γd (fun _ _ => iprop(True)) Rm M E ∗ [∗map] i ↦ D ∈ M, □ img i D := by
  rcases S with _ | ⟨J, h⟩
  · exact snapDirRawM_imgSplit R sd γd img Rm M E
  · exact snapDirRawPin_imgSplit R sd γd img Rm M E J h

/-- (Data/K1 lead 34) `snapDirRawM_monoRm` at the pin. -/
theorem snapDirRawPin_monoRm (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm Rm' : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) (J : Ino) (h : NamesH) :
    ⊢ □ (∀ i, Rm i -∗ Rm' i) -∗ snapDirRawPin R sd γd img Rm M E J h -∗ snapDirRawPin R sd γd img Rm' M E J h := by
  iintro #Hm H
  iunfold snapDirRawPin at H
  icases H with ⟨%F, Hd, Ha, %hF, HM, HF, #HE, #HR⟩
  iunfold snapDirRawPin
  iexists F
  iframe Hd Ha HM HF HE
  isplitr; · ipureintro; exact hF
  iintro !> %i %hi
  iapply Hm
  iapply HR $$ %i %hi

/-- (Data/K1 lead 34) `snapDirRawM_monoRm` at any pin. -/
theorem rawRow_monoRm (S : Option (Ino × NamesH)) (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm Rm' : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) :
    ⊢ □ (∀ i, Rm i -∗ Rm' i) -∗ rawRow S R sd γd img Rm M E -∗ rawRow S R sd γd img Rm' M E := by
  rcases S with _ | ⟨J, h⟩
  · exact snapDirRawM_monoRm R sd γd img Rm Rm' M E
  · exact snapDirRawPin_monoRm R sd γd img Rm Rm' M E J h

/-- (Data/K1 lead 34) `snapDirRawM_rm_monoNat` at the pin. -/
theorem snapDirRawPin_rm_monoNat (R : Roots) (sd : GoString) (γd γf : GName) (f : Nat)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF)
    (M : GMap w64 Data) (E : GMap w64 Unit) (J : Ino) (h : NamesH) :
    ⊢ □ (∀ k, Rm k -∗ monoNatLbOwn (GF := GF) γf (uint.nat k)) -∗
      monoNatAuthOwn (GF := GF) γf 1 f -∗
      snapDirRawPin R sd γd img Rm M E J h -∗
      monoNatAuthOwn (GF := GF) γf 1 f ∗
      snapDirRawPin R sd γd img (fun k => iprop(Rm k ∗ ⌜uint.nat k ≤ f⌝)) M E J h := by
  iintro #HrmF Hauth H
  iunfold snapDirRawPin at H
  icases H with ⟨%F, Hd, Ha, %hF, HM, HF, #HE, #HR⟩
  by_cases hbad : ∃ i : w64, E !! i ≠ none ∧ M !! i = none ∧ ¬ (uint.nat i ≤ f)
  · obtain ⟨i, hE, hM, hgt⟩ := hbad
    iexfalso
    have hEM : E !! i ≠ none ∧ M !! i = none := ⟨hE, hM⟩
    ihave Hri := HR $$ %i %hEM
    ihave #Hlb := HrmF $$ %i Hri
    ihave %hv := monoNatLbOwn_valid γf 1 f (uint.nat i) $$ Hauth Hlb
    ipureintro; omega
  · iframe Hauth
    iunfold snapDirRawPin
    iexists F
    iframe Hd Ha HM HF HE
    isplitr; · ipureintro; exact hF
    iintro !> %i %hi
    ihave Hri := HR $$ %i %hi
    iframe Hri
    ipureintro
    exact Classical.byContradiction fun hgt => hbad ⟨i, hi.1, hi.2, hgt⟩

/-- (Data/K1 lead 34) `snapDirRawM_rm_monoNat` at any pin. -/
theorem rawRow_rm_monoNat (S : Option (Ino × NamesH)) (R : Roots) (sd : GoString) (γd γf : GName) (f : Nat)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF)
    (M : GMap w64 Data) (E : GMap w64 Unit) :
    ⊢ □ (∀ k, Rm k -∗ monoNatLbOwn (GF := GF) γf (uint.nat k)) -∗
      monoNatAuthOwn (GF := GF) γf 1 f -∗
      rawRow S R sd γd img Rm M E -∗
      monoNatAuthOwn (GF := GF) γf 1 f ∗
      rawRow S R sd γd img (fun k => iprop(Rm k ∗ ⌜uint.nat k ≤ f⌝)) M E := by
  rcases S with _ | ⟨J, h⟩
  · exact snapDirRawM_rm_monoNat R sd γd γf f img Rm M E
  · exact snapDirRawPin_rm_monoNat R sd γd γf f img Rm M E J h

/-- (I-S; WAL lead 90) `snapDirRawM_refuteRm` at the pin: a frame `U` refuting every missing file's law leaves no
missing file, so the law is any `Rm'`; `U` comes back. -/
theorem snapDirRawPin_refuteRm (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm Rm' : w64 → IProp GF) (U : IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) (J : Ino) (h : NamesH) :
    ⊢ □ (∀ i, U -∗ Rm i -∗ False) -∗ U -∗ snapDirRawPin R sd γd img Rm M E J h -∗
      snapDirRawPin R sd γd img Rm' M E J h ∗ U := by
  iintro #Hnr HU H
  iunfold snapDirRawPin at H
  icases H with ⟨%F, Hd, Ha, %hF, HM, HF, #HE, #HR⟩
  by_cases hex : ∃ i, E !! i ≠ none ∧ M !! i = none
  · obtain ⟨i, hi⟩ := hex
    iexfalso
    iapply Hnr $$ HU
    iapply HR $$ %i %hi
  · iframe HU
    iunfold snapDirRawPin
    iexists F
    iframe Hd Ha HM HF HE
    isplitr; · ipureintro; exact hF
    iintro !> %i %hi
    exact absurd ⟨i, hi⟩ hex

/-- (I-S; WAL lead 90) `snapDirRawM_refuteRm` at any pin. -/
theorem rawRow_refuteRm (S : Option (Ino × NamesH)) (R : Roots) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF) (U : IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) :
    ⊢ □ (∀ i, U -∗ Rm i -∗ False) -∗ U -∗ rawRow S R sd γd img Rm M E -∗ rawRow S R sd γd img Rm' M E ∗ U := by
  rcases S with _ | ⟨J, h⟩
  · exact snapDirRawM_refuteRm R sd γd img Rm Rm' U M E
  · exact snapDirRawPin_refuteRm R sd γd img Rm Rm' U M E J h

/-- (Data/K1 lead 34) `snapDirRawM_savedE` at the pin. -/
theorem snapDirRawPin_savedE (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) (J : Ino) (h : NamesH) :
    ⊢ snapDirRawPin R sd γd img Rm M E J h -∗
      snapDirRawPin R sd γd img Rm M E J h ∗ □ (∀ i, ⌜E !! i ≠ none⌝ → snapSaved γd i) := by
  iintro H
  iunfold snapDirRawPin at H
  icases H with ⟨%F, Hd, Ha, %hF, HM, HF, #HE, #HR⟩
  isplitl
  · iunfold snapDirRawPin
    iexists F
    iframe Hd Ha HM HF HE HR
    ipureintro; exact hF
  · iexact HE

/-- (Data/K1 lead 34) `snapDirRawM_savedE` at any pin. -/
theorem rawRow_savedE (S : Option (Ino × NamesH)) (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) :
    ⊢ rawRow S R sd γd img Rm M E -∗
      rawRow S R sd γd img Rm M E ∗ □ (∀ i, ⌜E !! i ≠ none⌝ → snapSaved γd i) := by
  rcases S with _ | ⟨J, h⟩
  · exact snapDirRawM_savedE R sd γd img Rm M E
  · exact snapDirRawPin_savedE R sd γd img Rm M E J h

/-- (I-S; Data/K1 lead 35) **The raw row's saved-index authority, at any pin** (the row consumed). -/
theorem rawRow_auth (S : Option (Ino × NamesH)) (R : Roots) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) :
    rawRow S R sd γd img Rm M E ⊢ ghostMapAuth γd 1 E := by
  rcases S with _ | ⟨J, h⟩
  · unfold rawRow snapDirRawM
    iintro ⟨%J, %h, %F, -, -, Hauth, -⟩
    iexact Hauth
  · unfold rawRow snapDirRawPin
    iintro ⟨%F, -, Hauth, -⟩
    iexact Hauth

/-- (I-S; ledger d5730d0312c) **Removal facts converted under a frame, over a finite map's keys**: the stored facts at
the keys of `m`, each turned into `Rm'` by a step that reads and gives back `F` (a map's authority read against a
pin). -/
theorem rmKeys_frame {V : Type} (Rm Rm' : w64 → IProp GF) [∀ i, Persistent (Rm' i)] (F : IProp GF) :
    ∀ m : GMap w64 V, (□ (∀ i, ⌜m !! i ≠ none⌝ → Rm i)) ∗ □ (∀ i, F -∗ Rm i -∗ F ∗ Rm' i) ∗ F ⊢
      F ∗ □ (∀ i, ⌜m !! i ≠ none⌝ → Rm' i) := by
  refine GMap.map_ind ?_ ?_
  · iintro ⟨-, -, HF⟩
    iframe HF
    iintro !> %i %hi
    exact absurd (GMap.lookup_empty i) hi
  · intro k v m hk IH
    iintro ⟨#Hr, #Hm, HF⟩
    have hkk : (<[k := v]> m) !! k ≠ none := by rw [GMap.lookup_insert]; simp
    ihave #Hrk := Hr $$ %k %hkk
    icases Hm $$ %k HF Hrk with ⟨HF, #Hk'⟩
    icases IH $$ [HF] with ⟨HF, #HIH⟩
    · iframe HF Hm
      iintro !> %i %hi
      have hik : k ≠ i := fun e => by subst e; exact hi hk
      iapply Hr
      ipureintro; rw [GMap.lookup_insert_ne m v hik]; exact hi
    iframe HF
    iintro !> %i %hi
    by_cases hik : k = i
    · subst hik; iexact Hk'
    · iapply HIH
      ipureintro; rw [GMap.lookup_insert_ne m v hik] at hi; exact hi

/-- (I-S; ledger d5730d0312c) **`snapDirRawM_monoRm` under a frame**: the removal facts of the indices saved and gone
converted by a step that reads and gives back `F` (the born store's taken-index authority, `takeRowB`), the new facts
persistent. -/
theorem snapDirRawM_monoRmF (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm Rm' : w64 → IProp GF) [∀ i, Persistent (Rm' i)] (M : GMap w64 Data) (E : GMap w64 Unit) (F : IProp GF) :
    ⊢ □ (∀ i, F -∗ Rm i -∗ F ∗ Rm' i) -∗ F -∗ snapDirRawM R sd γd img Rm M E -∗
      F ∗ snapDirRawM R sd γd img Rm' M E := by
  iintro #Hm HFr H
  iunfold snapDirRawM at H
  icases H with ⟨%J, %h, %F', Hd, Ht, Ha, %hF, HM, HF, #HE, #HR⟩
  icases rmKeys_frame (fun i => iprop(⌜M !! i = none⌝ → Rm i)) (fun i => iprop(⌜M !! i = none⌝ → Rm' i)) F E
    $$ [HFr] with ⟨HFr, #HR'⟩
  · iframe HFr
    isplitr
    · iintro !> %i %hi %hm
      have hh : E !! i ≠ none ∧ M !! i = none := ⟨hi, hm⟩
      iapply HR $$ %i %hh
    iintro !> %i HFr Hr
    by_cases hm : M !! i = none
    · ihave Hri := Hr $$ %hm
      icases Hm $$ %i HFr Hri with ⟨HFr, #Hr'⟩
      iframe HFr
      iintro -; iexact Hr'
    · iframe HFr
      iintro %hm'; exact absurd hm' hm
  iframe HFr
  iunfold snapDirRawM
  iexists J, h, F'
  iframe Hd Ht Ha HM HF HE
  isplitr; · ipureintro; exact hF
  iintro !> %i %hi
  obtain ⟨hi1, hi2⟩ := hi
  iapply HR' $$ %i %hi1 %hi2

end gdefs

section pincore
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext] [go.BasicIntoValInj]
variable [sem : go.Semantics]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [nec : FsNoErrAll]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- (Data/K1 lead 34) **The pinned raw form crosses a crash** (`snapDirRawM_crash`'s proof: the old claim's probe file
is not read; the new generation's comes from the crash). -/
theorem snapDirRawPin_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (γd : GName)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) (J1 : Ino) (h1 : NamesH)
    (hJ : lookupH R V' sd = some (.dir J))
    (hD : ∀ x ∈ D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x))
    (hDt : ∀ x ∈ D, V'.now.entry J go!".touch" ≠ some (.file x)) :
    ⊢ snapDirRawPin (hG := ⟨G, L⟩) R sd γd img Rm M E J1 h1 -∗ osSharedInv (L := L) R -∗
      □ (∀ j, Rm j -∗ Rm' j) -∗ □ (∀ j Dt, img j Dt -∗ img' j Dt) -∗
      snapDirKeptF (hG := ⟨G, L⟩) R V' sd -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      dirOwnRawR (hG := ⟨G, L'⟩) R sd J V' -∗
      ([∗list] i ∈ snap.allW64, slotR (hG := ⟨G, L'⟩) R sd J V' i) ={⊤}=∗
      ∃ (D' : List Ino) (M' : GMap w64 Data), ⌜∀ i, M' !! i = keepM V' J E M i⌝ ∗
        snapDirRawM (hG := ⟨G, L'⟩) R sd γd img' Rm' M' E ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D' ++ D) tt V' := by
  iintro Hraw #Hsh #Hrm #Himg #Hk Hcr Hown Hslots
  ihave #HkJ : keptJ (hG := ⟨G, L⟩) R sd J $$ []
  · iunfold keptJ
    iintro !> %dq %j Hp
    iunfold snapDirKeptF at Hk
    ihave %h := Hk $$ Hp
    ipureintro; rw [hJ] at h; injection h with h; injection h with h; exact h.symm
  iunfold snapDirRawPin at Hraw
  icases Hraw with ⟨%F, Hd0, Ha, %hMF, HM, HF, #HEs, #HRm⟩
  imod dirCrash Q L L' D tt V' hV R J J1 sd h1 hJ ⊤ CoPset.subseteq_top $$ HkJ Hsh Hcr Hd0 Hown
    with ⟨-, Hcr, -, Hdn⟩
  ihave #HE : shEq (hG := ⟨G, L⟩) Q L L' tt V' R (rootsIs R) $$ []
  · iunfold shEq
    iintro !> %R0 %Dl Hr Hcr
    iunfold rootsIs at Hr
    icases Hr with %hr
    imodintro
    iframe Hcr
    ipureintro; exact hr
  imod bodyCrashM Q L L' D tt V' hV R J sd γd img img' Rm Rm' hJ hD hDt iprop(emp) (rootsIs R) M E F hMF $$
    HkJ Hsh HE Hrm Himg Hcr Ha HM HF HEs HRm Hslots
    with ⟨%D', %M', %F', %hM', Ha, %hMF', HM', HF', #HEs', #HRm', Htouch, Hcr⟩
  imodintro
  iexists D', M'
  iframe Hcr
  isplitr; · ipureintro; exact hM'
  iunfold snapDirRawM
  iexists J, namesOf V' J (.except snap.snapDirNames), F'
  iframe Hdn Htouch Ha HM' HF' HEs' HRm'
  ipureintro; exact hMF'

/-- (Data/K1 lead 34) **The raw row at any pin crosses a crash** (unpinned: `snapDirRawM_crash`; pinned:
`snapDirRawPin_crash`), into the new generation's unpinned row. -/
theorem rawRow_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (γd : GName)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) (S : Option (Ino × NamesH))
    (hJ : lookupH R V' sd = some (.dir J))
    (hD : ∀ x ∈ D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x))
    (hDt : ∀ x ∈ D, V'.now.entry J go!".touch" ≠ some (.file x)) :
    ⊢ rawRow (hG := ⟨G, L⟩) S R sd γd img Rm M E -∗ osSharedInv (L := L) R -∗
      □ (∀ j, Rm j -∗ Rm' j) -∗ □ (∀ j Dt, img j Dt -∗ img' j Dt) -∗
      snapDirKeptF (hG := ⟨G, L⟩) R V' sd -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      dirOwnRawR (hG := ⟨G, L'⟩) R sd J V' -∗
      ([∗list] i ∈ snap.allW64, slotR (hG := ⟨G, L'⟩) R sd J V' i) ={⊤}=∗
      ∃ (D' : List Ino) (M' : GMap w64 Data), ⌜∀ i, M' !! i = keepM V' J E M i⌝ ∗
        snapDirRawM (hG := ⟨G, L'⟩) R sd γd img' Rm' M' E ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D' ++ D) tt V' := by
  rcases S with _ | ⟨J1, h1⟩
  · exact snapDirRawM_crash Q L L' D tt V' hV R J sd γd img img' Rm Rm' M E hJ hD hDt
  · exact snapDirRawPin_crash Q L L' D tt V' hV R J sd γd img img' Rm Rm' M E J1 h1 hJ hD hDt

end pincore

end snapCrash
end EtcdGrove
end Perennial
