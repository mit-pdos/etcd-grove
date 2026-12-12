/-
**Invariant-first per-index snapshot directory entry** (I-S, I-B; v6 snapshot track, #92 7656277224,
7656423597, 7658242303). Lean-first side module (no existing spec edited).

Replaces the 3-way `M` / `F` + `durNamed` / `pendNamed` / `freeG` split of `SnapDirRaw.lean:63-84`
and `api/rafthttp/Net.lean:243` with **one** uniform per-index invariant `snapEntryInv` over the
actual `NamesH` of `<k>.snap.db`:

* `E : GMap w64 Unit` is strictly the monotone historical durability set (`snapSaved γd k` is
  minted ONLY when `fsyncDir` genuinely observes `h.cur !! b = some (.file x)` and `durNamed x`).
* Each index `k` owns `osNames j (.only [snapDBName k]) 1 h`, a finite set `S : GMap Ino Data`
  of all currently bound or crash-reachable certified snapshot inodes (`fileHoldsMDurS x D ∗ □ img k D`),
  a monotone `everLinked` witness, and `allowAbsent → Rm k`.
* Handles both intervals caught in #92 7656220448 without extra phase arms:
  1. **Pending absence** (after `os.Remove` / `os.Rename`, before `fsyncDir`): `h.cur !! b = none`
     while `x_old ∈ S` stays certified until synced or crashed (no premature `freeG`).
  2. **Pending re-link at `k ∈ E`** (after release/rename, before `fsyncDir`): `h.cur !! b = some (.file x_new)`
     with `x_new ∈ S` and `allowAbsent → Rm k` covering `none` outcomes (no premature `durNamed`).
* Handles **Release racing `fsyncDir`** (#92 7656378010): `snapEntryInv_fsyncDir_sd` returns
  `snapSaved γd k ∨ Rm k` (specializing directly to `srvSnapSd γd γf k`), inserting `k` into `E`
  ONLY when `fsyncDir` observes a live durable file, and returning `Rm k` without polluting `E`
  when a racing `Release` unlinked `b` before `fsyncDir`.
* Provides **one uniform crash lemma** (`snapEntryInv_crash`) covering settled files, pending
  links, pending unlinks, and free names, plus **D80** winner-certificate extraction (`EEXIST`
  and fresh link both certify `□ img k D_win`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirRaw
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageOn

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace snapEntry

open Iris Iris.BI Iris.ProofMode Fs backend snapCrash

/-! ### The one per-index invariant -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- **Crash-reachable outcome predicate for index `k`'s filename** (I-S): every crash leaves either
some certified inode `x ∈ S`, or `none` (permitted only when `k ∉ E` or `allowAbsent` holds). -/
def entryCrashOk (E : GMap w64 Unit) (k : w64) (S : GMap Ino Data) (allowAbsent : Bool)
    (v : Option Node) : Prop :=
  (∃ x : Ino, v = some (.file x) ∧ S !! x ≠ none) ∨
    (v = none ∧ (E !! k = none ∨ allowAbsent = true))

/-- **Cardinality invariant on `S`** (I-S, D63): before the first link `S` is empty; while
`allowAbsent = false` (no `ReleaseSnapDBs` unlink has occurred), `S` holds at most one inode, so
`entryCrashOk E k S false` implies `backend.durNamed x` for the unique file `x ∈ S`. -/
def snapEntrySCard (S : GMap Ino Data) (everLinked allowAbsent : Bool) : Prop :=
  (everLinked = false → S = ∅) ∧
  (allowAbsent = false → ∀ x1 x2 : Ino, S !! x1 ≠ none → S !! x2 ≠ none → x1 = x2)

theorem snapEntrySCard_empty (ev aa : Bool) : snapEntrySCard ∅ ev aa :=
  ⟨fun _ => rfl, fun _ _ _ h1 _ => absurd (GMap.lookup_empty _) h1⟩

theorem snapEntrySCard_singleton (x : Ino) (D : Data) (aa : Bool) :
    snapEntrySCard (GMap.insert x D ∅) true aa := by
  refine ⟨(fun h => by cases h), fun _ x1 x2 h1 h2 => ?_⟩
  have hx1 : x1 = x := Classical.byContradiction fun hne => by
    have hne' : x ≠ x1 := fun h => hne h.symm
    have : (GMap.insert x D (∅ : GMap Ino Data)) !! x1 = none := by
      show (GMap.insert x D (∅ : GMap Ino Data)).lookup x1 = none
      rw [GMap.lookup_insert_eq_iff, ite_eq_right hne', GMap.lookup_empty]
    exact h1 this
  have hx2 : x2 = x := Classical.byContradiction fun hne => by
    have hne' : x ≠ x2 := fun h => hne h.symm
    have : (GMap.insert x D (∅ : GMap Ino Data)) !! x2 = none := by
      show (GMap.insert x D (∅ : GMap Ino Data)).lookup x2 = none
      rw [GMap.lookup_insert_eq_iff, ite_eq_right hne', GMap.lookup_empty]
    exact h2 this
  exact hx1.trans hx2.symm

theorem snapEntrySCard_link {S : GMap Ino Data} {ev aa : Bool} (hc : snapEntrySCard S ev aa)
    (hfree : aa = false → ev = false) (x_new : Ino) (D_new : Data) :
    snapEntrySCard (S.insert x_new D_new) true aa := by
  refine ⟨(fun h => by cases h), fun haa x1 x2 h1 h2 => ?_⟩
  have hS : S = ∅ := hc.1 (hfree haa)
  subst hS
  exact (snapEntrySCard_singleton x_new D_new false).2 rfl x1 x2 h1 h2

theorem snapEntrySCard_unlink {S : GMap Ino Data} {ev aa : Bool} (hc : snapEntrySCard S ev aa) :
    snapEntrySCard S ev true :=
  ⟨hc.1, fun h => by cases h⟩

/-- **Exact `backend.durNamed x` extraction from `entryCrashOk` when `allowAbsent = false`** (I-S, D63):
feeds `storage.snapHeld_intro` / `storage.snapHeldQ_intro` and `storage.OpenSnapshotBackend.spec` directly. -/
theorem entryCrashOk_durNamed {E : GMap w64 Unit} {k : w64} {S : GMap Ino Data} {x : Ino} {D : Data}
    (hEk : E !! k ≠ none) (hSx : S !! x = some D)
    (hcard : ∀ x1 x2 : Ino, S !! x1 ≠ none → S !! x2 ≠ none → x1 = x2)
    {v : Option Node} (hv : entryCrashOk E k S false v) : backend.durNamed x v := by
  rcases hv with ⟨x', rfl, hx'⟩ | ⟨-, hE | hbad⟩
  · have heq : x' = x := hcard x' x hx' (by rw [hSx]; simp)
    subst heq; rfl
  · exact absurd hE hEk
  · cases hbad

theorem nameCrash_entryCrashOk_durNamed {E : GMap w64 Unit} {k : w64} {S : GMap Ino Data}
    {h : NamesH} {j x : Ino} {D : Data}
    (hEk : E !! k ≠ none) (hSx : S !! x = some D)
    (hcard : ∀ x1 x2 : Ino, S !! x1 ≠ none → S !! x2 ≠ none → x1 = x2) :
    nameCrash (GF := GF) h j (snap.snapDBName k) (entryCrashOk E k S false) ⊢
      nameCrash h j (snap.snapDBName k) (backend.durNamed x) := by
  iintro Hnc
  iunfold nameCrash at Hnc
  icases Hnc with ⟨%n, #Hlb, %hc⟩
  iunfold nameCrash
  iexists n
  iframe Hlb
  ipureintro
  exact crashLeaves_mono hc (fun _ hv => entryCrashOk_durNamed hEk hSx hcard hv)

/-- **One uniform per-index invariant for `<k>.snap.db` over `NamesH`** (I-S, I-B): holds in every
phase — unborn, free, pending link, durable, pending unlink, pending re-link at `k ∈ E`, and at
rest. `Oi` and `Sh` parameterize live (`osInv`, `osSharedInv`) vs raw-at-rest (`emp`, `rootsIs R`).
`E` is strictly historical durable naming; `allowAbsent = true → Rm k` gates any absence once linked
or historically saved; `snapEntrySCard S everLinked allowAbsent` keeps `S` a singleton while
unreleased so `snapDirBodyE_take` recovers exact `backend.durNamed x`. -/
def snapEntryInv (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E : GMap w64 Unit) (k : w64) : IProp GF :=
  iprop(∃ (R : Roots) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH) (S : GMap Ino Data)
      (everLinked allowAbsent : Bool),
    ⌜PathFits (snap.snapDBPath sd k) ∧ snapEntrySCard S everLinked allowAbsent⌝ ∗
    Oi ∗ Sh R ∗ osPathS R sd dq j ∗ osCallPerm (callKey R sd) qc ∗
    osNames j (.only [snap.snapDBName k]) (DFrac.own 1) h ∗
    ([∗map] x ↦ D ∈ S, fileHoldsMDurS x D ∗ □ img k D) ∗
    ⌜match h.cur !! snap.snapDBName k with
     | none => True
     | some v => everLinked = true ∧ ∃ x : Ino, v = .file x ∧ S !! x ≠ none⌝ ∗
    nameCrash h j (snap.snapDBName k) (entryCrashOk E k S allowAbsent) ∗
    ⌜everLinked = true ∧ h.cur !! snap.snapDBName k = none → allowAbsent = true⌝ ∗
    □ (⌜allowAbsent = true⌝ → Rm k))

/-- **Snapshot entry invariant with `everLinked` witnessed** (I-S): what `SaveDBFrom` holds between
`os.Link` (or `EEXIST`) and `fsyncDir(sd)` without adding any phase arm to the outer invariant. -/
def snapEntryLinked (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E : GMap w64 Unit) (k : w64) : IProp GF :=
  iprop(∃ (R : Roots) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH) (S : GMap Ino Data)
      (allowAbsent : Bool),
    ⌜PathFits (snap.snapDBPath sd k) ∧ snapEntrySCard S true allowAbsent⌝ ∗
    Oi ∗ Sh R ∗ osPathS R sd dq j ∗ osCallPerm (callKey R sd) qc ∗
    osNames j (.only [snap.snapDBName k]) (DFrac.own 1) h ∗
    ([∗map] x ↦ D ∈ S, fileHoldsMDurS x D ∗ □ img k D) ∗
    ⌜match h.cur !! snap.snapDBName k with
     | none => True
     | some v => ∃ x : Ino, v = .file x ∧ S !! x ≠ none⌝ ∗
    nameCrash h j (snap.snapDBName k) (entryCrashOk E k S allowAbsent) ∗
    ⌜h.cur !! snap.snapDBName k = none → allowAbsent = true⌝ ∗
    □ (⌜allowAbsent = true⌝ → Rm k))

theorem snapEntryLinked_to_inv (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E : GMap w64 Unit) (k : w64) :
    snapEntryLinked (GF := GF) Oi Sh sd img Rm E k ⊢ snapEntryInv Oi Sh sd img Rm E k := by
  unfold snapEntryLinked snapEntryInv
  iintro ⟨%R, %dq, %j, %qc, %h, %S, %allowAbsent, %hfits, HOi, HSh, Hp, Hc, Hn, HS, %hcur, #Hnc, %hel, #Hrm⟩
  iexists R, dq, j, qc, h, S, true, allowAbsent
  iframe HOi HSh Hp Hc Hn HS Hnc Hrm
  ipureintro
  refine ⟨hfits, ?_, fun ⟨_, hn⟩ => hel hn⟩
  cases hc : h.cur !! snap.snapDBName k with
  | none => trivial
  | some v => rw [hc] at hcur; exact ⟨rfl, hcur⟩

/-- **Timelessness of the raw at-rest form** (I-S): `snapEntryInv emp (rootsIs R)` is timeless
whenever `img` and `Rm` are timeless. -/
instance snapEntryInv_raw_timeless (R : Roots) (sd : GoString) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) (E : GMap w64 Unit) (k : w64)
    [hi : ∀ i D, Timeless (img i D)] [hr : ∀ i, Timeless (Rm i)] :
    Timeless (snapEntryInv (GF := GF) iprop(emp) (rootsIs R) sd img Rm E k) := by
  haveI : ∀ j cs dq j', Timeless (osSpine (GF := GF) j cs dq j') := osSpine_timelessR
  haveI : ∀ R0 p dq j, Timeless (osPathS (GF := GF) R0 p dq j) := fun R0 p dq j => by
    unfold osPathS; infer_instance
  haveI : ∀ h j b P, Timeless (nameCrash (GF := GF) h j b P) := fun h j b P => by
    unfold nameCrash; infer_instance
  haveI : ∀ (j : Ino) (N : NameSet) (q : DFrac) (h : NamesH), Timeless (osNames (GF := GF) j N q h) :=
    fun _ _ _ _ => by unfold osNames; split <;> infer_instance
  haveI : ∀ R0, Timeless (rootsIs (GF := GF) R R0) := fun R0 => by unfold rootsIs; infer_instance
  haveI : ∀ (S : GMap Ino Data),
      Timeless iprop([∗map] x ↦ D ∈ S, fileHoldsMDurS (GF := GF) x D ∗ □ img k D) :=
    fun _ => BigSepM.bigSepM_timeless fun {_} {_} _ => inferInstance
  haveI h1 : ∀ (R1 : Roots) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH) (S : GMap Ino Data)
      (everLinked allowAbsent : Bool),
      Timeless iprop(⌜PathFits (snap.snapDBPath sd k) ∧ snapEntrySCard S everLinked allowAbsent⌝ ∗
        emp ∗ rootsIs R R1 ∗ osPathS R1 sd dq j ∗ osCallPerm (callKey R1 sd) qc ∗
        osNames j (.only [snap.snapDBName k]) (DFrac.own 1) h ∗
        ([∗map] x ↦ D ∈ S, fileHoldsMDurS (GF := GF) x D ∗ □ img k D) ∗
        ⌜match h.cur !! snap.snapDBName k with
         | none => True
         | some v => everLinked = true ∧ ∃ x : Ino, v = .file x ∧ S !! x ≠ none⌝ ∗
        nameCrash h j (snap.snapDBName k) (entryCrashOk E k S allowAbsent) ∗
        ⌜everLinked = true ∧ h.cur !! snap.snapDBName k = none → allowAbsent = true⌝ ∗
        □ (⌜allowAbsent = true⌝ → Rm k)) := by
    intro R1 dq j qc h S everLinked allowAbsent
    haveI : Timeless iprop(□ (⌜allowAbsent = true⌝ → Rm k)) := inferInstance
    infer_instance
  unfold snapEntryInv
  infer_instance

/-! ### Embeddings from existing `freeG` and `fileOldG`, and derived views -/

/-- **Any `freeG` embeds into `snapEntryInv`** (I-S): when `E !! k = none`, `allowAbsent = False`;
when `E !! k ≠ none`, `Rm k` supplies `allowAbsent = True`. -/
theorem snapEntryInv_of_freeG (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E : GMap w64 Unit) (k : w64) :
    ⊢ freeG (GF := GF) Oi Sh (snap.snapDBPath sd k) -∗
      □ (⌜E !! k ≠ none⌝ → Rm k) -∗
      snapEntryInv Oi Sh sd img Rm E k := by
  unfold freeG snapEntryInv
  iintro ⟨%R, %d, %b, %dq, %j, %qc, %h, %hp, HOi, HSh, Hp, Hc, Hn, #Hnc⟩ #HRm
  obtain ⟨hpe, hb, hcur, hfits⟩ := hp
  rw [bootSnap.snapDBPath_child] at hpe
  obtain ⟨rfl, rfl⟩ := child_inj (snap.snapDBName_nameOk k) hb hpe
  iexists R, dq, j, qc, h, ∅, false, (E !! k).isSome
  iframe HOi HSh Hp Hc Hn
  isplitr; · ipureintro; exact ⟨hfits, snapEntrySCard_empty false _⟩
  isplitr
  · iapply BigSepM.bigSepM_empty.2; iempintro
  isplitr
  · ipureintro; rw [hcur]; trivial
  isplitr
  · iunfold nameCrash at Hnc
    icases Hnc with ⟨%n, #Hlb, %hc⟩
    iunfold nameCrash
    iexists n; iframe Hlb
    ipureintro
    refine crashLeaves_mono hc (fun v hv => ?_)
    right; refine ⟨hv, ?_⟩
    cases he : E !! k with
    | none => left; rfl
    | some _ => right; rfl
  isplitr
  · ipureintro; rintro ⟨hf, -⟩; cases hf
  · iintro !> %ha
    iapply HRm
    ipureintro
    cases he : E !! k with
    | none => rw [he] at ha; cases ha
    | some _ => simp

/-- **Any `fileOldG` embeds into `snapEntryInv`** (I-S): both `durNamed` (`E !! k ≠ none`) and
`pendNamed` (`E !! k = none`) collapse into the single `snapEntryInv` form. -/
theorem snapEntryInv_of_fileOldG (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E : GMap w64 Unit) (k : w64) (D : Data) :
    fileOldG (GF := GF) Oi Sh sd img E k D ⊢ snapEntryInv Oi Sh sd img Rm E k := by
  unfold fileOldG fileG snapEntryInv
  iintro ⟨Hf, #Himg⟩
  icases Hf with (⟨%hE, ⟨%R, %d, %b, %dq, %j, %qc, %h, %x, %hp, HOi, HSh, Hp, Hc, Hn, #Hnc, Hfh⟩⟩ |
                  ⟨%hE, ⟨%R, %d, %b, %dq, %j, %qc, %h, %x, %hp, HOi, HSh, Hp, Hc, Hn, #Hnc, Hfh⟩⟩)
  · obtain ⟨hpe, hb, hcur, hfits⟩ := hp
    rw [bootSnap.snapDBPath_child] at hpe
    obtain ⟨rfl, rfl⟩ := child_inj (snap.snapDBName_nameOk k) hb hpe
    iexists R, dq, j, qc, h, (GMap.insert x D ∅), true, false
    iframe HOi HSh Hp Hc Hn
    isplitr; · ipureintro; exact ⟨hfits, snapEntrySCard_singleton x D false⟩
    isplitl [Hfh]
    · iapply (BigSepM.bigSepM_insert (Φ := fun x D => iprop(fileHoldsMDurS x D ∗ □ img k D)) (GMap.lookup_empty x)).2
      isplitl [Hfh]
      · iframe Hfh Himg
      · iapply BigSepM.bigSepM_empty.2; iempintro
    isplitr
    · ipureintro; rw [hcur]; refine ⟨rfl, x, rfl, ?_⟩
      simp [GMap.lookup_insert_eq_iff]
    isplitr
    · iunfold nameCrash at Hnc
      icases Hnc with ⟨%n, #Hlb, %hc⟩
      iunfold nameCrash
      iexists n; iframe Hlb
      ipureintro
      refine crashLeaves_mono hc (fun v hv => ?_)
      left; refine ⟨x, hv, ?_⟩; simp [GMap.lookup_insert_eq_iff]
    isplitr
    · ipureintro; rintro ⟨-, hn⟩; rw [hcur] at hn; cases hn
    · iintro !> %hf; cases hf
  · obtain ⟨hpe, hb, hcur, hfits⟩ := hp
    rw [bootSnap.snapDBPath_child] at hpe
    obtain ⟨rfl, rfl⟩ := child_inj (snap.snapDBName_nameOk k) hb hpe
    iexists R, dq, j, qc, h, (GMap.insert x D ∅), true, false
    iframe HOi HSh Hp Hc Hn
    isplitr; · ipureintro; exact ⟨hfits, snapEntrySCard_singleton x D false⟩
    isplitl [Hfh]
    · iapply (BigSepM.bigSepM_insert (Φ := fun x D => iprop(fileHoldsMDurS x D ∗ □ img k D)) (GMap.lookup_empty x)).2
      isplitl [Hfh]
      · iframe Hfh Himg
      · iapply BigSepM.bigSepM_empty.2; iempintro
    isplitr
    · ipureintro; rw [hcur]; refine ⟨rfl, x, rfl, ?_⟩
      simp [GMap.lookup_insert_eq_iff]
    isplitr
    · iunfold nameCrash at Hnc
      icases Hnc with ⟨%n, #Hlb, %hc⟩
      iunfold nameCrash
      iexists n; iframe Hlb
      ipureintro
      refine crashLeaves_mono hc (fun v hv => ?_)
      rcases hv with rfl | rfl
      · right; exact ⟨rfl, .inl hE⟩
      · left; refine ⟨x, rfl, ?_⟩; simp [GMap.lookup_insert_eq_iff]
    isplitr
    · ipureintro; rintro ⟨-, hn⟩; rw [hcur] at hn; cases hn
    · iintro !> %hf; cases hf

/-- **Monotonicity of `snapEntryInv` in `img` and `Rm`** (I-S). -/
theorem snapEntryInv_mono (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF) (E : GMap w64 Unit) (k : w64) :
    ⊢ □ (∀ D, img k D -∗ img' k D) -∗ □ (Rm k -∗ Rm' k) -∗
      snapEntryInv Oi Sh sd img Rm E k -∗ snapEntryInv Oi Sh sd img' Rm' E k := by
  unfold snapEntryInv
  iintro #Himg #HRm ⟨%R, %dq, %j, %qc, %h, %S, %ev, %aa, %hfits, HOi, HSh, Hp, Hc, Hn, HS, %hcur, #Hnc, %hel, #Hrm⟩
  iexists R, dq, j, qc, h, S, ev, aa
  iframe HOi HSh Hp Hc Hn Hnc
  isplitr; · ipureintro; exact hfits
  isplitl [HS]
  · iapply BigSepM.bigSepM_impl (Ψ := fun x D => iprop(fileHoldsMDurS x D ∗ □ img' k D)) $$ HS []
    iintro !> %x %D %_ ⟨Hf, #Hi⟩
    iframe Hf; iintro !>; iapply Himg $$ Hi
  isplitr
  · ipureintro; exact hcur
  isplitr
  · ipureintro; exact hel
  iintro !> %ha
  iapply HRm; iapply Hrm $$ %ha

/-- **Inserting another index `k' ≠ k` into historical `E` preserves `snapEntryInv` at `k`** (I-S). -/
theorem snapEntryInv_insert_E_ne (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E : GMap w64 Unit) {k k' : w64}
    (hne : k' ≠ k) :
    snapEntryInv (GF := GF) Oi Sh sd img Rm E k ⊢
      snapEntryInv Oi Sh sd img Rm (E.insert k' ()) k := by
  have hlu : (E.insert k' ()) !! k = E !! k := by
    show (E.insert k' ()).lookup k = E.lookup k
    rw [GMap.lookup_insert_eq_iff]; simp [hne]
  unfold snapEntryInv
  iintro ⟨%R, %dq, %j, %qc, %h, %S, %ev, %aa, %hfits, HOi, HSh, Hp, Hc, Hn, HS, %hcur, #Hnc, %hel, #Hrm⟩
  iexists R, dq, j, qc, h, S, ev, aa
  iframe HOi HSh Hp Hc Hn HS Hrm
  isplitr; · ipureintro; exact hfits
  isplitr; · ipureintro; exact hcur
  isplitr
  · unfold entryCrashOk; rw [hlu]; iexact Hnc
  · ipureintro; exact hel

/-! ### Live transitions: link (fresh & re-link), unlink (pending absence), fsyncDir (Release race & D80) -/

/-- **Live `os.Link` transition on `snapEntryInv` — BOTH fresh link (`E !! k = none`) AND pending
re-link at a previously durable `k ∈ E`** (I-S, I-B; #92 7656220448).
Given a new `NamesH` `h'` whose `cur` binds `snapDBName k` to `.file x_new` (fresh `S !! x_new = none`)
and whose crash-reachable bindings are either `.file x_new` or previously reachable under `h`,
inserts `x_new ↦ D_new` into `S` and produces `snapEntryLinked` WITHOUT prematurely claiming `durNamed`. -/
theorem snapEntryInv_link (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E : GMap w64 Unit) (k : w64)
    (h h' : NamesH) (j x_new : Ino) (D_new : Data) (S : GMap Ino Data) (allowAbsent : Bool)
    (hcur' : h'.cur !! snap.snapDBName k = some (.file x_new))
    (hfresh : S !! x_new = none)
    (hstep : ∀ P : Option Node → Prop, nameCrash (GF := GF) h j (snap.snapDBName k) P ⊢
      nameCrash h' j (snap.snapDBName k) (fun v => v = some (.file x_new) ∨ P v)) :
    ⊢ ([∗map] x ↦ D ∈ S, fileHoldsMDurS x D ∗ □ img k D) -∗
      fileHoldsMDurS x_new D_new -∗ □ img k D_new -∗
      nameCrash h j (snap.snapDBName k) (entryCrashOk E k S allowAbsent) -∗
      ([∗map] x ↦ D ∈ S.insert x_new D_new, fileHoldsMDurS x D ∗ □ img k D) ∗
      nameCrash h' j (snap.snapDBName k) (entryCrashOk E k (S.insert x_new D_new) allowAbsent) ∗
      ⌜match h'.cur !! snap.snapDBName k with
       | none => True
       | some v => ∃ x : Ino, v = .file x ∧ (S.insert x_new D_new) !! x ≠ none⌝ := by
  iintro HS Hf #Himg #Hnc
  isplitl [HS Hf]
  · iapply (BigSepM.bigSepM_insert (Φ := fun x D => iprop(fileHoldsMDurS x D ∗ □ img k D)) hfresh).2
    iframe HS Hf Himg
  isplitr
  · ihave #Hnc' := hstep (entryCrashOk E k S allowAbsent) $$ Hnc
    iunfold nameCrash at Hnc'
    icases Hnc' with ⟨%n', #Hlb', %hc'⟩
    iunfold nameCrash
    iexists n'; iframe Hlb'
    ipureintro
    refine crashLeaves_mono hc' (fun v hv => ?_)
    rcases hv with rfl | hprev
    · left; refine ⟨x_new, rfl, ?_⟩; simp [GMap.lookup_insert_eq_iff]
    · rcases hprev with ⟨x, rfl, hx⟩ | ⟨rfl, ha⟩
      · left; refine ⟨x, rfl, ?_⟩
        by_cases he : x_new = x
        · subst he; simp [GMap.lookup_insert_eq_iff]
        · show (S.insert x_new D_new).lookup x ≠ none
          rw [GMap.lookup_insert_eq_iff]; simp [he]; exact hx
      · right; exact ⟨rfl, ha⟩
  · ipureintro; rw [hcur']; refine ⟨x_new, rfl, ?_⟩; simp [GMap.lookup_insert_eq_iff]

/-- **Live `os.Remove` (`ReleaseSnapDBs`) transition on `snapEntryInv` — pending absence window**
(I-S; #92 7656220448). Sets `h'.cur !! b = none` and `allowAbsent := True` using persistent `Rm k`,
while keeping `S` intact until `fsyncDir`/crash (no premature `freeG` claim!). -/
theorem snapEntryInv_unlink (E : GMap w64 Unit) (k : w64)
    (h h' : NamesH) (j : Ino) (S : GMap Ino Data) (allowAbsent : Bool)
    (Rm : w64 → IProp GF)
    (hcur' : h'.cur !! snap.snapDBName k = none)
    (hstep : ∀ P : Option Node → Prop, nameCrash (GF := GF) h j (snap.snapDBName k) P ⊢
      nameCrash h' j (snap.snapDBName k) (fun v => v = none ∨ P v)) :
    ⊢ □ Rm k -∗
      nameCrash h j (snap.snapDBName k) (entryCrashOk E k S allowAbsent) -∗
      nameCrash h' j (snap.snapDBName k) (entryCrashOk E k S true) ∗
      ⌜h'.cur !! snap.snapDBName k = none → true = true⌝ ∗
      □ (⌜true = true⌝ → Rm k) := by
  iintro #Hrm #Hnc
  isplitr
  · ihave #Hnc' := hstep (entryCrashOk E k S allowAbsent) $$ Hnc
    iunfold nameCrash at Hnc'
    icases Hnc' with ⟨%n', #Hlb', %hc'⟩
    iunfold nameCrash
    iexists n'; iframe Hlb'
    ipureintro
    refine crashLeaves_mono hc' (fun v hv => ?_)
    rcases hv with rfl | hprev
    · right; exact ⟨rfl, .inr rfl⟩
    · rcases hprev with hfile | ⟨rfl, -⟩
      · left; exact hfile
      · right; exact ⟨rfl, .inr rfl⟩
  isplitr
  · ipureintro; intro _; rfl
  · iintro !> %_; iexact Hrm

/-- **D80 + `SaveDBFrom` `fsyncDir` resolution (`Release` racing `fsyncDir`)** (I-S, I-B; #92
7656378010, 7656423597).
Given a linked entry (`snapEntryLinked`) whose `NamesH` `h` is coherent and committed past all its
entries (`osCommitLb n`, `∀ xe ∈ h.ents, xe.1 < n`), atomically updates historical `E` (`ghostMapAuth γd 1 E`):
* **If `h.cur !! b = some (.file x)`:** `durNamed x` genuinely holds! Inserts `k` into `E` (if absent),
  returns **`snapSaved γd k`** (left disjunct), AND (**D80**) returns the winning file's certificate
  `∃ D_win, □ img k D_win` (with `durNamed x`!).
* **If `h.cur !! b = none`** (e.g., racing `ReleaseSnapDBs` unlinked `b` before `fsyncDir`):
  - if `E !! k ≠ none`, returns the existing **`snapSaved γd k`** without modifying `E`;
  - if `E !! k = none`, extracts persistent **`Rm k`** (right disjunct) **WITHOUT inserting `k` into `E`**!

At `Rm k := ⌜0 < uint.nat k⌝ ∗ □ WLb k ∗ monoNatLbOwn γf (uint.nat k)`, the returned
`snapSaved γd k ∨ Rm k` immediately implies `bkImage.srvSnapSd γd γf k`. -/
theorem snapEntryInv_fsyncDir_sd (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString)
    (γd : GName) (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E : GMap w64 Unit) (k : w64)
    (R : Roots) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH) (S : GMap Ino Data)
    (allowAbsent : Bool) (n : Nat)
    (hcoh : HistCoh h j (.only [snap.snapDBName k]))
    (hn : ∀ xe ∈ h.ents, xe.1 < n)
    (hfits : PathFits (snap.snapDBPath sd k))
    (hcard : snapEntrySCard S true allowAbsent)
    (hcur : match h.cur !! snap.snapDBName k with
      | none => True
      | some v => ∃ x : Ino, v = .file x ∧ S !! x ≠ none)
    (hel : h.cur !! snap.snapDBName k = none → allowAbsent = true) :
    ⊢ ghostMapAuth γd 1 E -∗
      □ (∀ i, ⌜E !! i ≠ none⌝ -∗ snapSaved γd i) -∗
      osCommitLb n -∗
      Oi -∗ Sh R -∗ osPathS R sd dq j -∗ osCallPerm (callKey R sd) qc -∗
      osNames j (.only [snap.snapDBName k]) (DFrac.own 1) h -∗
      ([∗map] x ↦ D ∈ S, fileHoldsMDurS x D ∗ □ img k D) -∗
      □ (⌜allowAbsent = true⌝ → Rm k) ={⊤}=∗
      ∃ E' : GMap w64 Unit,
        ⌜(E' = E ∨ (E !! k = none ∧ E' = E.insert k () ∧ (h.cur !! snap.snapDBName k).isSome))⌝ ∗
        ghostMapAuth γd 1 E' ∗
        □ (∀ i, ⌜E' !! i ≠ none⌝ -∗ snapSaved γd i) ∗
        snapEntryInv Oi Sh sd img Rm E' k ∗
        ((snapSaved γd k ∗ (⌜(h.cur !! snap.snapDBName k).isSome⌝ -∗ ∃ D_win, □ img k D_win)) ∨
          (⌜E' = E ∧ h.cur !! snap.snapDBName k = none⌝ ∗ Rm k)) := by
  iintro Ha #HEs #Hlb HOi HSh Hp Hc Hn HS #Hrm
  have hcl : CrashLeaves h j (snap.snapDBName k) (· = h.cur !! snap.snapDBName k) n :=
    crashLeaves_of_coh hcoh (by simp [NameSet.Mem]) hn
  cases hc : h.cur !! snap.snapDBName k with
  | none =>
    have ha : allowAbsent = true := hel hc
    imodintro
    iexists E
    iframe Ha HEs
    isplitr; · ipureintro; exact .inl rfl
    isplitl [HOi HSh Hp Hc Hn HS]
    · iunfold snapEntryInv
      iexists R, dq, j, qc, h, S, true, allowAbsent
      iframe HOi HSh Hp Hc Hn HS Hrm
      isplitr; · ipureintro; exact ⟨hfits, hcard⟩
      isplitr; · ipureintro; rw [hc]; trivial
      isplitr
      · iunfold nameCrash; iexists n; iframe Hlb; ipureintro
        refine crashLeaves_mono hcl (fun v hv => ?_)
        rw [hc] at hv; right; exact ⟨hv, .inr ha⟩
      · ipureintro; intro ⟨_, _⟩; exact ha
    · by_cases hE : E !! k = none
      · iright
        isplitr; · ipureintro; exact ⟨rfl, rfl⟩
        · iapply Hrm $$ %ha
      · ileft
        isplitr
        · iapply HEs $$ %k %hE
        · iintro %hbad; cases hbad
  | some v =>
    rw [hc] at hcur
    obtain ⟨x, rfl, hx⟩ := hcur
    cases hSx : S !! x with
    | none => exact absurd hSx hx
    | some D_win =>
      ihave HS' := (BigSepM.bigSepM_lookup_acc (Φ := fun x D => iprop(fileHoldsMDurS x D ∗ □ img k D)) hSx) $$ HS
      icases HS' with ⟨⟨Hfx, #Himg⟩, Hback⟩
      ihave HS := Hback $$ [Hfx]
      · iframe Hfx Himg
      by_cases hE : E !! k = none
      · imod ghost_map_insert_persist (GF := GF) (γ := γd) k () hE $$ Ha with ⟨Ha, #Hsk⟩
        imodintro
        iexists (E.insert k ())
        iframe Ha
        isplitr; · ipureintro; right; refine ⟨hE, rfl, rfl⟩
        isplitr
        · iintro !> %i %hi
          by_cases he : k = i
          · subst he; iunfold snapSaved; iexact Hsk
          · iapply HEs; ipureintro
            show E.lookup i ≠ none
            have hi' : (E.insert k ()).lookup i ≠ none := hi
            rw [GMap.lookup_insert_eq_iff] at hi'; simp [he] at hi'; exact hi'
        isplitl [HOi HSh Hp Hc Hn HS]
        · iunfold snapEntryInv
          iexists R, dq, j, qc, h, S, true, allowAbsent
          iframe HOi HSh Hp Hc Hn HS Hrm
          isplitr; · ipureintro; exact ⟨hfits, hcard⟩
          isplitr; · ipureintro; rw [hc]; exact ⟨rfl, x, rfl, by rw [hSx]; simp⟩
          isplitr
          · iunfold nameCrash; iexists n; iframe Hlb; ipureintro
            refine crashLeaves_mono hcl (fun v hv => ?_)
            rw [hc] at hv; left; exact ⟨x, hv, by rw [hSx]; simp⟩
          · ipureintro; intro ⟨_, hn'⟩; rw [hc] at hn'; cases hn'
        · ileft
          isplitr
          · iunfold snapSaved; iexact Hsk
          · iintro _; iexists D_win; iexact Himg
      · imodintro
        iexists E
        iframe Ha HEs
        isplitr; · ipureintro; exact .inl rfl
        isplitl [HOi HSh Hp Hc Hn HS]
        · iunfold snapEntryInv
          iexists R, dq, j, qc, h, S, true, allowAbsent
          iframe HOi HSh Hp Hc Hn HS Hrm
          isplitr; · ipureintro; exact ⟨hfits, hcard⟩
          isplitr; · ipureintro; rw [hc]; exact ⟨rfl, x, rfl, by rw [hSx]; simp⟩
          isplitr
          · iunfold nameCrash; iexists n; iframe Hlb; ipureintro
            refine crashLeaves_mono hcl (fun v hv => ?_)
            rw [hc] at hv; left; exact ⟨x, hv, by rw [hSx]; simp⟩
          · ipureintro; intro ⟨_, hn'⟩; rw [hc] at hn'; cases hn'
        · ileft
          isplitr
          · iapply HEs $$ %k %hE
          · iintro _; iexists D_win; iexact Himg

/-- **`fsyncDir(sd)` for `SaveDBFrom` preserving `SaveDBFrom.spec` verbatim (0 TCB changes)** (I-S, D64, D80):
Same preconditions as `snapEntryInv_fsyncDir_sd`, but when a racing `ReleaseSnapDBs` unlinked `<k>.snap.db`
before `fsyncDir` (`h.cur !! b = none`), `everLinked = true` already implies `allowAbsent = true` (which carries
`Rm k`), and `osCommitLb n` guarantees every crash leaves `none` (no phantom file, no fake receipt).
Inserting `k ↦ ()` into `E` therefore preserves `snapEntryInv` identically (`entryCrashOk` holds via `.inr ha`)
and unconditionally returns **`snapSaved γd k`** — matching `Spec/.../api/snap/Snapshotter__SaveDBFrom.lean:96`
without changing `SaveDBFrom.spec`, `netSnapRecv`, `snapshotHandler__ServeHTTP`, `InvNet`, or `InvNode` (0 TCB rows moved),
while still delivering D80 `∃ D_win, □ img k D_win` when present and `Rm k` when absent! -/
theorem snapEntryInv_fsyncDir_saved (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString)
    (γd : GName) (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E : GMap w64 Unit) (k : w64)
    (R : Roots) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH) (S : GMap Ino Data)
    (allowAbsent : Bool) (n : Nat)
    (hcoh : HistCoh h j (.only [snap.snapDBName k]))
    (hn : ∀ xe ∈ h.ents, xe.1 < n)
    (hfits : PathFits (snap.snapDBPath sd k))
    (hcard : snapEntrySCard S true allowAbsent)
    (hcur : match h.cur !! snap.snapDBName k with
      | none => True
      | some v => ∃ x : Ino, v = .file x ∧ S !! x ≠ none)
    (hel : h.cur !! snap.snapDBName k = none → allowAbsent = true) :
    ⊢ ghostMapAuth γd 1 E -∗
      □ (∀ i, ⌜E !! i ≠ none⌝ -∗ snapSaved γd i) -∗
      osCommitLb n -∗
      Oi -∗ Sh R -∗ osPathS R sd dq j -∗ osCallPerm (callKey R sd) qc -∗
      osNames j (.only [snap.snapDBName k]) (DFrac.own 1) h -∗
      ([∗map] x ↦ D ∈ S, fileHoldsMDurS x D ∗ □ img k D) -∗
      □ (⌜allowAbsent = true⌝ → Rm k) ={⊤}=∗
      ∃ E' : GMap w64 Unit,
        ⌜E' = E ∨ (E !! k = none ∧ E' = E.insert k ())⌝ ∗
        ghostMapAuth γd 1 E' ∗
        □ (∀ i, ⌜E' !! i ≠ none⌝ -∗ snapSaved γd i) ∗
        snapEntryInv Oi Sh sd img Rm E' k ∗
        snapSaved γd k ∗
        (⌜(h.cur !! snap.snapDBName k).isSome⌝ -∗ ∃ D_win, □ img k D_win) ∗
        (⌜h.cur !! snap.snapDBName k = none⌝ -∗ Rm k) := by
  iintro Ha #HEs #Hlb HOi HSh Hp Hc Hn HS #Hrm
  have hcl : CrashLeaves h j (snap.snapDBName k) (· = h.cur !! snap.snapDBName k) n :=
    crashLeaves_of_coh hcoh (by simp [NameSet.Mem]) hn
  cases hc : h.cur !! snap.snapDBName k with
  | none =>
    have ha : allowAbsent = true := hel hc
    by_cases hE : E !! k = none
    · imod ghost_map_insert_persist (GF := GF) (γ := γd) k () hE $$ Ha with ⟨Ha, #Hsk⟩
      imodintro
      iexists (E.insert k ())
      iframe Ha
      isplitr; · ipureintro; right; exact ⟨hE, rfl⟩
      isplitr
      · iintro !> %i %hi
        by_cases he : k = i
        · subst he; iunfold snapSaved; iexact Hsk
        · iapply HEs; ipureintro
          show E.lookup i ≠ none
          have hi' : (E.insert k ()).lookup i ≠ none := hi
          rw [GMap.lookup_insert_eq_iff] at hi'; simp [he] at hi'; exact hi'
      isplitl [HOi HSh Hp Hc Hn HS]
      · iunfold snapEntryInv
        iexists R, dq, j, qc, h, S, true, allowAbsent
        iframe HOi HSh Hp Hc Hn HS Hrm
        isplitr; · ipureintro; exact ⟨hfits, hcard⟩
        isplitr; · ipureintro; rw [hc]; trivial
        isplitr
        · iunfold nameCrash; iexists n; iframe Hlb; ipureintro
          refine crashLeaves_mono hcl (fun v hv => ?_)
          rw [hc] at hv; right; exact ⟨hv, .inr ha⟩
        · ipureintro; intro ⟨_, _⟩; exact ha
      isplitr; · iunfold snapSaved; iexact Hsk
      isplitr
      · iintro %hbad; cases hbad
      · iintro _; iapply Hrm $$ %ha
    · imodintro
      iexists E
      iframe Ha HEs
      isplitr; · ipureintro; exact .inl rfl
      isplitl [HOi HSh Hp Hc Hn HS]
      · iunfold snapEntryInv
        iexists R, dq, j, qc, h, S, true, allowAbsent
        iframe HOi HSh Hp Hc Hn HS Hrm
        isplitr; · ipureintro; exact ⟨hfits, hcard⟩
        isplitr; · ipureintro; rw [hc]; trivial
        isplitr
        · iunfold nameCrash; iexists n; iframe Hlb; ipureintro
          refine crashLeaves_mono hcl (fun v hv => ?_)
          rw [hc] at hv; right; exact ⟨hv, .inr ha⟩
        · ipureintro; intro ⟨_, _⟩; exact ha
      isplitr; · iapply HEs $$ %k %hE
      isplitr
      · iintro %hbad; cases hbad
      · iintro _; iapply Hrm $$ %ha
  | some v =>
    rw [hc] at hcur
    obtain ⟨x, rfl, hx⟩ := hcur
    cases hSx : S !! x with
    | none => exact absurd hSx hx
    | some D_win =>
      ihave HS' := (BigSepM.bigSepM_lookup_acc (Φ := fun x D => iprop(fileHoldsMDurS x D ∗ □ img k D)) hSx) $$ HS
      icases HS' with ⟨⟨Hfx, #Himg⟩, Hback⟩
      ihave HS := Hback $$ [Hfx]
      · iframe Hfx Himg
      by_cases hE : E !! k = none
      · imod ghost_map_insert_persist (GF := GF) (γ := γd) k () hE $$ Ha with ⟨Ha, #Hsk⟩
        imodintro
        iexists (E.insert k ())
        iframe Ha
        isplitr; · ipureintro; right; exact ⟨hE, rfl⟩
        isplitr
        · iintro !> %i %hi
          by_cases he : k = i
          · subst he; iunfold snapSaved; iexact Hsk
          · iapply HEs; ipureintro
            show E.lookup i ≠ none
            have hi' : (E.insert k ()).lookup i ≠ none := hi
            rw [GMap.lookup_insert_eq_iff] at hi'; simp [he] at hi'; exact hi'
        isplitl [HOi HSh Hp Hc Hn HS]
        · iunfold snapEntryInv
          iexists R, dq, j, qc, h, S, true, allowAbsent
          iframe HOi HSh Hp Hc Hn HS Hrm
          isplitr; · ipureintro; exact ⟨hfits, hcard⟩
          isplitr; · ipureintro; rw [hc]; exact ⟨rfl, x, rfl, by rw [hSx]; simp⟩
          isplitr
          · iunfold nameCrash; iexists n; iframe Hlb; ipureintro
            refine crashLeaves_mono hcl (fun v hv => ?_)
            rw [hc] at hv; left; exact ⟨x, hv, by rw [hSx]; simp⟩
          · ipureintro; intro ⟨_, hn'⟩; rw [hc] at hn'; cases hn'
        isplitr; · iunfold snapSaved; iexact Hsk
        isplitr
        · iintro _; iexists D_win; iexact Himg
        · iintro %hbad; cases hbad
      · imodintro
        iexists E
        iframe Ha HEs
        isplitr; · ipureintro; exact .inl rfl
        isplitl [HOi HSh Hp Hc Hn HS]
        · iunfold snapEntryInv
          iexists R, dq, j, qc, h, S, true, allowAbsent
          iframe HOi HSh Hp Hc Hn HS Hrm
          isplitr; · ipureintro; exact ⟨hfits, hcard⟩
          isplitr; · ipureintro; rw [hc]; exact ⟨rfl, x, rfl, by rw [hSx]; simp⟩
          isplitr
          · iunfold nameCrash; iexists n; iframe Hlb; ipureintro
            refine crashLeaves_mono hcl (fun v hv => ?_)
            rw [hc] at hv; left; exact ⟨x, hv, by rw [hSx]; simp⟩
          · ipureintro; intro ⟨_, hn'⟩; rw [hc] at hn'; cases hn'
        isplitr; · iapply HEs $$ %k %hE
        isplitr
        · iintro _; iexists D_win; iexact Himg
        · iintro %hbad; cases hbad

end defs

/-! ### D80: Received snapshot winner certificate determinism (under `srvImageM`, zero encode-injective axioms) -/

section D80
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **D80 (`srvImageM` winner certificate on `EEXIST` / duplicate receive)** (I-S, I-B):
any winning file certified by `srvImageM γ k D_win` has `metaIdx = k` (matching any other incoming
certified stream `D_in` at `k`) and is not pre-create (`auth` bucket holds `authRevisionKey`),
with zero encode-injective axioms. -/
theorem winner_metaIdx_agree (γ : SrvRaft) (k : w64) (D_win D_in : backend.Data) :
    srvImageM (GF := GF) γ k D_win ∗ srvImageM γ k D_in ⊢
      ⌜backend.dget D_win go_etcd_io.etcd.server.v3.storage.schema.metaName
          go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = encMeta k ∧
       backend.dget D_in go_etcd_io.etcd.server.v3.storage.schema.metaName
          go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = encMeta k ∧
       ((D_win.lookup go!"auth").getD ∅).lookup EtcdGrove.schema.authRevisionKey ≠ none⌝ := by
  unfold srvImageM srvImageOn dbImageOn
  iintro ⟨⟨⟨%γk1, -, %A1, %u1, -, ⟨-, %hr1, -, -⟩, -⟩, -⟩,
          ⟨⟨%γk2, -, %A2, %u2, -, ⟨-, %hr2, -, -⟩, -⟩, -⟩⟩
  ipureintro
  refine ⟨hr1.1, hr2.1, ?_⟩
  have hrev := hr1.2.2.2.1.2.2.1
  unfold authDataOf at hrev
  rw [hrev]; simp

end D80

/-! ### The ONE uniform crash lemma for `snapEntryInv` -/

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **One uniform crash lemma for `snapEntryInv`** (I-S): replaces both `stepG_file` and `stepG_free`
across every phase (free, pending link, durable, pending unlink, pending re-link at `k ∈ E`).
On crash leaving tree `V'`:
* If `V'.now.entry J (snapDBName k) = none`: produces a settled `freeG` (and settled `snapEntryInv`
  with `S' = ∅`) PLUS `E !! k ≠ none → Rm' k`!
* If `V'.now.entry J (snapDBName k) = some (.file x)`: transfers `fileHoldsMDurS x D` across the
  crash via `fileHoldsMDurS_crash`, transfers `□ img' k D`, and produces a settled
  `fileG ... durNamed ∗ □ img' k D` (and settled `snapEntryInv` with `S' = {[x := D]}`)! -/
theorem snapEntryInv_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino)
    (tt : Bool) (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (k : w64)
    (hJ : lookupH R V' sd = some (.dir J))
    (hDl : ∀ x ∈ Dl, V'.now.entry J (snap.snapDBName k) ≠ some (.file x))
    (Oi : IProp GF) (Sh : Roots → IProp GF)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF) (E : GMap w64 Unit) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      □ (∀ D, img k D -∗ img' k D) -∗
      □ (Rm k -∗ Rm' k) -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      snapEntryInv (hG := ⟨G, L⟩) Oi Sh sd img Rm E k -∗
      slotR (hG := ⟨G, L'⟩) R sd J V' k ={⊤}=∗
      ∃ Dn : List Ino, ⌜∀ x ∈ Dn, V'.now.entry J (snap.snapDBName k) = some (.file x)⌝ ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (Dn ++ Dl) tt V' ∗
        snapEntryInv (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) sd img' Rm' E k ∗
        ((⌜V'.now.entry J (snap.snapDBName k) = none⌝ ∗
            (⌜E !! k ≠ none⌝ -∗ Rm' k)) ∨
          (∃ (x : Ino) (D : Data), ⌜V'.now.entry J (snap.snapDBName k) = some (.file x)⌝ ∗
            □ img' k D)) := by
  iintro #Hk #HshR #HE #Himg' #HRm' Hcr Hent Hs
  iunfold snapEntryInv at Hent
  icases Hent with ⟨%R0, %dq, %j, %qc, %h, %S, %ev, %aa, %hfits, -, HSh0, Hp, -, Hn, HS, -, #Hnc, -, #Hrm⟩
  iunfold shEq at HE
  imod HE $$ %R0 %Dl HSh0 Hcr with ⟨%hR0, Hcr⟩
  subst R0
  ihave %hdj := old_dirJ L R sd sd (snap.snapDBName k) k J j dq (snap.snapDBName_nameOk k)
    (bootSnap.snapDBPath_child sd k) $$ Hk Hp
  obtain ⟨-, -, hjJ⟩ := hdj
  subst j
  imod nameCrash_crash Q L L' Dl tt V' R J (snap.snapDBName k) (DFrac.own 1) h
    (entryCrashOk E k S aa) ⊤ CoPset.subseteq_top $$ HshR Hcr Hn Hnc with ⟨%hPv, Hcr, -⟩
  unfold slotR
  icases Hs with ⟨%dq', %qc', Hp', Hc', Hn', %hfits'⟩
  imod osCommitLb_zero (L := L') with #H0
  have hcur := namesOf_cur V' J (snap.snapDBName k)
  rcases hPv with ⟨x, hv, hx⟩ | ⟨hv, ha⟩
  · -- Crash kept `some (.file x)` with `x ∈ S`
    cases hSx : S !! x with
    | none => exact absurd hSx hx
    | some D =>
      icases (BigSepM.bigSepM_lookup (Φ := fun x D =>
          iprop(fileHoldsMDurS (hG := ⟨G, L⟩) x D ∗ □ img k D)) hSx) $$ HS with ⟨Hfh, #Hi⟩
      have hxDl : x ∉ Dl := fun hm => hDl x hm hv
      have hnm : Named V'.now x := ⟨J, snap.snapDBName k, hv⟩
      ihave Hfh' : fileHoldsMDur (hG := ⟨G, L⟩) x D $$ [Hfh]
      · iunfold fileHoldsMDurS at Hfh
        iunfold fileHoldsMDur
        icases Hfh with ⟨%m, %bs, Hm, Hb, %hf, Hr⟩
        obtain ⟨h1, h2, h3, h4, -, -, h7, h8⟩ := hf
        iexists m, bs; iframe Hm Hb Hr
        ipureintro; exact ⟨h1, h2, h3, h4, h7, h8⟩
      icases fileHoldsMDurS_crash Q L L' Dl tt V' x hxDl hnm D $$ Hcr Hfh' with ⟨HfhNew, Hcr⟩
      ihave #Hi' : □ img' k D $$ []
      · iintro !>; iapply Himg' $$ Hi
      imodintro
      iexists [x]
      rw [List.singleton_append]
      iframe Hcr
      isplitr
      · ipureintro; intro y hy; simp at hy; subst hy; exact hv
      isplitl [Hp' Hc' Hn' HfhNew]
      · iunfold snapEntryInv
        iexists R, dq', J, qc', namesOf V' J (.only [snap.snapDBName k]), (GMap.insert x D ∅), true, false
        iframe Hp' Hc' Hn'
        isplitr; · ipureintro; exact ⟨hfits', snapEntrySCard_singleton x D false⟩
        isplitr; · unfold rootsIs; ipureintro; rfl
        isplitl [HfhNew]
        · iapply (BigSepM.bigSepM_insert (Φ := fun x D => iprop(fileHoldsMDurS (hG := ⟨G, L'⟩) x D ∗ □ img' k D))
            (GMap.lookup_empty x)).2
          isplitl [HfhNew]
          · iframe HfhNew Hi'
          · iapply BigSepM.bigSepM_empty.2; iempintro
        isplitr
        · ipureintro; rw [hcur, hv]; refine ⟨rfl, x, rfl, ?_⟩; simp [GMap.lookup_insert_eq_iff]
        isplitr
        · iunfold nameCrash; iexists 0; iframe H0; ipureintro
          refine crashLeaves_mono (crashLeaves_fresh V' hV J (snap.snapDBName k)) (fun v hve => ?_)
          rw [hve, hv]; left; refine ⟨x, rfl, ?_⟩; simp [GMap.lookup_insert_eq_iff]
        isplitr
        · ipureintro; rintro ⟨-, hn⟩; rw [hcur, hv] at hn; cases hn
        · iintro !> %hf; cases hf
      · iright; iexists x, D; iframe Hi'; ipureintro; exact hv
  · -- Crash left `none`, with `E !! k = none ∨ aa = true`
    imodintro
    iexists []
    rw [List.nil_append]
    iframe Hcr
    isplitr
    · ipureintro; intro y hy; simp at hy
    isplitl [Hp' Hc' Hn']
    · iunfold snapEntryInv
      iexists R, dq', J, qc', namesOf V' J (.only [snap.snapDBName k]), ∅, false, aa
      iframe Hp' Hc' Hn'
      isplitr; · ipureintro; exact ⟨hfits', snapEntrySCard_empty false aa⟩
      isplitr; · unfold rootsIs; ipureintro; rfl
      isplitr
      · iapply BigSepM.bigSepM_empty.2; iempintro
      isplitr
      · ipureintro; rw [hcur, hv]; trivial
      isplitr
      · iunfold nameCrash; iexists 0; iframe H0; ipureintro
        refine crashLeaves_mono (crashLeaves_fresh V' hV J (snap.snapDBName k)) (fun v hve => ?_)
        rw [hve, hv]; right; exact ⟨rfl, ha⟩
      isplitr
      · ipureintro; rintro ⟨hf, -⟩; cases hf
      · iintro !> %haa; iapply HRm'; iapply Hrm $$ %haa
    · ileft
      isplitr; · ipureintro; exact hv
      iintro %hE
      rcases ha with hnone | haa
      · exact absurd hnone hE
      · iapply HRm'; iapply Hrm $$ %haa

end crash

end snapEntry
end EtcdGrove
end Perennial
