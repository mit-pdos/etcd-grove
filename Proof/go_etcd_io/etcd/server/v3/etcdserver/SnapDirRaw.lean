/-
**The snapshot directory held raw at rest** (#92 H7 restCrash, option 1, approved by the coordinator 2026-12-09).
Lean-first. A defs module beside `SnapDirCrash.lean`.

A disk at rest (no server ran on it in its generation) sits in the generation slot's invariant, under one later, and
the crash handler has one later credit (`MemberDiskI.restCrash.law`). The snapshot directory's invariant
(`snapDirKeep`) cannot cross such a crash: opening it is a second later, and its content is not timeless (`osInv`,
`osSharedInv`, the client's `img` and `Rm`). At rest no thread shares the directory, so its state is held raw
(`snapDirRaw`): the invariant's body arm without the invariant, the file system's invariants dropped and the roots
pinned at `R` (the WAL area's, `walAreaInv`'s `osSharedInv a.R`, decision D-a). It is timeless when `img` and `Rm` are
(`snapDirRaw_timeless`, decision D-b: the client's law `compClTimeless.law`), so it crosses the slot's later with the
crash handler's credit as `◇`.

* `snapDirRaw_crash` (credit-free): the raw directory crosses a crash, as `snapDir_crash.law` does, with the new
  generation's claims pinned at `R` (`dirOwnRawR`, `slotR`).
* `snapDir_crashRaw`: the running generation's `snapDirKeep` crosses a crash into the raw form, with the law's one
  credit (what (3) crash leaves at rest).
* `snapDirRaw_alloc`: the raw directory with the new generation's `osInv` and `osSharedInv R` gives
  `snapDirKeep ∗ snapDirPre` (what (2) boot from rest calls).

`snapDir_crash_law_holds` is unchanged (decision D-c); the per-index steps here (`stepG_*`, `loopG`) are its
`step_*`/`loop` generalized over the old files' file-system invariants (`Oi`, `Sh`, with `shEq` giving the roots).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirCrash
public import GooseLang.Ext.Fs.PathAgree
import all Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace snapCrash

open Iris Iris.BI Iris.ProofMode Fs backend

/-! ### Generic files, claims and the raw form -/

section gdefs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- The roots pinned at `R` (the raw form's in place of a shared invariant). -/
def rootsIs (R R0 : Roots) : IProp GF := iprop(⌜R0 = R⌝)

/-- **A settled file at `path`, over the file-system invariants `Oi` and `Sh`** (`fileAtCrashFS` at
`Oi = osInv`, `Sh = osSharedInv`; the raw form's at `emp`, `rootsIs R`). -/
def fileG (Oi : IProp GF) (Sh : Roots → IProp GF) (path : GoString) (D : Data)
    (P : Ino → Option Node → Prop) : IProp GF :=
  iprop(∃ (R : Roots) (d b : GoString) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH) (i : Ino),
    ⌜path = child d b ∧ NameOk b ∧ h.cur !! b = some (.file i) ∧ PathFits path⌝ ∗ Oi ∗
    Sh R ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
    osNames j (.only [b]) (DFrac.own 1) h ∗ nameCrash h j b (P i) ∗ fileHoldsMDurS i D)

/-- **A free name at `path`, over `Oi` and `Sh`** (`fileFreeDurF` at `osInv`, `osSharedInv`). -/
def freeG (Oi : IProp GF) (Sh : Roots → IProp GF) (path : GoString) : IProp GF :=
  iprop(∃ (R : Roots) (d b : GoString) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH),
    ⌜path = child d b ∧ NameOk b ∧ h.cur !! b = none ∧ PathFits path⌝ ∗ Oi ∗ Sh R ∗
    osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j (.only [b]) (DFrac.own 1) h ∗
    nameCrash h j b (· = none))

/-- A file of the directory with its certificate, over `Oi` and `Sh` (`fileOldF`'s form). -/
def fileOldG (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (img : w64 → Data → IProp GF)
    (E : GMap w64 Unit) (i : w64) (D : Data) : IProp GF :=
  iprop(((⌜E !! i ≠ none⌝ ∗ fileG Oi Sh (snap.snapDBPath sd i) D durNamed) ∨
    (⌜E !! i = none⌝ ∗ fileG Oi Sh (snap.snapDBPath sd i) D pendNamed)) ∗ □ img i D)

/-- **The directory's contents over `Oi` and `Sh`** (`snapDirBody`'s, at its files' file-system invariants). -/
def bodyG (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) : IProp GF :=
  iprop(∃ (M : GMap w64 Data) (E F : GMap w64 Unit),
    ghostMapAuth γd 1 E ∗ ⌜∀ i, F !! i ≠ none ↔ (E !! i = none ∧ M !! i = none)⌝ ∗
    ([∗map] i ↦ D ∈ M, fileOldG Oi Sh sd img E i D) ∗
    ([∗map] i ↦ _x ∈ F, freeG Oi Sh (snap.snapDBPath sd i)) ∗
    □ (∀ i, ⌜E !! i ≠ none⌝ → snapSaved γd i) ∗
    □ (∀ i, ⌜E !! i ≠ none ∧ M !! i = none⌝ → Rm i))

/-- **The directory's claim at the roots `R`** (`snap.snapDirOwnAt`'s, its file-system invariants dropped): the
path, a share of the call permission, the whole claim on the directory's other names at `h`, and its two facts. -/
def dirR (R : Roots) (sd : GoString) (J : Ino) (h : NamesH) : IProp GF :=
  iprop(∃ (q qc : Qp) (n : Nat), osPathS R sd (DFrac.own q) J ∗ osCallPerm (callKey R sd) qc ∗
    osNames J (.except snap.snapDirNames) (DFrac.own 1) h ∗ osCommitLb n ∗
    ⌜∀ (b : GoString), (NameSet.except snap.snapDirNames).Mem b → b ≠ go!".touch" →
      ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) → ∀ J' : Ino, h.valAfter J K b ≠ some (.dir J')⌝ ∗
    ⌜∀ (b : GoString), (NameSet.except snap.snapDirNames).Mem b →
      ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) → h.valAfter J K b ≠ none → b.length ≤ 255⌝)

/-- **The new generation's right on the directory at the roots `R`** (`snap.snapDirOwnRaw` pinned at `R`, its
file-system invariants dropped; decision D-a). -/
def dirOwnRawR (R : Roots) (sd : GoString) (J : Ino) (V : Hist) : IProp GF :=
  iprop(∃ (q qc : Qp), osPathS R sd (DFrac.own q) J ∗ osCallPerm (callKey R sd) qc ∗
    osNames J (.except snap.snapDirNames) (DFrac.own 1) (namesOf V J (.except snap.snapDirNames)))

/-- **The new generation's fresh claim on index `i`'s name at the roots `R`** (`snapSlotF` pinned at `R`, its
file-system invariants dropped; decision D-a). -/
def slotR (R : Roots) (sd : GoString) (J : Ino) (V : Hist) (i : w64) : IProp GF :=
  iprop(∃ (dq : DFrac) (qc : Qp), osPathS R sd dq J ∗ osCallPerm (callKey R sd) qc ∗
    osNames J (.only [snap.snapDBName i]) (DFrac.own 1) (namesOf V J (.only [snap.snapDBName i])) ∗
    ⌜PathFits (snap.snapDBPath sd i)⌝)

/-- **The snapshot directory `sd` held raw at rest, at the roots `R`** (sealed; see the file header): the directory's
claim, the leftover probe file (`snapTouchOwn`, as `snapDirPre`), and its contents with the roots pinned and no
file-system invariant. -/
@[no_expose] def snapDirRaw (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) : IProp GF :=
  iprop(∃ (J : Ino) (h : NamesH), dirR R sd J h ∗ snapTouchOwn h ∗ bodyG iprop(emp) (rootsIs R) sd γd img Rm)

theorem osSpine_timelessR (j : Ino) (cs : List GoString) (dq : DFrac) (j' : Ino) :
    Timeless (osSpine (GF := GF) j cs dq j') := by
  induction cs generalizing j with
  | nil => rw [osSpine_nil]; infer_instance
  | cons c cs ih =>
    rw [osSpine_cons]
    haveI := fun J => ih J
    infer_instance

theorem snapTouchOwn_timeless (h : NamesH) : Timeless (snapTouchOwn (GF := GF) h) := by
  unfold snapTouchOwn
  cases hc : theFs GF with
  | none => rw [onFs_none hc]; infer_instance
  | some c =>
    rw [onFs_some hc]
    letI := c.S; letI := c.ok; letI := c.has
    unfold trFile mcellsAny
    haveI : ∀ b lo n vf, Timeless (cellsR (GF := GF) b lo n vf) := fun b lo n vf => by
      unfold cellsR; exact BigSepL.bigSepL_timeless (fun _ => inferInstance)
    haveI : ∀ i off dq xs, Timeless (osBytes (GF := GF) i off dq xs) := fun i off dq xs => by
      unfold osBytes; infer_instance
    infer_instance

/-- **The raw directory is timeless** when the client's `img` and `Rm` are (decision D-b: generic here, the client's
law `compClTimeless.law` supplies them). -/
instance snapDirRaw_timeless (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) [hi : ∀ i D, Timeless (img i D)] [hr : ∀ i, Timeless (Rm i)] :
    Timeless (snapDirRaw (GF := GF) R sd γd img Rm) := by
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
  haveI : Timeless (bodyG (GF := GF) iprop(emp) (rootsIs R) sd γd img Rm) := by
    unfold bodyG; infer_instance
  unfold snapDirRaw
  infer_instance

/-! ### The raw directory of a member not born (H7-d11, (a′), 2026-12-09)

Before the member is born the directory's images are refuted (the client's `img` and `Rm` are guarded by the
generation's birth mark, which the holder of the unborn mark refutes): its maps are empty and the snapshot map's
authority `ghostMapAuth γd 1 ∅` can be taken out, for `compX.unborn` (`slotProtoF`'s map at a not-born crash), leaving
`snapDirRawNA`, the raw form less the authority, with no image. The next Mkdir (or a boot) joins it back. -/

/-- **The raw directory of a member not born, less the snapshot map's authority** (sealed): the directory's claim,
the leftover probe file, and every index's name free (`E = M = ∅`: `F` covers every index). -/
@[no_expose] def snapDirRawNA (R : Roots) (sd : GoString) : IProp GF :=
  iprop(∃ (J : Ino) (h : NamesH) (F : GMap w64 Unit), dirR R sd J h ∗ snapTouchOwn h ∗ ⌜∀ i, F !! i ≠ none⌝ ∗
    [∗map] i ↦ _x ∈ F, freeG iprop(emp) (rootsIs R) (snap.snapDBPath sd i))

instance snapDirRawNA_timeless (R : Roots) (sd : GoString) : Timeless (snapDirRawNA (GF := GF) R sd) := by
  haveI : ∀ j cs dq j', Timeless (osSpine (GF := GF) j cs dq j') := osSpine_timelessR
  haveI : ∀ R p dq j, Timeless (osPathS (GF := GF) R p dq j) := fun R p dq j => by
    unfold osPathS; infer_instance
  haveI : ∀ h, Timeless (snapTouchOwn (GF := GF) h) := snapTouchOwn_timeless
  haveI : ∀ J h, Timeless (dirR (GF := GF) R sd J h) := fun J h => by
    unfold dirR; infer_instance
  haveI : ∀ p, Timeless (freeG (GF := GF) iprop(emp) (rootsIs R) p) := fun p => by
    unfold freeG nameCrash rootsIs; infer_instance
  unfold snapDirRawNA
  infer_instance

/-- A big separating conjunction whose every element the resource `U` refutes is over the empty map (`U` given
back: the refuter is used at most once). -/
theorem bigSepM_empty_of_refute {V : Type} (M : GMap w64 V) (Φ : w64 → V → IProp GF) (U : IProp GF) :
    ⊢ □ (∀ i x, U -∗ Φ i x -∗ False) -∗ U -∗ ([∗map] i ↦ x ∈ M, Φ i x) -∗ ⌜M = ∅⌝ ∗ U := by
  by_cases hall : ∀ k, M !! k = none
  · iintro _ HU _
    iframe HU
    ipureintro; exact (GMap.lookup_empty_iff _).1 hall
  · obtain ⟨k, hk⟩ := Classical.not_forall.1 hall
    cases hkv : M !! k with
    | none => exact absurd hkv hk
    | some x =>
      iintro #Hf HU HM
      ihave Hx := (BigSepM.bigSepM_lookup (Φ := Φ) (m := M) (i := k) (x := x) hkv) $$ HM
      iexfalso
      iapply Hf $$ HU Hx

/-- The saved indices are empty when `U` refutes every removal fact and the files' map is empty. -/
theorem saved_empty_of_refute (γd : GName) (E : GMap w64 Unit) (Rm : w64 → IProp GF) (U : IProp GF) :
    ⊢ □ (∀ i, U -∗ Rm i -∗ False) -∗ U -∗
      □ (∀ i, ⌜E !! i ≠ none ∧ (∅ : GMap w64 Data) !! i = none⌝ → Rm i) -∗ ⌜E = ∅⌝ ∗ U := by
  by_cases hall : ∀ k, E !! k = none
  · iintro _ HU _
    iframe HU
    ipureintro; exact (GMap.lookup_empty_iff _).1 hall
  · obtain ⟨k, hk⟩ := Classical.not_forall.1 hall
    iintro #Hnr HU #HRm
    iexfalso
    have hk' : E !! k ≠ none ∧ (∅ : GMap w64 Data) !! k = none := ⟨hk, GMap.lookup_empty k⟩
    iapply Hnr $$ HU
    iapply HRm $$ %k %hk'

/-- **The raw directory's images changed** along persistent implications (a born generation's raw directory re-guarded
at the next generation's birth mark). -/
theorem snapDirRaw_mono (R : Roots) (sd : GoString) (γd : GName) (img img' : w64 → Data → IProp GF)
    (Rm Rm' : w64 → IProp GF) :
    ⊢ □ (∀ i D, img i D -∗ img' i D) -∗ □ (∀ i, Rm i -∗ Rm' i) -∗ snapDirRaw R sd γd img Rm -∗
      snapDirRaw R sd γd img' Rm' := by
  iintro #Himg #HRm' Hraw
  iunfold snapDirRaw at Hraw
  icases Hraw with ⟨%J, %h, Hd, Htouch, Hb⟩
  iunfold snapDirRaw
  iexists J, h
  iframe Hd Htouch
  iunfold bodyG at Hb
  icases Hb with ⟨%M, %E, %F, Ha, %hMF, HM, HF, #HEs, #HRm⟩
  iunfold bodyG
  iexists M, E, F
  iframe Ha HF HEs
  isplitr
  · ipureintro; exact hMF
  isplitl [HM]
  · iapply BigSepM.bigSepM_impl (Ψ := fun i Dt => fileOldG iprop(emp) (rootsIs R) sd img' E i Dt) $$ HM []
    iintro !> %i %Dt %_ Hf
    iunfold fileOldG at Hf
    icases Hf with ⟨Hf, #Hi⟩
    iunfold fileOldG
    iframe Hf
    iintro !>
    iapply Himg $$ Hi
  iintro !> %i %hi
  iapply HRm'
  iapply HRm $$ %i %hi

/-- (D10, kveq-data 2026-12-11; I-S) **The raw directory at its files' data `M` and durable names `E`** (sealed): what
`snapDirRaw` hides behind its existential, so a client can tie its abstract received images to the durably named files
(`RestDB`: `d.snaps` is `M` on `E`; a file named but not yet durably, `SaveDBFrom`'s `Link` before its `fsyncDir`,
`snap/db.go:60-80`, is in `M` but not `E`). -/
@[no_expose] def snapDirRawM (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit) : IProp GF :=
  iprop(∃ (J : Ino) (h : NamesH) (F : GMap w64 Unit), dirR R sd J h ∗ snapTouchOwn h ∗
    ghostMapAuth γd 1 E ∗ ⌜∀ i, F !! i ≠ none ↔ (E !! i = none ∧ M !! i = none)⌝ ∗
    ([∗map] i ↦ D ∈ M, fileOldG iprop(emp) (rootsIs R) sd img E i D) ∗
    ([∗map] i ↦ _x ∈ F, freeG iprop(emp) (rootsIs R) (snap.snapDBPath sd i)) ∗
    □ (∀ i, ⌜E !! i ≠ none⌝ → snapSaved γd i) ∗
    □ (∀ i, ⌜E !! i ≠ none ∧ M !! i = none⌝ → Rm i))

/-- `snapDirRaw` is `snapDirRawM` at some `M`, `E`. -/
theorem snapDirRaw_iff_M (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) :
    snapDirRaw (GF := GF) R sd γd img Rm ⊣⊢ ∃ (M : GMap w64 Data) (E : GMap w64 Unit), snapDirRawM R sd γd img Rm M E := by
  constructor
  · iintro H
    iunfold snapDirRaw at H
    icases H with ⟨%J, %h, Hd, Ht, Hb⟩
    iunfold bodyG at Hb
    icases Hb with ⟨%M, %E, %F, Ha, %hF, HM, HF, #HE, #HR⟩
    iexists M, E
    iunfold snapDirRawM
    iexists J, h, F
    iframe Hd Ht Ha HM HF HE HR
    ipureintro; exact hF
  · iintro ⟨%M, %E, H⟩
    iunfold snapDirRawM at H
    icases H with ⟨%J, %h, %F, Hd, Ht, Ha, %hF, HM, HF, #HE, #HR⟩
    iunfold snapDirRaw
    iexists J, h
    iframe Hd Ht
    iunfold bodyG
    iexists M, E, F
    iframe Ha HM HF HE HR
    ipureintro; exact hF

/-- **A not-born raw directory gives the snapshot map's authority back**: with the images and removal facts refuted,
the maps are empty (`M` from the images, `E` from `E ∖ M → Rm`), and the raw form splits into `snapDirRawNA` and
`ghostMapAuth γd 1 ∅`. -/
theorem snapDirRaw_splitNA (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) (U : IProp GF) :
    ⊢ □ (∀ i D, U -∗ img i D -∗ False) -∗ □ (∀ i, U -∗ Rm i -∗ False) -∗ U -∗ snapDirRaw R sd γd img Rm -∗
      snapDirRawNA R sd ∗ ghostMapAuth γd 1 (∅ : GMap w64 Unit) ∗ U := by
  iintro #Hni #Hnr HU Hraw
  iunfold snapDirRaw at Hraw
  icases Hraw with ⟨%J, %h, Hd, Htouch, Hb⟩
  iunfold bodyG at Hb
  icases Hb with ⟨%M, %E, %F, Ha, %hMF, HM, HF, #HEs, #HRm⟩
  icases bigSepM_empty_of_refute M (fun i Dt => fileOldG iprop(emp) (rootsIs R) sd img E i Dt) U $$ [] HU HM
    with ⟨%hM, HU⟩
  · iintro !> %i %Dt HU Hf
    iunfold fileOldG at Hf
    icases Hf with ⟨-, #Hi⟩
    iapply Hni $$ HU Hi
  subst hM
  icases saved_empty_of_refute γd E Rm U $$ Hnr HU HRm with ⟨%hE, HU⟩
  subst hE
  iframe Ha HU
  iunfold snapDirRawNA
  iexists J, h, F
  iframe Hd Htouch HF
  ipureintro
  intro i
  exact (hMF i).2 ⟨GMap.lookup_empty i, GMap.lookup_empty i⟩

/-- (D6, d26b 2026-12-11) **A raw directory's removal facts refuted by a resource**: `U` refutes every removal fact,
so every saved index has its file, and the removal facts become `False` (`U` given back). A not-born crash keeps the
directory with its certified files and its authority (the unborn mark refutes `dataRmG`). -/
theorem snapDirRaw_refuteRm (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) (U : IProp GF) :
    ⊢ □ (∀ i, U -∗ Rm i -∗ False) -∗ U -∗ snapDirRaw R sd γd img Rm -∗
      snapDirRaw R sd γd img (fun _ => iprop(False)) ∗ U := by
  iintro #Hnr HU Hraw
  iunfold snapDirRaw at Hraw
  icases Hraw with ⟨%J, %h, Hd, Htouch, Hb⟩
  iunfold bodyG at Hb
  icases Hb with ⟨%M, %E, %F, Ha, %hMF, HM, HF, #HEs, #HRm⟩
  by_cases hex : ∃ i, E !! i ≠ none ∧ M !! i = none
  · obtain ⟨i, hi⟩ := hex
    iexfalso
    iapply Hnr $$ HU
    iapply HRm $$ %i %hi
  · iframe HU
    iunfold snapDirRaw
    iexists J, h
    iframe Hd Htouch
    iunfold bodyG
    iexists M, E, F
    iframe Ha HM HF HEs
    isplitr
    · ipureintro; exact hMF
    iintro !> %i %hi
    exact absurd ⟨i, hi⟩ hex

/-- **The snapshot map's authority joined back into a not-born raw directory** (the next Mkdir, or a boot): at any
images, since its maps are empty. -/
theorem snapDirRaw_joinNA (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) :
    ⊢ snapDirRawNA R sd -∗ ghostMapAuth γd 1 (∅ : GMap w64 Unit) -∗ snapDirRaw R sd γd img Rm := by
  iintro Hna Ha
  iunfold snapDirRawNA at Hna
  icases Hna with ⟨%J, %h, %F, Hd, Htouch, %hF, HF⟩
  iunfold snapDirRaw
  iexists J, h
  iframe Hd Htouch
  iunfold bodyG
  iexists ∅, ∅, F
  iframe Ha HF
  isplitr
  · ipureintro
    intro i
    exact ⟨fun _ => ⟨GMap.lookup_empty i, GMap.lookup_empty i⟩, fun _ => hF i⟩
  isplitr
  · iapply BigSepM.bigSepM_empty.2
    iempintro
  isplitr
  · iintro !> %i %hi
    exact absurd (GMap.lookup_empty i) hi
  iintro !> %i %hi
  exact absurd (GMap.lookup_empty i) hi.1

/-- (Data/K1 lead 32, I-F) **A new, empty snapshot directory raw at its empty maps**: the directory's claim (`dirR`),
the probe leftover, every index's name free and the snapshot map's authority at `∅` are the raw directory at `M = E =
∅` (the born store's first `bootstrapSnapshot`, whose new directory holds no snapshot file; no file-system invariant
needed, unlike `bootSnap.snapDir_carve`'s). -/
theorem snapDirRawM_emptyI (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) (J : Ino) (h : NamesH) :
    ⊢ dirR R sd J h -∗ snapTouchOwn h -∗
      ([∗list] i ∈ snap.allW64, freeG iprop(emp) (rootsIs R) (snap.snapDBPath sd i)) -∗
      ghostMapAuth γd 1 (∅ : GMap w64 Unit) -∗ snapDirRawM R sd γd img Rm ∅ ∅ := by
  iintro Hd Ht Hl Ha
  ihave HF := bootSnap.sepL_toMap (fun i => freeG (GF := GF) iprop(emp) (rootsIs R) (snap.snapDBPath sd i))
    snap.allW64 bootSnap.allW64_nodup $$ Hl
  icases HF with ⟨%F, %hF, HF⟩
  iunfold snapDirRawM
  iexists J, h, F
  iframe Hd Ht Ha HF
  isplitr
  · ipureintro
    intro i
    exact ⟨fun _ => ⟨GMap.lookup_empty i, GMap.lookup_empty i⟩, fun _ => (hF i).2 (bootSnap.mem_allW64 i)⟩
  isplitr
  · iapply BigSepM.bigSepM_empty.2
    iempintro
  isplitr
  · iintro !> %i %hi
    exact absurd (GMap.lookup_empty i) hi
  iintro !> %i %hi
  exact absurd (GMap.lookup_empty i) hi.1

/-- The wand giving the old files' roots (`Sh R0`) the crash's roots `R`: `crashRest_roots` for `osSharedInv`,
the pin for the raw form. -/
def shEq (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (tt : Bool) (V' : Hist) (R : Roots)
    (Sh : Roots → IProp GF) : IProp GF :=
  iprop(□ ∀ (R0 : Roots) (Dl : List Ino), Sh R0 -∗
    crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' ={⊤}=∗
    ⌜R0 = R⌝ ∗ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V')

instance shEq_persistent (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (tt : Bool) (V' : Hist)
    (R : Roots) (Sh : Roots → IProp GF) : Persistent (shEq (GF := GF) Q L L' tt V' R Sh) := by
  unfold shEq; infer_instance

/-- `fileG` is monotone in its crash promise. -/
theorem fileG_mono (Oi : IProp GF) (Sh : Roots → IProp GF) (p : GoString) (D : Data)
    (P P' : Ino → Option Node → Prop) (hP : ∀ x v, P x v → P' x v) :
    fileG Oi Sh p D P ⊢ fileG Oi Sh p D P' := by
  unfold fileG nameCrash
  iintro ⟨%R, %d, %b, %dq, %j, %qc, %h, %x, %hp, Hoi, Hsh, Hp, Hc, Hn, ⟨%n, #Hlb, %hc⟩, Hf⟩
  iexists R, d, b, dq, j, qc, h, x
  iframe Hoi Hsh Hp Hc Hn Hf
  isplitr
  · ipureintro; exact hp
  iexists n
  iframe Hlb
  ipureintro; exact crashLeaves_mono hc (hP x)

/-- A raw file with the file system's invariants is a file of the invariant's form. -/
theorem fileG_wrap (R : Roots) (p : GoString) (D : Data) (P : Ino → Option Node → Prop) :
    ⊢ (osInv : IProp GF) -∗ osSharedInv R -∗ fileG iprop(emp) (rootsIs R) p D P -∗
      fileG (osInv : IProp GF) (osSharedInv : Roots → IProp GF) p D P := by
  unfold fileG rootsIs
  iintro #Hosi #Hsh ⟨%R0, %d, %b, %dq, %j, %qc, %h, %x, %hp, -, %hR, Hp, Hc, Hn, Hnc, Hf⟩
  subst hR
  iexists R0, d, b, dq, j, qc, h, x
  isplitr
  · ipureintro; exact hp
  isplitr; · iexact Hosi
  isplitr; · iexact Hsh
  iframe Hp Hc Hn Hnc Hf

/-- A raw free name with the file system's invariants is a free name of the invariant's form. -/
theorem freeG_wrap (R : Roots) (p : GoString) :
    ⊢ (osInv : IProp GF) -∗ osSharedInv R -∗ freeG iprop(emp) (rootsIs R) p -∗
      freeG (osInv : IProp GF) (osSharedInv : Roots → IProp GF) p := by
  unfold freeG rootsIs
  iintro #Hosi #Hsh ⟨%R0, %d, %b, %dq, %j, %qc, %h, %hp, -, %hR, Hp, Hc, Hn, Hnc⟩
  subst hR
  iexists R0, d, b, dq, j, qc, h
  isplitr
  · ipureintro; exact hp
  isplitr; · iexact Hosi
  isplitr; · iexact Hsh
  iframe Hp Hc Hn Hnc

/-- A raw file of the directory with the file system's invariants is one of the invariant's form. -/
theorem fileOldG_wrap (R : Roots) (sd : GoString) (img : w64 → Data → IProp GF) (E : GMap w64 Unit) (i : w64)
    (D : Data) :
    ⊢ (osInv : IProp GF) -∗ osSharedInv R -∗ fileOldG iprop(emp) (rootsIs R) sd img E i D -∗
      fileOldG (osInv : IProp GF) (osSharedInv : Roots → IProp GF) sd img E i D := by
  unfold fileOldG
  iintro #Hosi #Hsh ⟨Hd, #Hi⟩
  isplitl [Hd]
  · icases Hd with (⟨%hE, Hf⟩ | ⟨%hE, Hf⟩)
    · ileft
      isplitr; · ipureintro; exact hE
      iapply fileG_wrap $$ Hosi Hsh Hf
    · iright
      isplitr; · ipureintro; exact hE
      iapply fileG_wrap $$ Hosi Hsh Hf
  iexact Hi

/-- **Every fraction of `sd`'s path names `J`** (persistent): what the old generation's files' paths are read against
across a crash. From T7's `snapDirKeptF` at `J` (`snapDirRaw_crash`, `snapDir_crashRaw`), or from a discarded fraction
of the path at `J` (`osPathS_agree`; `snapDir_crashRaw_at`). -/
def keptJ (R : Roots) (sd : GoString) (J : Ino) : IProp GF :=
  iprop(□ ∀ (dq : DFrac) (j : Ino), osPathS R sd dq j -∗ ⌜j = J⌝)

instance keptJ_persistent (R : Roots) (sd : GoString) (J : Ino) : Persistent (keptJ (GF := GF) R sd J) := by
  unfold keptJ; infer_instance

/-! ### The revived index (#92 d4 M′ C3, ledger "#92 d4 M′ C2/C3", change 5)

A crash of the snapshot directory may revive one index `j` of `E ∖ M` (the revival's take removed it from `M`, its
file lent to the take or renamed by it, and the rename lost by the crash): the kit holds what the directory's
contents need of it, the file `x` the crash left at `<j>.snap.db` with its image's certificate, and a half claim on
the name (so `j` is neither a file nor a free name of the old contents, whose claims there are whole). -/

/-- **The revival kit at the old generation** (`ko = some (j, Dj)`): the directory's path at `R` (some fraction), a
half claim on `<j>.snap.db`, the crash's entry there (the file `x`), the settled durable file and the image's
certificate. Nothing at `none`. -/
def reviveG (R : Roots) (sd : GoString) (V' : Hist) (img : w64 → Data → IProp GF) :
    Option (w64 × Data) → IProp GF
  | none => iprop(emp)
  | some (j, Dj) => iprop(∃ (Js : Ino) (dq : DFrac) (h : NamesH) (x : Ino), osPathS R sd dq Js ∗
      osNames Js (.only [snap.snapDBName j]) (DFrac.own (1 : Qp).half) h ∗
      ⌜V'.now.entry Js (snap.snapDBName j) = some (.file x)⌝ ∗ fileHoldsMDurS x Dj ∗ □ img j Dj)

/-- The kit at index `i` (the whole kit at the revived index, nothing elsewhere). -/
def reviveAt (R : Roots) (sd : GoString) (V' : Hist) (img : w64 → Data → IProp GF)
    (ko : Option (w64 × Data)) (i : w64) : IProp GF :=
  match ko with
  | some (j, Dj) => if i = j then reviveG R sd V' img (some (j, Dj)) else iprop(emp)
  | none => iprop(emp)

end gdefs

/-- The revived index. -/
def kidx (ko : Option (w64 × Data)) : Option w64 := ko.map Prod.fst

/-- The new generation's files: the old ones kept (`keepM`) and the revived one. -/
def keepMK (V' : Hist) (J : Ino) (E : GMap w64 Unit) (M : GMap w64 Data) (ko : Option (w64 × Data))
    (i : w64) : Option Data :=
  match ko with
  | some (j, Dj) => if i = j then some Dj else keepM V' J E M i
  | none => keepM V' J E M i

theorem keepMK_ne {V' : Hist} {J : Ino} {E : GMap w64 Unit} {M : GMap w64 Data} {ko : Option (w64 × Data)}
    {i : w64} (hk : ¬ ∃ Dj, ko = some (i, Dj)) : keepMK V' J E M ko i = keepM V' J E M i := by
  rcases ko with _ | ⟨j, Dj⟩
  · rfl
  · have h : ¬ i = j := fun h => by subst h; exact hk ⟨Dj, rfl⟩
    simp only [keepMK, h, ↓reduceIte]

theorem kidx_ne {ko : Option (w64 × Data)} {i : w64} (hk : ¬ ∃ Dj, ko = some (i, Dj)) : kidx ko ≠ some i := by
  rcases ko with _ | ⟨j, Dj⟩
  · simp [kidx]
  · simp only [kidx, Option.map_some, ne_eq, Option.some.injEq]
    intro h; subst h; exact hk ⟨Dj, rfl⟩

section gdefs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

theorem reviveAt_ne (R : Roots) (sd : GoString) (V' : Hist) (img : w64 → Data → IProp GF)
    (ko : Option (w64 × Data)) (i : w64) (hk : ¬ ∃ Dj, ko = some (i, Dj)) :
    reviveAt R sd V' img ko i = iprop(emp) := by
  rcases ko with _ | ⟨j, Dj⟩
  · rfl
  · have h : ¬ i = j := fun h => by subst h; exact hk ⟨Dj, rfl⟩
    simp only [reviveAt, h, ↓reduceIte]

theorem reviveAt_eq (R : Roots) (sd : GoString) (V' : Hist) (img : w64 → Data → IProp GF) (i : w64) (Dj : Data) :
    reviveAt R sd V' img (some (i, Dj)) i = reviveG R sd V' img (some (i, Dj)) := by
  simp only [reviveAt, ↓reduceIte]

/-- No kit outside the list. -/
theorem bigSepL_reviveEmp (R : Roots) (sd : GoString) (V' : Hist) (img : w64 → Data → IProp GF)
    (ko : Option (w64 × Data)) :
    ∀ (l : List w64), (∀ j Dj, ko = some (j, Dj) → j ∉ l) → ⊢ [∗list] i ∈ l, reviveAt R sd V' img ko i
  | [], _ => by iapply BigSepL.bigSepL_nil.2; iempintro
  | a :: l, h => by
    iapply BigSepL.bigSepL_cons.2
    rw [reviveAt_ne R sd V' img ko a (fun ⟨Dj, hk⟩ => h a Dj hk (List.mem_cons_self ..))]
    isplitl []
    · iempintro
    iapply bigSepL_reviveEmp R sd V' img ko l (fun j Dj hk hm => h j Dj hk (List.mem_cons_of_mem _ hm))

/-- **The kit spread over a list holding its index once.** -/
theorem bigSepL_revive (R : Roots) (sd : GoString) (V' : Hist) (img : w64 → Data → IProp GF)
    (ko : Option (w64 × Data)) :
    ∀ (l : List w64), l.Nodup → (∀ j Dj, ko = some (j, Dj) → j ∈ l) →
    reviveG R sd V' img ko ⊢ [∗list] i ∈ l, reviveAt R sd V' img ko i
  | [], _, h => by
    rcases ko with _ | ⟨j, Dj⟩
    · iintro -; iapply BigSepL.bigSepL_nil.2; iempintro
    · exact absurd (h j Dj rfl) List.not_mem_nil
  | a :: l, hl, h => by
    have hl' := List.nodup_cons.1 hl
    by_cases ha : ∃ Dj, ko = some (a, Dj)
    · obtain ⟨Dj, rfl⟩ := ha
      iintro Hk
      iapply BigSepL.bigSepL_cons.2
      rw [reviveAt_eq]
      iframe Hk
      iapply bigSepL_reviveEmp R sd V' img (some (a, Dj)) l
        (fun j Dj' hk hm => by
          simp only [Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨rfl, -⟩ := hk
          exact hl'.1 hm)
    · iintro Hk
      iapply BigSepL.bigSepL_cons.2
      rw [reviveAt_ne R sd V' img ko a ha]
      isplitl []
      · iempintro
      iapply bigSepL_revive R sd V' img ko l hl'.2 (fun j Dj hk => by
        rcases List.mem_cons.1 (h j Dj hk) with he | hm
        · subst he; exact absurd ⟨Dj, hk⟩ ha
        · exact hm) $$ Hk

end gdefs2

/-! ### One index across the crash, generic in the old files' invariants -/

section step
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext] [go.BasicIntoValInj]
variable [sem : go.Semantics]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- `old_dir` over `keptJ`: an old file's path is under `sd`, at `J`. -/
theorem old_dirJ (L : GooseLocalGS GF) (R : Roots) (sd d b : GoString) (i : w64) (J j : Ino) (dq : DFrac)
    (hb : NameOk b) (hp : snap.snapDBPath sd i = child d b) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osPathS (L := L) R d dq j -∗ ⌜d = sd ∧ b = snap.snapDBName i ∧ j = J⌝ := by
  rw [bootSnap.snapDBPath_child] at hp
  obtain ⟨rfl, rfl⟩ := child_inj (snap.snapDBName_nameOk i) hb hp
  unfold keptJ
  iintro #Hk Hp
  ihave %h := Hk $$ %dq %j Hp
  ipureintro; exact ⟨rfl, rfl, h⟩

/-- **A file of the old generation at index `i`, across the crash** (`step_file`, generic in the old file's
invariants, the new one raw at `R`). -/
theorem stepG_file (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (i : w64) (Dt : Data)
    (hJ : lookupH R V' sd = some (.dir J))
    (hDl : ∀ x ∈ Dl, V'.now.entry J (snap.snapDBName i) ≠ some (.file x))
    (P : Ino → Option Node → Prop) (hP : ∀ x v, P x v → v = none ∨ v = some (.file x))
    (Oi : IProp GF) (Sh : Roots → IProp GF) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      fileG (hG := ⟨G, L⟩) Oi Sh (snap.snapDBPath sd i) Dt P -∗
      slotR (hG := ⟨G, L'⟩) R sd J V' i ={⊤}=∗
      ∃ Dn : List Ino, ⌜∀ x ∈ Dn, V'.now.entry J (snap.snapDBName i) = some (.file x)⌝ ∗
        ⌜∃ x, P x (V'.now.entry J (snap.snapDBName i))⌝ ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (Dn ++ Dl) tt V' ∗
        ((⌜V'.now.entry J (snap.snapDBName i) = none⌝ ∗
            freeG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) (snap.snapDBPath sd i)) ∨
          (⌜(V'.now.entry J (snap.snapDBName i)).isSome⌝ ∗
            fileG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) (snap.snapDBPath sd i) Dt durNamed)) := by
  iintro #Hk #HshR #HE Hcr Hf Hs
  unfold fileG
  icases Hf with ⟨%R0, %d, %b, %dq, %j, %qc, %h, %x, %hp, -, Hsh0, Hp, -, Hn, #Hnc, Hfh⟩
  obtain ⟨hpe, hb, -, -⟩ := hp
  iunfold shEq at HE
  imod HE $$ %R0 %Dl Hsh0 Hcr with ⟨%hR0, Hcr⟩
  subst R0
  ihave %hdj := old_dirJ L R sd d b i J j dq hb hpe $$ Hk Hp
  obtain ⟨hd, hbn, hjJ⟩ := hdj
  subst d b j
  imod nameCrash_crash Q L L' Dl tt V' R J (snap.snapDBName i) (DFrac.own 1) h (P x) ⊤
    CoPset.subseteq_top $$ HshR Hcr Hn Hnc with ⟨%hPv, Hcr, -⟩
  unfold slotR
  icases Hs with ⟨%dq', %qc', Hp', Hc', Hn', %hfits'⟩
  imod osCommitLb_zero (L := L') with #H0
  have hcur := namesOf_cur V' J (snap.snapDBName i)
  rcases hP x _ hPv with hv | hv
  · imodintro
    iexists []
    rw [List.nil_append]
    iframe Hcr
    isplitr
    · ipureintro; intro y hy; simp at hy
    isplitr
    · ipureintro; exact ⟨x, hPv⟩
    ileft
    isplitr
    · ipureintro; exact hv
    unfold freeG nameCrash rootsIs
    iexists R, sd, snap.snapDBName i, dq', J, qc', namesOf V' J (.only [snap.snapDBName i])
    isplitr
    · ipureintro
      exact ⟨bootSnap.snapDBPath_child sd i, snap.snapDBName_nameOk i, by rw [hcur, hv], hfits'⟩
    isplitr; · iempintro
    isplitr; · ipureintro; rfl
    iframe Hp' Hc' Hn'
    iexists 0
    iframe H0
    ipureintro
    exact crashLeaves_mono (crashLeaves_fresh V' hV J (snap.snapDBName i)) (fun v h => h.trans hv)
  · have hx : x ∉ Dl := fun hm => hDl x hm hv
    have hnm : Named V'.now x := ⟨J, snap.snapDBName i, hv⟩
    ihave Hfh : fileHoldsMDur (hG := ⟨G, L⟩) x Dt $$ [Hfh]
    · iunfold fileHoldsMDurS at Hfh
      iunfold fileHoldsMDur
      icases Hfh with ⟨%m, %bs, Hm, Hb, %hf, Hr⟩
      obtain ⟨h1, h2, h3, h4, -, -, h7, h8⟩ := hf
      iexists m, bs
      iframe Hm Hb Hr
      ipureintro; exact ⟨h1, h2, h3, h4, h7, h8⟩
    icases fileHoldsMDurS_crash Q L L' Dl tt V' x hx hnm Dt $$ Hcr Hfh with ⟨Hfh', Hcr⟩
    imodintro
    iexists [x]
    rw [List.singleton_append]
    iframe Hcr
    isplitr
    · ipureintro; intro y hy; simp at hy; subst hy; exact hv
    isplitr
    · ipureintro; exact ⟨x, hPv⟩
    iright
    isplitr
    · ipureintro; rw [hv]; rfl
    unfold nameCrash rootsIs
    iexists R, sd, snap.snapDBName i, dq', J, qc', namesOf V' J (.only [snap.snapDBName i]), x
    isplitr
    · ipureintro
      exact ⟨bootSnap.snapDBPath_child sd i, snap.snapDBName_nameOk i, by rw [hcur, hv], hfits'⟩
    isplitr; · iempintro
    isplitr; · ipureintro; rfl
    iframe Hp' Hc' Hn' Hfh'
    iexists 0
    iframe H0
    ipureintro
    exact crashLeaves_mono (crashLeaves_fresh V' hV J (snap.snapDBName i)) (fun v h => h.trans hv)

/-- **A free name of the old generation at index `i`, across the crash** (`step_free`, generic). -/
theorem stepG_free (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (i : w64)
    (hJ : lookupH R V' sd = some (.dir J)) (Oi : IProp GF) (Sh : Roots → IProp GF) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      freeG (hG := ⟨G, L⟩) Oi Sh (snap.snapDBPath sd i) -∗
      slotR (hG := ⟨G, L'⟩) R sd J V' i ={⊤}=∗
      ⌜V'.now.entry J (snap.snapDBName i) = none⌝ ∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' ∗
      freeG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) (snap.snapDBPath sd i) := by
  iintro #Hk #HshR #HE Hcr Hf Hs
  unfold freeG
  icases Hf with ⟨%R0, %d, %b, %dq, %j, %qc, %h, %hp, -, Hsh0, Hp, -, Hn, #Hnc⟩
  obtain ⟨hpe, hb, -, -⟩ := hp
  iunfold shEq at HE
  imod HE $$ %R0 %Dl Hsh0 Hcr with ⟨%hR0, Hcr⟩
  subst R0
  ihave %hdj := old_dirJ L R sd d b i J j dq hb hpe $$ Hk Hp
  obtain ⟨hd, hbn, hjJ⟩ := hdj
  subst d b j
  imod nameCrash_crash Q L L' Dl tt V' R J (snap.snapDBName i) (DFrac.own 1) h (· = none) ⊤
    CoPset.subseteq_top $$ HshR Hcr Hn Hnc with ⟨%hv, Hcr, -⟩
  unfold slotR
  icases Hs with ⟨%dq', %qc', Hp', Hc', Hn', %hfits'⟩
  imod osCommitLb_zero (L := L') with #H0
  have hcur := namesOf_cur V' J (snap.snapDBName i)
  imodintro
  iframe Hcr
  isplitr
  · ipureintro; exact hv
  unfold nameCrash rootsIs
  iexists R, sd, snap.snapDBName i, dq', J, qc', namesOf V' J (.only [snap.snapDBName i])
  isplitr
  · ipureintro
    exact ⟨bootSnap.snapDBPath_child sd i, snap.snapDBName_nameOk i, by rw [hcur, hv], hfits'⟩
  isplitr; · iempintro
  isplitr; · ipureintro; rfl
  iframe Hp' Hc' Hn'
  iexists 0
  iframe H0
  ipureintro
  exact crashLeaves_mono (crashLeaves_fresh V' hV J (snap.snapDBName i)) (fun v h => h.trans hv)

/-- What the old generation holds at index `i`, over `Oi` and `Sh` (`oldAt`'s form). -/
def oldAtG (L : GooseLocalGS GF) (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString)
    (img : w64 → Data → IProp GF) (E : GMap w64 Unit) (M : GMap w64 Data) (F : GMap w64 Unit) (i : w64) :
    IProp GF :=
  iprop(optF (M !! ·) (fun i D => fileOldG (hG := ⟨G, L⟩) Oi Sh sd img E i D) i ∗
    optF (F !! ·) (fun i _ => freeG (hG := ⟨G, L⟩) Oi Sh (snap.snapDBPath sd i)) i)

/-- What the new generation holds at index `i`, raw at `R` (`newAt`'s form). -/
def newAtR (L' : GooseLocalGS GF) (R : Roots) (V' : Hist) (J : Ino) (sd : GoString)
    (img : w64 → Data → IProp GF) (E : GMap w64 Unit) (M : GMap w64 Data) (F : GMap w64 Unit) (i : w64) :
    IProp GF :=
  iprop(optF (keepM V' J E M) (fun i D => fileOldG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) sd img E i D) i ∗
    optF (keepF V' J E M F) (fun i _ => freeG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) (snap.snapDBPath sd i)) i)

/-- **Index `i` across the crash** (`step_index`, generic). -/
theorem stepG_index (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (img : w64 → Data → IProp GF)
    (E : GMap w64 Unit) (M : GMap w64 Data) (F : GMap w64 Unit)
    (hMF : ∀ i, F !! i ≠ none ↔ (E !! i = none ∧ M !! i = none)) (i : w64)
    (hJ : lookupH R V' sd = some (.dir J))
    (hDl : ∀ x ∈ Dl, V'.now.entry J (snap.snapDBName i) ≠ some (.file x))
    (Oi : IProp GF) (Sh : Roots → IProp GF) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      oldAtG L Oi Sh sd img E M F i -∗ slotR (hG := ⟨G, L'⟩) R sd J V' i ={⊤}=∗
      ∃ Dn : List Ino, ⌜∀ x ∈ Dn, V'.now.entry J (snap.snapDBName i) = some (.file x)⌝ ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (Dn ++ Dl) tt V' ∗
        newAtR L' R V' J sd img E M F i := by
  classical
  iintro #Hk #HshR #HE Hcr Ho Hs
  unfold oldAtG newAtR
  icases Ho with ⟨HoM, HoF⟩
  cases hMi : M !! i with
  | some D =>
    have hFi : F !! i = none := by
      cases h : F !! i with
      | none => rfl
      | some _ => exact absurd ((hMF i).1 (by rw [h]; simp)).2 (by rw [hMi]; simp)
    rw [optF_some (f := (M !! ·)) hMi]
    unfold fileOldG
    icases HoM with ⟨Hd, #Himg⟩
    icases Hd with (⟨%hE, Hf⟩ | ⟨%hE, Hf⟩)
    · imod stepG_file Q L L' Dl tt V' hV R J sd i D hJ hDl durNamed
        (fun x v h => Or.inr h) Oi Sh $$ Hk HshR HE Hcr Hf Hs with ⟨%Dn, %hDn, %hPx, Hcr, Hout⟩
      obtain ⟨x, hPx⟩ := hPx
      have hkp : keepP V' J E i := Or.inr hE
      have hkM : keepM V' J E M i = some D := by simp [keepM, hMi, hkp]
      have hkF : keepF V' J E M F i = none := by simp [keepF, hMi, hkp]
      rw [optF_some hkM, optF_none hkF]
      icases Hout with (⟨%hv, -⟩ | ⟨-, Hf⟩)
      · exfalso; unfold durNamed at hPx; rw [hv] at hPx; cases hPx
      imodintro
      iexists Dn
      iframe Hcr
      isplitr
      · ipureintro; exact hDn
      isplitl [Hf]
      · try unfold fileOldG
        isplitl [Hf]
        · ileft; iframe Hf; ipureintro; exact hE
        iexact Himg
      iempintro
    · imod stepG_file Q L L' Dl tt V' hV R J sd i D hJ hDl pendNamed
        (fun x v h => h) Oi Sh $$ Hk HshR HE Hcr Hf Hs with ⟨%Dn, %hDn, -, Hcr, Hout⟩
      icases Hout with (⟨%hv, Hfr⟩ | ⟨%hv, Hf⟩)
      · have hkp : ¬ keepP V' J E i := by
          unfold keepP; rw [hv]; simp [hE]
        have hkM : keepM V' J E M i = none := by simp [keepM, hMi, hkp]
        have hkF : keepF V' J E M F i = some () := by simp [keepF, hMi, hkp]
        rw [optF_none hkM, optF_some hkF]
        imodintro
        iexists Dn
        iframe Hcr Hfr
        ipureintro; exact hDn
      · have hkp : keepP V' J E i := Or.inl hv
        have hkM : keepM V' J E M i = some D := by simp [keepM, hMi, hkp]
        have hkF : keepF V' J E M F i = none := by simp [keepF, hMi, hkp]
        rw [optF_some hkM, optF_none hkF]
        imodintro
        iexists Dn
        iframe Hcr
        isplitr
        · ipureintro; exact hDn
        isplitl [Hf]
        · try unfold fileOldG
          isplitl [Hf]
          · iright
            isplitr
            · ipureintro; exact hE
            iapply fileG_mono (hG := ⟨G, L'⟩) _ _ _ _ durNamed pendNamed (fun x v h => Or.inr h) $$ Hf
          iexact Himg
        iempintro
  | none =>
    have hkM : keepM V' J E M i = none := by unfold keepM; rw [hMi]
    have hkF : keepF V' J E M F i = F !! i := by unfold keepF; rw [hMi]
    rw [optF_none hkM]
    cases hFi : F !! i with
    | some u =>
      rw [optF_some (f := (F !! ·)) hFi, optF_some (f := keepF V' J E M F) (hkF.trans hFi)]
      imod stepG_free Q L L' Dl tt V' hV R J sd i hJ Oi Sh $$ Hk HshR HE Hcr HoF Hs with ⟨-, Hcr, Hfr⟩
      imodintro
      iexists []
      rw [List.nil_append]
      iframe Hcr Hfr
      ipureintro; intro x hx; simp at hx
    | none =>
      rw [optF_none (f := keepF V' J E M F) (hkF.trans hFi)]
      imodintro
      iexists []
      rw [List.nil_append]
      iframe Hcr
      ipureintro; exact ⟨fun x hx => by simp at hx, trivial, trivial⟩

/-- **Every index of `l` across the crash** (`loop`, generic). -/
theorem loopG (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (img : w64 → Data → IProp GF)
    (E : GMap w64 Unit) (M : GMap w64 Data) (F : GMap w64 Unit)
    (hMF : ∀ i, F !! i ≠ none ↔ (E !! i = none ∧ M !! i = none))
    (hJ : lookupH R V' sd = some (.dir J))
    (huniq : ∀ j1 b1 j2 b2 n, V'.now.entry j1 b1 = some n → V'.now.entry j2 b2 = some n →
      j1 = j2 ∧ b1 = b2) (Oi : IProp GF) (Sh : Roots → IProp GF) :
    ∀ (l : List w64) (Dl : List Ino), l.Nodup →
    (∀ x ∈ Dl, ∀ i ∈ l, V'.now.entry J (snap.snapDBName i) ≠ some (.file x)) →
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      ([∗list] i ∈ l, oldAtG L Oi Sh sd img E M F i ∗ slotR (hG := ⟨G, L'⟩) R sd J V' i) ={⊤}=∗
      ∃ D' : List Ino, crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D' ++ Dl) tt V' ∗
        [∗list] i ∈ l, newAtR L' R V' J sd img E M F i
  | [], Dl, _, _ => by
    iintro #Hk #HshR #HE Hcr -
    imodintro
    iexists []
    rw [List.nil_append]
    iframe Hcr
    iapply BigSepL.bigSepL_nil.2; iempintro
  | i :: l, Dl, hl, hDl => by
    have hl' := List.nodup_cons.1 hl
    iintro #Hk #HshR #HE Hcr H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨Ho, Hs⟩, H⟩
    imod stepG_index Q L L' Dl tt V' hV R J sd img E M F hMF i hJ
      (fun x hx => hDl x hx i (List.mem_cons_self ..)) Oi Sh $$ Hk HshR HE Hcr Ho Hs
      with ⟨%Dn, %hDn, Hcr, Hn⟩
    imod loopG Q L L' tt V' hV R J sd img E M F hMF hJ huniq Oi Sh l (Dn ++ Dl) hl'.2
      (fun x hx i' hi' he => by
        rcases List.mem_append.1 hx with hx | hx
        · have h1 := hDn x hx
          obtain ⟨-, hb⟩ := huniq _ _ _ _ _ he h1
          have := bootSnap.snapDBName_inj hb
          subst this; exact hl'.1 hi'
        · exact hDl x hx i' (List.mem_cons_of_mem _ hi') he) $$ Hk HshR HE Hcr H with ⟨%D', Hcr, H⟩
    imodintro
    iexists D' ++ Dn
    rw [List.append_assoc]
    iframe Hcr
    iapply BigSepL.bigSepL_cons.2
    iframe Hn H

/-! #### The revived index across the crash (#92 d4 M′ C3) -/

theorem keptJ_at (L : GooseLocalGS GF) (R : Roots) (sd : GoString) (J j : Ino) (dq : DFrac) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osPathS (L := L) R sd dq j -∗ ⌜j = J⌝ := by
  unfold keptJ
  iintro #Hk Hp
  iapply Hk $$ %dq %j Hp

/-- A whole claim and a half claim on one name are not both held. -/
theorem osNames_whole_half (L : GooseLocalGS GF) (J : Ino) (b : GoString) (h h' : NamesH) :
    ⊢ osNames (L := L) J (.only [b]) (DFrac.own 1) h' -∗
      osNames (L := L) J (.only [b]) (DFrac.own (1 : Qp).half) h -∗ False := by
  have hne : NameSet.only [b] ≠ .only [] := by simp
  rw [osNames_of_ne _ _ hne, osNames_of_ne _ _ hne]
  iintro H1 H2
  icases gElem_valid_2 _ _ _ _ _ _ _ $$ H1 H2 with %hv
  exact absurd hv.1 (dfrac_own_one_op_invalid _)

/-- **The kit's index is no file of the old contents** (their claim there is whole). -/
theorem reviveG_exclF (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino) (tt : Bool)
    (V' : Hist) (R : Roots) (J : Ino) (sd : GoString) (img : w64 → Data → IProp GF) (j : w64) (Dj D : Data)
    (P : Ino → Option Node → Prop) (Oi : IProp GF) (Sh : Roots → IProp GF) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      reviveG (hG := ⟨G, L⟩) R sd V' img (some (j, Dj)) -∗
      fileG (hG := ⟨G, L⟩) Oi Sh (snap.snapDBPath sd j) D P ={⊤}=∗ False := by
  iintro #Hk #HE Hcr Hkit Hf
  unfold fileG
  icases Hf with ⟨%R0, %d, %b, %dq, %j0, %qc, %h, %x, %hp, -, Hsh0, Hp, -, Hn, -, -⟩
  obtain ⟨hpe, hb, -, -⟩ := hp
  iunfold shEq at HE
  imod HE $$ %R0 %Dl Hsh0 Hcr with ⟨%hR0, -⟩
  subst R0
  ihave %hdj := old_dirJ L R sd d b j J j0 dq hb hpe $$ Hk Hp
  obtain ⟨hd, hbn, hjJ⟩ := hdj
  subst d b j0
  unfold reviveG
  icases Hkit with ⟨%Js, %dq', %h', %x', Hp', Hn', -⟩
  ihave %hJs := keptJ_at L R sd J Js dq' $$ Hk Hp'
  subst hJs
  imodintro
  iapply osNames_whole_half L Js (snap.snapDBName j) h' h $$ Hn Hn'

/-- **The kit's index is no free name of the old contents** (their claim there is whole). -/
theorem reviveG_exclFree (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino) (tt : Bool)
    (V' : Hist) (R : Roots) (J : Ino) (sd : GoString) (img : w64 → Data → IProp GF) (j : w64) (Dj : Data)
    (Oi : IProp GF) (Sh : Roots → IProp GF) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      reviveG (hG := ⟨G, L⟩) R sd V' img (some (j, Dj)) -∗
      freeG (hG := ⟨G, L⟩) Oi Sh (snap.snapDBPath sd j) ={⊤}=∗ False := by
  iintro #Hk #HE Hcr Hkit Hf
  unfold freeG
  icases Hf with ⟨%R0, %d, %b, %dq, %j0, %qc, %h, %hp, -, Hsh0, Hp, -, Hn, -⟩
  obtain ⟨hpe, hb, -, -⟩ := hp
  iunfold shEq at HE
  imod HE $$ %R0 %Dl Hsh0 Hcr with ⟨%hR0, -⟩
  subst R0
  ihave %hdj := old_dirJ L R sd d b j J j0 dq hb hpe $$ Hk Hp
  obtain ⟨hd, hbn, hjJ⟩ := hdj
  subst d b j0
  unfold reviveG
  icases Hkit with ⟨%Js, %dq', %h', %x', Hp', Hn', -⟩
  ihave %hJs := keptJ_at L R sd J Js dq' $$ Hk Hp'
  subst hJs
  imodintro
  iapply osNames_whole_half L Js (snap.snapDBName j) h' h $$ Hn Hn'

/-- **The kit's index is in neither of the old contents' maps.** -/
theorem reviveG_notIn (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino) (tt : Bool)
    (V' : Hist) (R : Roots) (J : Ino) (sd : GoString) (img : w64 → Data → IProp GF) (E : GMap w64 Unit)
    (M : GMap w64 Data) (F : GMap w64 Unit) (ko : Option (w64 × Data)) (Oi : IProp GF) (Sh : Roots → IProp GF) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      reviveG (hG := ⟨G, L⟩) R sd V' img ko -∗
      ([∗map] i ↦ D ∈ M, fileOldG (hG := ⟨G, L⟩) Oi Sh sd img E i D) -∗
      ([∗map] i ↦ _x ∈ F, freeG (hG := ⟨G, L⟩) Oi Sh (snap.snapDBPath sd i)) ={⊤}=∗
      ⌜∀ j Dj, ko = some (j, Dj) → M !! j = none ∧ F !! j = none⌝ ∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' ∗
      reviveG (hG := ⟨G, L⟩) R sd V' img ko ∗
      ([∗map] i ↦ D ∈ M, fileOldG (hG := ⟨G, L⟩) Oi Sh sd img E i D) ∗
      ([∗map] i ↦ _x ∈ F, freeG (hG := ⟨G, L⟩) Oi Sh (snap.snapDBPath sd i)) := by
  rcases ko with _ | ⟨j, Dj⟩
  · iintro #Hk #HE Hcr Hkit HM HF
    imodintro
    iframe Hcr Hkit HM HF
    ipureintro; intro j Dj h; cases h
  iintro #Hk #HE Hcr Hkit HM HF
  cases hMj : M !! j with
  | some D =>
    ihave Hx := (BigSepM.bigSepM_lookup (Φ := fun i D => fileOldG (hG := ⟨G, L⟩) Oi Sh sd img E i D)
      (m := M) (i := j) (x := D) hMj) $$ HM
    unfold fileOldG
    icases Hx with ⟨Hd, -⟩
    icases Hd with (⟨-, Hf⟩ | ⟨-, Hf⟩)
    · imod reviveG_exclF Q L L' Dl tt V' R J sd img j Dj D durNamed Oi Sh $$ Hk HE Hcr Hkit Hf with %hf
      exact hf.elim
    · imod reviveG_exclF Q L L' Dl tt V' R J sd img j Dj D pendNamed Oi Sh $$ Hk HE Hcr Hkit Hf with %hf
      exact hf.elim
  | none =>
    cases hFj : F !! j with
    | some u =>
      ihave Hx := (BigSepM.bigSepM_lookup (Φ := fun i (_ : Unit) =>
        freeG (hG := ⟨G, L⟩) Oi Sh (snap.snapDBPath sd i)) (m := F) (i := j) (x := u) hFj) $$ HF
      imod reviveG_exclFree Q L L' Dl tt V' R J sd img j Dj Oi Sh $$ Hk HE Hcr Hkit Hx with %hf
      exact hf.elim
    | none =>
      imodintro
      iframe Hcr Hkit HM HF
      ipureintro
      intro j' Dj' h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨hMj, hFj⟩

/-- **The kit across the crash** (`stepG_file`'s kept file, from the kit): the file the crash left at `<j>.snap.db`
settled at the new generation, under the new claim (the old half claim is not needed: the entry is the kit's). -/
theorem stepG_fileK (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (img : w64 → Data → IProp GF) (j : w64)
    (Dj : Data) (hDl : ∀ x ∈ Dl, V'.now.entry J (snap.snapDBName j) ≠ some (.file x)) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      reviveG (hG := ⟨G, L⟩) R sd V' img (some (j, Dj)) -∗
      slotR (hG := ⟨G, L'⟩) R sd J V' j ={⊤}=∗
      ∃ Dn : List Ino, ⌜∀ x ∈ Dn, V'.now.entry J (snap.snapDBName j) = some (.file x)⌝ ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (Dn ++ Dl) tt V' ∗
        fileG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) (snap.snapDBPath sd j) Dj durNamed ∗ □ img j Dj := by
  iintro #Hk Hcr Hkit Hs
  unfold reviveG
  icases Hkit with ⟨%Js, %dq, %h, %x, Hp, -, %hv, Hfh, #Himg⟩
  ihave %hJs := keptJ_at L R sd J Js dq $$ Hk Hp
  subst hJs
  have hx : x ∉ Dl := fun hm => hDl x hm hv
  have hnm : Named V'.now x := ⟨Js, snap.snapDBName j, hv⟩
  ihave Hfh : fileHoldsMDur (hG := ⟨G, L⟩) x Dj $$ [Hfh]
  · iunfold fileHoldsMDurS at Hfh
    iunfold fileHoldsMDur
    icases Hfh with ⟨%m, %bs, Hm, Hb, %hf, Hr⟩
    obtain ⟨h1, h2, h3, h4, -, -, h7, h8⟩ := hf
    iexists m, bs
    iframe Hm Hb Hr
    ipureintro; exact ⟨h1, h2, h3, h4, h7, h8⟩
  icases fileHoldsMDurS_crash Q L L' Dl tt V' x hx hnm Dj $$ Hcr Hfh with ⟨Hfh', Hcr⟩
  unfold slotR
  icases Hs with ⟨%dq', %qc', Hp', Hc', Hn', %hfits'⟩
  imod osCommitLb_zero (L := L') with #H0
  have hcur := namesOf_cur V' Js (snap.snapDBName j)
  imodintro
  iexists [x]
  rw [List.singleton_append]
  iframe Hcr Himg
  isplitr
  · ipureintro; intro y hy; simp at hy; subst hy; exact hv
  unfold fileG nameCrash rootsIs
  iexists R, sd, snap.snapDBName j, dq', Js, qc', namesOf V' Js (.only [snap.snapDBName j]), x
  isplitr
  · ipureintro
    exact ⟨bootSnap.snapDBPath_child sd j, snap.snapDBName_nameOk j, by rw [hcur, hv], hfits'⟩
  isplitr; · iempintro
  isplitr; · ipureintro; rfl
  iframe Hp' Hc' Hn' Hfh'
  iexists 0
  iframe H0
  ipureintro
  exact crashLeaves_mono (crashLeaves_fresh V' hV Js (snap.snapDBName j)) (fun v h => h.trans hv)

/-- What the new generation holds at index `i`, raw at `R`, with the revived index (`newAtR` over `keepMK`). -/
def newAtRK (L' : GooseLocalGS GF) (R : Roots) (V' : Hist) (J : Ino) (sd : GoString)
    (img : w64 → Data → IProp GF) (E : GMap w64 Unit) (M : GMap w64 Data) (F : GMap w64 Unit)
    (ko : Option (w64 × Data)) (i : w64) : IProp GF :=
  iprop(optF (keepMK V' J E M ko) (fun i D => fileOldG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) sd img E i D) i ∗
    optF (keepF V' J E M F) (fun i _ => freeG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) (snap.snapDBPath sd i)) i)

/-- **Index `i` across the crash, with the revived index** (`stepG_index`, the kit's index stepped from the kit). -/
theorem stepG_indexK (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (img : w64 → Data → IProp GF)
    (E : GMap w64 Unit) (M : GMap w64 Data) (F : GMap w64 Unit)
    (hMF : ∀ i, F !! i ≠ none ↔ (E !! i = none ∧ M !! i = none)) (ko : Option (w64 × Data))
    (hko : ∀ j Dj, ko = some (j, Dj) → M !! j = none ∧ F !! j = none) (i : w64)
    (hJ : lookupH R V' sd = some (.dir J))
    (hDl : ∀ x ∈ Dl, V'.now.entry J (snap.snapDBName i) ≠ some (.file x))
    (Oi : IProp GF) (Sh : Roots → IProp GF) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      oldAtG L Oi Sh sd img E M F i -∗ slotR (hG := ⟨G, L'⟩) R sd J V' i -∗
      reviveAt (hG := ⟨G, L⟩) R sd V' img ko i ={⊤}=∗
      ∃ Dn : List Ino, ⌜∀ x ∈ Dn, V'.now.entry J (snap.snapDBName i) = some (.file x)⌝ ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (Dn ++ Dl) tt V' ∗
        newAtRK L' R V' J sd img E M F ko i := by
  classical
  by_cases hk : ∃ Dj, ko = some (i, Dj)
  · obtain ⟨Dj, rfl⟩ := hk
    obtain ⟨hMi, hFi⟩ := hko i Dj rfl
    have hEi : E !! i ≠ none := fun hE => (hMF i).2 ⟨hE, hMi⟩ hFi
    have hkM : keepMK V' J E M (some (i, Dj)) i = some Dj := by simp [keepMK]
    have hkF : keepF V' J E M F i = none := by unfold keepF; rw [hMi]; exact hFi
    rw [reviveAt_eq (hG := ⟨G, L⟩)]
    unfold newAtRK
    rw [optF_some hkM, optF_none hkF]
    iintro #Hk #HshR #HE Hcr - Hs Hkit
    imod stepG_fileK Q L L' Dl tt V' hV R J sd img i Dj hDl $$ Hk Hcr Hkit Hs with ⟨%Dn, %hDn, Hcr, Hf, #Himg⟩
    imodintro
    iexists Dn
    iframe Hcr
    isplitr
    · ipureintro; exact hDn
    isplitl [Hf]
    · unfold fileOldG
      isplitl [Hf]
      · ileft; iframe Hf; ipureintro; exact hEi
      iexact Himg
    iempintro
  · rw [reviveAt_ne (hG := ⟨G, L⟩) _ _ _ _ ko i hk]
    have hopt : ∀ (Φ : w64 → Data → IProp GF),
        optF (keepMK V' J E M ko) Φ i = optF (keepM V' J E M) Φ i := fun Φ => by
      unfold optF; rw [keepMK_ne hk]
    unfold newAtRK
    rw [hopt]
    iintro #Hk #HshR #HE Hcr Ho Hs -
    imod stepG_index Q L L' Dl tt V' hV R J sd img E M F hMF i hJ hDl Oi Sh $$ Hk HshR HE Hcr Ho Hs
      with ⟨%Dn, %hDn, Hcr, Hn⟩
    iunfold newAtR at Hn
    imodintro
    iexists Dn
    iframe Hcr Hn
    ipureintro; exact hDn

/-- **Every index of `l` across the crash, with the revived index** (`loopG`). -/
theorem loopGK (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (img : w64 → Data → IProp GF)
    (E : GMap w64 Unit) (M : GMap w64 Data) (F : GMap w64 Unit)
    (hMF : ∀ i, F !! i ≠ none ↔ (E !! i = none ∧ M !! i = none)) (ko : Option (w64 × Data))
    (hko : ∀ j Dj, ko = some (j, Dj) → M !! j = none ∧ F !! j = none)
    (hJ : lookupH R V' sd = some (.dir J))
    (huniq : ∀ j1 b1 j2 b2 n, V'.now.entry j1 b1 = some n → V'.now.entry j2 b2 = some n →
      j1 = j2 ∧ b1 = b2) (Oi : IProp GF) (Sh : Roots → IProp GF) :
    ∀ (l : List w64) (Dl : List Ino), l.Nodup →
    (∀ x ∈ Dl, ∀ i ∈ l, V'.now.entry J (snap.snapDBName i) ≠ some (.file x)) →
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      ([∗list] i ∈ l, (oldAtG L Oi Sh sd img E M F i ∗ slotR (hG := ⟨G, L'⟩) R sd J V' i) ∗
        reviveAt (hG := ⟨G, L⟩) R sd V' img ko i) ={⊤}=∗
      ∃ D' : List Ino, crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D' ++ Dl) tt V' ∗
        [∗list] i ∈ l, newAtRK L' R V' J sd img E M F ko i
  | [], Dl, _, _ => by
    iintro #Hk #HshR #HE Hcr -
    imodintro
    iexists []
    rw [List.nil_append]
    iframe Hcr
    iapply BigSepL.bigSepL_nil.2; iempintro
  | i :: l, Dl, hl, hDl => by
    have hl' := List.nodup_cons.1 hl
    iintro #Hk #HshR #HE Hcr H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨⟨Ho, Hs⟩, Hkt⟩, H⟩
    imod stepG_indexK Q L L' Dl tt V' hV R J sd img E M F hMF ko hko i hJ
      (fun x hx => hDl x hx i (List.mem_cons_self ..)) Oi Sh $$ Hk HshR HE Hcr Ho Hs Hkt
      with ⟨%Dn, %hDn, Hcr, Hn⟩
    imod loopGK Q L L' tt V' hV R J sd img E M F hMF ko hko hJ huniq Oi Sh l (Dn ++ Dl) hl'.2
      (fun x hx i' hi' he => by
        rcases List.mem_append.1 hx with hx | hx
        · have h1 := hDn x hx
          obtain ⟨-, hb⟩ := huniq _ _ _ _ _ he h1
          have := bootSnap.snapDBName_inj hb
          subst this; exact hl'.1 hi'
        · exact hDl x hx i' (List.mem_cons_of_mem _ hi') he) $$ Hk HshR HE Hcr H with ⟨%D', Hcr, H⟩
    imodintro
    iexists D' ++ Dn
    rw [List.append_assoc]
    iframe Hcr
    iapply BigSepL.bigSepL_cons.2
    iframe Hn H

end step

/-! ### The directory's claim and contents across the crash -/

section core
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext] [go.BasicIntoValInj]
variable [sem : go.Semantics]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [nec : FsNoErrAll]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The directory's claim across the crash**: the old generation's claim at `R` names the crashed tree's directory
`J`, is given back (for the invariant's closing), and the new generation's right pinned at `R` becomes the new
claim, with the facts at `n = 0` (the crash leaves no directory and no long name among the claim's names:
`snapDir_crash_law_holds`'s F1 steps). -/
theorem dirCrash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J J0 : Ino) (sd : GoString) (h0 : NamesH)
    (hJ : lookupH R V' sd = some (.dir J)) (E : CoPset) (hE : ↑osShN ⊆ E) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      dirR (hG := ⟨G, L⟩) R sd J0 h0 -∗ dirOwnRawR (hG := ⟨G, L'⟩) R sd J V' ={E}=∗
      ⌜J0 = J⌝ ∗ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' ∗
      dirR (hG := ⟨G, L⟩) R sd J0 h0 ∗
      dirR (hG := ⟨G, L'⟩) R sd J (namesOf V' J (.except snap.snapDirNames)) := by
  iintro #Hk #Hsh Hcr Hd0 Hown
  iunfold dirR at Hd0
  icases Hd0 with ⟨%q0, %qc0, %n0, Hp0, Hc0, Hn0, #Hlb0, %hnd0, %hsh0⟩
  iunfold dirOwnRawR at Hown
  icases Hown with ⟨%q1, %qc1, Hp1, Hc1, Hn1⟩
  irevert Hp0
  rw [← Qp.half_add_half q0]
  iintro Hp0
  icases (osPathS_frac (L := L) R sd q0.half q0.half J0).1 $$ Hp0 with ⟨Hp0, Hp0'⟩
  ihave #Hk' := Hk
  iunfold keptJ at Hk'
  ihave %hJJ := Hk' $$ Hp0'
  subst J0
  imod crashRest_region' Q L L' D tt V' R [((J, .except snap.snapDirNames, h0), DFrac.own 1)] n0
    E hE $$ Hsh Hcr [Hn0] Hlb0 with ⟨%hrc, Hcr, Hcl⟩
  · unfold osClaims; iapply BigSepL.bigSepL_singleton.2; iexact Hn0
  unfold osClaims
  icases BigSepL.bigSepL_singleton.1 $$ Hcl with Hn0
  have hnodir : ∀ (b : GoString), (NameSet.except snap.snapDirNames).Mem b → b ≠ go!".touch" →
      ∀ J' : Ino, V'.now.entry J b ≠ some (.dir J') := by
    intro b hb ht J'
    obtain ⟨K, -, hK, hv⟩ := hrc
    have hmem : ((J, .except snap.snapDirNames, h0) : Claim) ∈
        [((J, .except snap.snapDirNames, h0), DFrac.own 1)].map (·.1) := by
      simp
    rw [hv _ hmem b hb]
    exact hnd0 b hb ht K (fun xe hxe hlt => hK _ hmem xe.1 xe.2.1 xe.2.2 hxe hlt) J'
  have hshort : ∀ (b : GoString), (NameSet.except snap.snapDirNames).Mem b → V'.now.entry J b ≠ none →
      b.length ≤ 255 := by
    intro b hb hne
    obtain ⟨K, -, hK, hv⟩ := hrc
    have hmem : ((J, .except snap.snapDirNames, h0) : Claim) ∈
        [((J, .except snap.snapDirNames, h0), DFrac.own 1)].map (·.1) := by
      simp
    rw [hv _ hmem b hb] at hne
    exact hsh0 b hb K (fun xe hxe hlt => hK _ hmem xe.1 xe.2.1 xe.2.2 hxe hlt) hne
  imod osCommitLb_zero (L := L') with #H0
  imodintro
  isplitr
  · ipureintro; rfl
  iframe Hcr
  isplitl [Hp0 Hc0 Hn0]
  · iunfold dirR
    iexists q0.half, qc0, n0
    iframe Hp0 Hc0 Hn0 Hlb0
    ipureintro; exact ⟨hnd0, hsh0⟩
  iunfold dirR
  iexists q1, qc1, 0
  iframe Hp1 Hc1 Hn1 H0
  ipureintro
  refine ⟨fun b hb ht K _ J' h => ?_, fun b hb K _ hne => ?_⟩
  · rw [namesOf_nil_valAfterN V' hV J _ b hb K] at h
    exact hnodir b hb ht J' h
  · rw [namesOf_nil_valAfterN V' hV J _ b hb K] at hne
    exact hshort b hb hne

/-- (window, #92 7608694065) **The leftover probe file across a crash** (`bodyCrash`'s first step, alone): taken from
`crashRest` whole when the crashed tree names it, as the raw directory's `snapTouchOwn`. -/
theorem snapTouch_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (J : Ino) (hDt : ∀ x ∈ D, V'.now.entry J go!".touch" ≠ some (.file x)) :
    ⊢ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      ∃ Dt : List Ino, ⌜∀ x ∈ Dt, V'.now.entry J go!".touch" = some (.file x)⌝ ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (Dt ++ D) tt V' ∗
        snapTouchOwn (hG := ⟨G, L'⟩) (namesOf V' J (.except snap.snapDirNames)) := by
  classical
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  have hcurT : (namesOf V' J (.except snap.snapDirNames)).cur !! go!".touch" = V'.now.entry J go!".touch" := by
    unfold namesOf
    simp only
    rw [restrictN_lookup _ _ _ (show (NameSet.except snap.snapDirNames).Mem go!".touch" from
      fun hm => bootSnap.touch_not_snapName _ hm rfl), entsOf_lookup]
  iintro Hcr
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
  iexact Htk

/-- **`bodyCrash` with the contents named** (D10, I-S: `RestDB`'s snapshot facts): the durable names `E` cross the
crash unchanged and the files are `keepM`'s (a file kept iff its name is durable or still on disk). -/
theorem bodyCrashM (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (γd : GName)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF)
    (hJ : lookupH R V' sd = some (.dir J))
    (hD : ∀ x ∈ D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x))
    (hDt : ∀ x ∈ D, V'.now.entry J go!".touch" ≠ some (.file x))
    (Oi : IProp GF) (Sh : Roots → IProp GF) (M : GMap w64 Data) (E F : GMap w64 Unit)
    (hMF : ∀ i, F !! i ≠ none ↔ (E !! i = none ∧ M !! i = none)) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      □ (∀ j, Rm j -∗ Rm' j) -∗ □ (∀ j Dt, img j Dt -∗ img' j Dt) -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      ghostMapAuth γd 1 E -∗ ([∗map] i ↦ D ∈ M, fileOldG (hG := ⟨G, L⟩) Oi Sh sd img E i D) -∗
      ([∗map] i ↦ _x ∈ F, freeG (hG := ⟨G, L⟩) Oi Sh (snap.snapDBPath sd i)) -∗
      □ (∀ i, ⌜E !! i ≠ none⌝ → snapSaved (hG := ⟨G, L⟩) γd i) -∗ □ (∀ i, ⌜E !! i ≠ none ∧ M !! i = none⌝ → Rm i) -∗
      ([∗list] i ∈ snap.allW64, slotR (hG := ⟨G, L'⟩) R sd J V' i) ={⊤}=∗
      ∃ (D' : List Ino) (M' : GMap w64 Data) (F' : GMap w64 Unit), ⌜∀ i, M' !! i = keepM V' J E M i⌝ ∗
        ghostMapAuth γd 1 E ∗ ⌜∀ i, F' !! i ≠ none ↔ (E !! i = none ∧ M' !! i = none)⌝ ∗
        ([∗map] i ↦ D ∈ M', fileOldG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) sd img' E i D) ∗
        ([∗map] i ↦ _x ∈ F', freeG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) (snap.snapDBPath sd i)) ∗
        □ (∀ i, ⌜E !! i ≠ none⌝ → snapSaved (hG := ⟨G, L'⟩) γd i) ∗ □ (∀ i, ⌜E !! i ≠ none ∧ M' !! i = none⌝ → Rm' i) ∗
        snapTouchOwn (hG := ⟨G, L'⟩) (namesOf V' J (.except snap.snapDirNames)) ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D' ++ D) tt V' := by
  classical
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  iintro #Hk #Hsh #HE #Hrm #Himg Hcr Ha HM HF #HEs #HRm Hslots
  imod crashRest_treeWf' Q L L' D tt V' R ⊤ CoPset.subseteq_top $$ Hsh Hcr with ⟨%hwf, Hcr⟩
  ihave HM := map_toList _ snap.allW64 M bootSnap.allW64_nodup (fun i _ => bootSnap.mem_allW64 i) $$ HM
  ihave HF := map_toList _ snap.allW64 F bootSnap.allW64_nodup (fun i _ => bootSnap.mem_allW64 i) $$ HF
  ihave Hold := BigSepL.bigSepL_sep_eqv_symm.1 $$ [HM HF]
  · iframe HM HF
  ihave Hall := BigSepL.bigSepL_sep_eqv_symm.1 $$ [Hold Hslots]
  · iframe Hold Hslots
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
  imod loopG Q L L' tt V' hV R J sd img E M F hMF hJ hwf.2.2.2.2 Oi Sh snap.allW64 (Dt ++ D)
    bootSnap.allW64_nodup hDl $$ Hk Hsh HE Hcr [Hall] with ⟨%D', Hcr, Hnew⟩
  · unfold oldAtG; iexact Hall
  -- the new generation's maps
  unfold newAtR
  icases BigSepL.bigSepL_sep_eqv.1 $$ Hnew with ⟨HM', HF'⟩
  icases list_toMap _ _ snap.allW64 bootSnap.allW64_nodup $$ HM' with ⟨%M', %hM', -, HM'⟩
  icases list_toMap _ _ snap.allW64 bootSnap.allW64_nodup $$ HF' with ⟨%F', %hF', -, HF'⟩
  have hM'i : ∀ i, M' !! i = keepM V' J E M i := fun i => hM' i (bootSnap.mem_allW64 i)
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
  isplitr; · ipureintro; exact hM'i
  iframe Ha HM' HF'
  isplitr
  · ipureintro
    intro i
    rw [hF'i, hM'i]
    unfold keepF keepM
    cases hMi : M !! i with
    | some Dt =>
      by_cases hk : keepP V' J E i
      · simp only [hk, if_true]
        constructor
        · intro h; exact absurd rfl h
        · rintro ⟨-, h⟩; cases h
      · simp only [hk, if_false]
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
  have hMi : M !! i = none := by
    rw [hM'i] at hMi'
    unfold keepM at hMi'
    cases h : M !! i with
    | none => rfl
    | some Dt =>
      rw [h] at hMi'
      have hk : keepP V' J E i := Or.inr hEi
      simp [hk] at hMi'
  iapply Hrm
  iapply HRm $$ %i %(And.intro hEi hMi)

/-- **The directory's contents across the crash** (the body half of `snapDir_crash_law_holds`, generic in the old
files' invariants): the leftover probe file taken from `crashRest`, every index stepped (`loopG`), the new contents
raw at `R`, at `img'` and `Rm'` (`bodyCrashM` with the contents hidden). -/
theorem bodyCrash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (γd : GName)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF)
    (hJ : lookupH R V' sd = some (.dir J))
    (hD : ∀ x ∈ D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x))
    (hDt : ∀ x ∈ D, V'.now.entry J go!".touch" ≠ some (.file x))
    (Oi : IProp GF) (Sh : Roots → IProp GF) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      □ (∀ j, Rm j -∗ Rm' j) -∗ □ (∀ j Dt, img j Dt -∗ img' j Dt) -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      bodyG (hG := ⟨G, L⟩) Oi Sh sd γd img Rm -∗
      ([∗list] i ∈ snap.allW64, slotR (hG := ⟨G, L'⟩) R sd J V' i) ={⊤}=∗
      ∃ D' : List Ino, bodyG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) sd γd img' Rm' ∗
        snapTouchOwn (hG := ⟨G, L'⟩) (namesOf V' J (.except snap.snapDirNames)) ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D' ++ D) tt V' := by
  iintro #Hk #Hsh #HE #Hrm #Himg Hcr Hb Hslots
  iunfold bodyG at Hb
  icases Hb with ⟨%M, %E, %F, Ha, %hMF, HM, HF, #HEs, #HRm⟩
  imod bodyCrashM Q L L' D tt V' hV R J sd γd img img' Rm Rm' hJ hD hDt Oi Sh M E F hMF
    $$ Hk Hsh HE Hrm Himg Hcr Ha HM HF HEs HRm Hslots
    with ⟨%D', %M', %F', -, Ha, %hMF', HM', HF', #HEs', #HRm', Ht, Hcr⟩
  imodintro
  iexists D'
  iframe Ht Hcr
  iunfold bodyG
  iexists M', E, F'
  iframe Ha HM' HF' HEs' HRm'
  ipureintro; exact hMF'

/-- **The directory's contents across the crash, with a revived index** (#92 d4 M′ C3; `bodyCrash`): the kit
(`reviveG … ko`) puts its index back among the files (`keepMK`); the removal facts are weakened once, by a wand that
may own what refutes them (`HW`, not persistent: the free take's half), away from the revived index. -/
theorem bodyCrashK (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (γd : GName)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF) (ko : Option (w64 × Data))
    (hJ : lookupH R V' sd = some (.dir J))
    (hD : ∀ x ∈ D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x))
    (hDt : ∀ x ∈ D, V'.now.entry J go!".touch" ≠ some (.file x))
    (Oi : IProp GF) (Sh : Roots → IProp GF) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      (∀ S : w64 → Prop, □ (∀ i, ⌜S i⌝ → Rm i) -∗ □ (∀ i, ⌜S i ∧ kidx ko ≠ some i⌝ → Rm' i)) -∗
      □ (∀ j Dt, img j Dt -∗ img' j Dt) -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      bodyG (hG := ⟨G, L⟩) Oi Sh sd γd img Rm -∗
      ([∗list] i ∈ snap.allW64, slotR (hG := ⟨G, L'⟩) R sd J V' i) -∗
      reviveG (hG := ⟨G, L⟩) R sd V' img ko ={⊤}=∗
      ∃ D' : List Ino, bodyG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) sd γd img' Rm' ∗
        snapTouchOwn (hG := ⟨G, L'⟩) (namesOf V' J (.except snap.snapDirNames)) ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D' ++ D) tt V' := by
  classical
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  iintro #Hk #Hsh #HE HW #Himg Hcr Hb Hslots Hkit
  imod crashRest_treeWf' Q L L' D tt V' R ⊤ CoPset.subseteq_top $$ Hsh Hcr with ⟨%hwf, Hcr⟩
  iunfold bodyG at Hb
  icases Hb with ⟨%M, %E, %F, Ha, %hMF, HM, HF, #HEs, #HRm⟩
  -- the kit's index: neither a file nor a free name of the old contents
  imod reviveG_notIn Q L L' D tt V' R J sd img E M F ko Oi Sh $$ Hk HE Hcr Hkit HM HF
    with ⟨%hko, Hcr, Hkit, HM, HF⟩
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
  iexists D' ++ Dt
  rw [List.append_assoc]
  iframe Hcr HtouchO
  iunfold bodyG
  iexists M', E, F'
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
      · simp only [hk, if_true]
        constructor
        · intro h; exact absurd rfl h
        · rintro ⟨-, h⟩; cases h
      · simp only [hk, if_false]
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

/-- **The raw directory crosses a crash, credit-free** (see the file header): from the old generation's raw form at
`R` (its probe file left behind), the old generation's shared invariant at `R`, the image and removal facts'
weakenings, T7's `snapDirKeptF`, the crash rest, and the new generation's claims pinned at `R` (`dirOwnRawR`,
`slotR`): the new generation's raw form at `R`, with the kept files taken from `crashRest`. -/
theorem snapDirRaw_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (γd : GName)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF)
    (hJ : lookupH R V' sd = some (.dir J))
    (hD : ∀ x ∈ D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x))
    (hDt : ∀ x ∈ D, V'.now.entry J go!".touch" ≠ some (.file x)) :
    ⊢ snapDirRaw (hG := ⟨G, L⟩) R sd γd img Rm -∗ osSharedInv (L := L) R -∗
      □ (∀ j, Rm j -∗ Rm' j) -∗ □ (∀ j Dt, img j Dt -∗ img' j Dt) -∗
      snapDirKeptF (hG := ⟨G, L⟩) R V' sd -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      dirOwnRawR (hG := ⟨G, L'⟩) R sd J V' -∗
      ([∗list] i ∈ snap.allW64, slotR (hG := ⟨G, L'⟩) R sd J V' i) ={⊤}=∗
      ∃ D' : List Ino, snapDirRaw (hG := ⟨G, L'⟩) R sd γd img' Rm' ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D' ++ D) tt V' := by
  iintro Hraw #Hsh #Hrm #Himg #Hk Hcr Hown Hslots
  ihave #HkJ : keptJ (hG := ⟨G, L⟩) R sd J $$ []
  · iunfold keptJ
    iintro !> %dq %j Hp
    iunfold snapDirKeptF at Hk
    ihave %h := Hk $$ Hp
    ipureintro; rw [hJ] at h; injection h with h; injection h with h; exact h.symm
  iunfold snapDirRaw at Hraw
  icases Hraw with ⟨%J0, %h0, Hd0, -, Hb⟩
  imod dirCrash Q L L' D tt V' hV R J J0 sd h0 hJ ⊤ CoPset.subseteq_top $$ HkJ Hsh Hcr Hd0 Hown
    with ⟨-, Hcr, -, Hdn⟩
  ihave #HE : shEq (hG := ⟨G, L⟩) Q L L' tt V' R (rootsIs R) $$ []
  · iunfold shEq
    iintro !> %R0 %Dl Hr Hcr
    iunfold rootsIs at Hr
    icases Hr with %hr
    imodintro
    iframe Hcr
    ipureintro; exact hr
  imod bodyCrash Q L L' D tt V' hV R J sd γd img img' Rm Rm' hJ hD hDt iprop(emp) (rootsIs R) $$
    HkJ Hsh HE Hrm Himg Hcr Hb Hslots with ⟨%D', Hb', Htouch, Hcr⟩
  imodintro
  iexists D'
  iframe Hcr
  iunfold snapDirRaw
  iexists J, namesOf V' J (.except snap.snapDirNames)
  iframe Hdn Htouch Hb'

/-- **The raw form with its contents named crosses a crash** (`snapDirRaw_crash` at `snapDirRawM`; D10, I-S: the
durable names `E` are kept, the files are `keepM`'s). -/
theorem snapDirRawM_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (γd : GName)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit)
    (hJ : lookupH R V' sd = some (.dir J))
    (hD : ∀ x ∈ D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x))
    (hDt : ∀ x ∈ D, V'.now.entry J go!".touch" ≠ some (.file x)) :
    ⊢ snapDirRawM (hG := ⟨G, L⟩) R sd γd img Rm M E -∗ osSharedInv (L := L) R -∗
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
  iunfold snapDirRawM at Hraw
  icases Hraw with ⟨%J0, %h0, %F, Hd0, -, Ha, %hMF, HM, HF, #HEs, #HRm⟩
  imod dirCrash Q L L' D tt V' hV R J J0 sd h0 hJ ⊤ CoPset.subseteq_top $$ HkJ Hsh Hcr Hd0 Hown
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

/-- **The running generation's directory crosses a crash into the raw form** (`snapDir_crash.law` with the raw
post): the old generation's `snapDirKeep`, its `crashed` and the law's one credit (the invariant's later), the
weakenings, T7's `snapDirKeptF`, the old shared invariant at `R`, the crash rest and the new generation's claims
pinned at `R`: the old invariant closed on its crashed arm, the new generation's raw form at `R`. What (3) crash
leaves at rest. -/
theorem snapDir_crashRaw (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (γd : GName)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF)
    (hJ : lookupH R V' sd = some (.dir J))
    (hD : ∀ x ∈ D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x))
    (hDt : ∀ x ∈ D, V'.now.entry J go!".touch" ≠ some (.file x)) :
    ⊢ £ 1 -∗ snapDirKeep (hG := ⟨G, L⟩) sd γd img Rm -∗ crashed (hC := L.goose_crashGS) -∗
      □ (∀ j, Rm j -∗ Rm' j) -∗ □ (∀ j Dt, img j Dt -∗ img' j Dt) -∗
      snapDirKeptF (hG := ⟨G, L⟩) R V' sd -∗ osSharedInv (L := L) R -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      dirOwnRawR (hG := ⟨G, L'⟩) R sd J V' -∗
      ([∗list] i ∈ snap.allW64, slotR (hG := ⟨G, L'⟩) R sd J V' i) ={⊤}=∗
      ∃ D' : List Ino, snapDirRaw (hG := ⟨G, L'⟩) R sd γd img' Rm' ∗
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
  iintro Hlc Hkeep #Hcrd #Hrm #Himg #Hk #Hsh Hcr Hown Hslots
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
  ihave Hb : bodyG (hG := ⟨G, L⟩) (osInv (L := L)) (osSharedInv (L := L)) sd γd img Rm $$ [Ha HM HF]
  · iunfold bodyG
    iexists M, E, F
    iframe Ha HM HF
    isplitr
    · ipureintro; exact hMF
    isplitr
    · iexact HEs
    iexact HRm
  ihave #HE : shEq (hG := ⟨G, L⟩) Q L L' tt V' R (osSharedInv (L := L)) $$ []
  · iunfold shEq
    iintro !> %R0 %Dl #Hr Hcr
    iapply crashRest_roots Q L L' Dl tt V' R R0 ⊤ CoPset.subseteq_top $$ Hsh Hr Hcr
  imod bodyCrash Q L L' D tt V' hV R J sd γd img img' Rm Rm' hJ hD hDt (osInv (L := L))
    (osSharedInv (L := L)) $$ HkJ Hsh HE Hrm Himg Hcr Hb Hslots with ⟨%D', Hb', Htouch, Hcr⟩
  imodintro
  iexists D'
  iframe Hcr
  iunfold snapDirRaw
  iexists J, namesOf V' J (.except snap.snapDirNames)
  iframe Hdn Htouch Hb'

/-- (D10, I-S) **`snapDir_crashRaw` with the contents named**: the invariant's durable names `E` and files `M` at the
crash, the new raw form at `E` and `keepM`'s files (`bodyCrashM`). The running generation's directory crosses a crash
into the raw form (`snapDir_crash.law` with the raw
post): the old generation's `snapDirKeep`, its `crashed` and the law's one credit (the invariant's later), the
weakenings, T7's `snapDirKeptF`, the old shared invariant at `R`, the crash rest and the new generation's claims
pinned at `R`: the old invariant closed on its crashed arm, the new generation's raw form at `R`. What (3) crash
leaves at rest. -/
theorem snapDir_crashRawM (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (γd : GName)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF)
    (hJ : lookupH R V' sd = some (.dir J))
    (hD : ∀ x ∈ D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x))
    (hDt : ∀ x ∈ D, V'.now.entry J go!".touch" ≠ some (.file x)) :
    ⊢ £ 1 -∗ snapDirKeep (hG := ⟨G, L⟩) sd γd img Rm -∗ crashed (hC := L.goose_crashGS) -∗
      □ (∀ j, Rm j -∗ Rm' j) -∗ □ (∀ j Dt, img j Dt -∗ img' j Dt) -∗
      snapDirKeptF (hG := ⟨G, L⟩) R V' sd -∗ osSharedInv (L := L) R -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      dirOwnRawR (hG := ⟨G, L'⟩) R sd J V' -∗
      ([∗list] i ∈ snap.allW64, slotR (hG := ⟨G, L'⟩) R sd J V' i) ={⊤}=∗
      ∃ (D' : List Ino) (M M' : GMap w64 Data) (E : GMap w64 Unit), ⌜∀ i, M' !! i = keepM V' J E M i⌝ ∗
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
  iintro Hlc Hkeep #Hcrd #Hrm #Himg #Hk #Hsh Hcr Hown Hslots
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
  imod bodyCrashM Q L L' D tt V' hV R J sd γd img img' Rm Rm' hJ hD hDt (osInv (L := L))
    (osSharedInv (L := L)) M E F hMF $$ HkJ Hsh HE Hrm Himg Hcr Ha HM HF HEs HRm Hslots
    with ⟨%D', %M', %F', %hM', Ha, %hMF', HM', HF', #HEs', #HRm', Htouch, Hcr⟩
  imodintro
  iexists D', M, M', E
  iframe Hcr
  isplitr; · ipureintro; exact hM'
  iunfold snapDirRawM
  iexists J, namesOf V' J (.except snap.snapDirNames), F'
  iframe Hdn Htouch Ha HM' HF' HEs' HRm'
  ipureintro; exact hMF'

/-- **`snapDir_crashRaw` with a one-shot reading of the path in place of T7's `snapDirKeptF`** (D11's `.first`/`.opened`,
the H7 lead's approval 2026-12-09): the caller's wand `KeptOnce`, used once on the old invariant's directory claim's
path inside the invariant (mask `⊤ ∖ snapDirN`, the shared invariant openable), gives the path's directory as the
crashed tree's; the files' paths agree with it (`osPathS_agree`, through a discarded fraction). Not persistent: it may
own the claims it reads. (#92 d4 M′ C3, ledger "#92 d4 M′ C2/C3", change 5) With a revived index `ko` and its kit
(`reviveG`, `bodyCrashK`), and the removal facts weakened once by a wand (`HW`) away from it. -/
theorem snapDir_crashRaw_at (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (γd : GName)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF) (ko : Option (w64 × Data))
    (hJ : lookupH R V' sd = some (.dir J))
    (hD : ∀ x ∈ D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x))
    (hDt : ∀ x ∈ D, V'.now.entry J go!".touch" ≠ some (.file x)) :
    ⊢ £ 1 -∗ snapDirKeep (hG := ⟨G, L⟩) sd γd img Rm -∗ crashed (hC := L.goose_crashGS) -∗
      (∀ S : w64 → Prop, □ (∀ i, ⌜S i⌝ → Rm i) -∗ □ (∀ i, ⌜S i ∧ kidx ko ≠ some i⌝ → Rm' i)) -∗
      □ (∀ j Dt, img j Dt -∗ img' j Dt) -∗
      (∀ (dq : DFrac) (j : Ino), osPathS (L := L) R sd dq j ={⊤ \ ↑snapDirN}=∗
        ⌜lookupH R V' sd = some (.dir j)⌝ ∗ osPathS (L := L) R sd dq j) -∗
      osSharedInv (L := L) R -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      dirOwnRawR (hG := ⟨G, L'⟩) R sd J V' -∗
      ([∗list] i ∈ snap.allW64, slotR (hG := ⟨G, L'⟩) R sd J V' i) -∗
      reviveG (hG := ⟨G, L⟩) R sd V' img ko ={⊤}=∗
      ∃ D' : List Ino, snapDirRaw (hG := ⟨G, L'⟩) R sd γd img' Rm' ∗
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
  iintro Hlc Hkeep #Hcrd HW #Himg HK1 #Hsh Hcr Hown Hslots Hkit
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
  -- the old claim's path read once by the one-shot `KeptOnce`, a fraction of it discarded: every fraction of the path
  -- names `J` (`osPathS_agree`)
  irevert Hp0
  rw [← Qp.half_add_half q0]
  iintro Hp0
  icases (osPathS_frac (L := L) R sd q0.half q0.half J0).1 $$ Hp0 with ⟨Hp0, Hpa⟩
  imod HK1 $$ Hpa with ⟨%hlk, Hpa⟩
  have hJ0 : J0 = J := by rw [hJ] at hlk; injection hlk with h; injection h with h; exact h.symm
  subst J0
  imod (osPathS_persist (L := L) R sd _ J) $$ Hpa with #Hpd
  ihave #HkJ : keptJ (hG := ⟨G, L⟩) R sd J $$ []
  · iunfold keptJ
    iintro !> %dq %j Hp
    iapply osPathS_agree (L := L) R sd dq DFrac.discard j J $$ Hp Hpd
  ihave Hd0 : dirR (hG := ⟨G, L⟩) R sd J h0 $$ [Hp0 Hc0 Hn0]
  · iunfold dirR
    iexists q0.half, qc0, n0
    iframe Hp0 Hc0 Hn0 Hlb0
    ipureintro; exact ⟨hnd0, hsh0⟩
  imod dirCrash Q L L' D tt V' hV R J J sd h0 hJ (⊤ \ ↑snapDirN) osShN_snapDirN $$ HkJ Hsh Hcr Hd0 Hown
    with ⟨-, Hcr, Hd0, Hdn⟩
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
  ihave Hb : bodyG (hG := ⟨G, L⟩) (osInv (L := L)) (osSharedInv (L := L)) sd γd img Rm $$ [Ha HM HF]
  · iunfold bodyG
    iexists M, E, F
    iframe Ha HM HF
    isplitr
    · ipureintro; exact hMF
    isplitr
    · iexact HEs
    iexact HRm
  ihave #HE : shEq (hG := ⟨G, L⟩) Q L L' tt V' R (osSharedInv (L := L)) $$ []
  · iunfold shEq
    iintro !> %R0 %Dl #Hr Hcr
    iapply crashRest_roots Q L L' Dl tt V' R R0 ⊤ CoPset.subseteq_top $$ Hsh Hr Hcr
  imod bodyCrashK Q L L' D tt V' hV R J sd γd img img' Rm Rm' ko hJ hD hDt (osInv (L := L))
    (osSharedInv (L := L)) $$ HkJ Hsh HE HW Himg Hcr Hb Hslots Hkit with ⟨%D', Hb', Htouch, Hcr⟩
  imodintro
  iexists D'
  iframe Hcr
  iunfold snapDirRaw
  iexists J, namesOf V' J (.except snap.snapDirNames)
  iframe Hdn Htouch Hb'

/-- ((a′), H7-d11 2026-12-09) **The snapshot map's authority out of a crashed generation's directory invariant whose
directory the crash lost**: the old invariant opened with one credit, closed on its crashed arm with the keep's token;
the body's images and removal facts refuted by `U` (the unborn mark), so its maps are empty and its authority is
`ghostMapAuth γd 1 ∅`; the files are dropped (their directory is gone). -/
theorem snapDirKeep_takeAuth (L : GooseLocalGS GF) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : w64 → IProp GF) (U : IProp GF) :
    ⊢ £ 1 -∗ snapDirKeep (hG := ⟨G, L⟩) sd γd img Rm -∗ crashed (hC := L.goose_crashGS) -∗
      □ (∀ i D, U -∗ img i D -∗ False) -∗ □ (∀ i, U -∗ Rm i -∗ False) -∗ U ={⊤}=∗
      ghostMapAuth γd 1 (∅ : GMap w64 Unit) ∗ U := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  iintro Hlc Hkeep #Hcrd #Hni #Hnr HU
  unfold snapDirKeep
  icases Hkeep with ⟨%γk, %γl, %γh, #Hinv, Htok⟩
  iinv Hinv with Hi Hclose
  imod (lc_fupd_elim_later (P := snapDirInvK (hG := ⟨G, L⟩) sd γd γk γl γh img Rm)) $$ Hlc Hi with Hi
  iunfold snapDirInvK at Hi
  icases Hi with ⟨Hown0, Hb⟩
  icases Hb with (Hb | ⟨-, Ht⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Htok Ht
  imod Hclose $$ [Hown0 Htok] with -
  · inext
    iunfold snapDirInvK
    iframe Hown0
    iright
    iframe Hcrd Htok
  iunfold snapDirBody at Hb
  icases Hb with ⟨%M, %E, %F, Ha, %hMF, HM, -, -, #HRm⟩
  icases bigSepM_empty_of_refute M (fun i Dt => iprop(snapFileAt (hG := ⟨G, L⟩) sd E i Dt ∗ □ img i Dt)) U
      $$ [] HU HM with ⟨%hM, HU⟩
  · iintro !> %i %Dt HU ⟨-, #Hi⟩
    iapply Hni $$ HU Hi
  subst hM
  icases saved_empty_of_refute γd E Rm U $$ Hnr HU HRm with ⟨%hE, HU⟩
  subst hE
  imodintro
  iframe Ha HU

/-- **The raw directory as the snapshot directory's invariant** (what (2) boot from rest calls): with the new
generation's `osInv` and shared invariant at `R`, the invariant with its crash token (`snapDirKeep`) and the restart's
prefix handle (`snapDirPre`), pinned at the raw claim's history, as `snapDir_crash.law` gives them. -/
theorem snapDirRaw_alloc (L' : GooseLocalGS GF) (R : Roots) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (Em : CoPset) :
    ⊢ snapDirRaw (hG := ⟨G, L'⟩) R sd γd img Rm -∗ osInv (L := L') -∗ osSharedInv (L := L') R ={Em}=∗
      snapDirKeep (hG := ⟨G, L'⟩) sd γd img Rm ∗ snapDirPre (hG := ⟨G, L'⟩) sd γd img Rm := by
  have hfs := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  have hfileN : ∀ (E : GMap w64 Unit) (i : w64) (Dt : Data),
      (iprop(snapFileAt (hG := ⟨G, L'⟩) sd E i Dt ∗ □ img i Dt) : IProp GF) =
        fileOldG (hG := ⟨G, L'⟩) (osInv (L := L')) (osSharedInv (L := L')) sd img E i Dt := by
    intro E i Dt
    unfold snapFileAt fileOldG fileAtDurS fileAtPend
    rw [onFs_some hfs, onFs_some hfs]
    rfl
  have hfreeN : ∀ (i : w64), fileFreeDur (hG := ⟨G, L'⟩) (snap.snapDBPath sd i) =
      freeG (hG := ⟨G, L'⟩) (osInv (L := L')) (osSharedInv (L := L')) (snap.snapDBPath sd i) := by
    intro i; unfold fileFreeDur; rw [onFs_some hfs]; rfl
  iintro Hraw #Hosi #Hsh
  iunfold snapDirRaw at Hraw
  icases Hraw with ⟨%J, %h, Hd, Htouch, Hb⟩
  iunfold dirR at Hd
  icases Hd with ⟨%q, %qc, %n, Hp, Hc, Hn, #Hlb, %hnd, %hsh⟩
  ihave Hown : snap.snapDirOwnAt (hG := ⟨G, L'⟩) (snap.snapDBPath sd) J h $$ [Hp Hc Hn]
  · iunfold snap.snapDirOwnAt
    rw [onFs_some hfs]
    iexists sd, R, q, qc, n
    isplitr; · ipureintro; rfl
    isplitr; · iexact Hosi
    isplitr; · iexact Hsh
    iframe Hp Hc Hn Hlb
    ipureintro; exact ⟨hnd, hsh⟩
  iunfold bodyG at Hb
  icases Hb with ⟨%M, %E, %F, Ha, %hMF, HM, HF, #HEs, #HRm⟩
  ihave HM := BigSepM.bigSepM_impl (Ψ := fun i Dt =>
    fileOldG (hG := ⟨G, L'⟩) (osInv (L := L')) (osSharedInv (L := L')) sd img E i Dt) $$ HM []
  · iintro !> %i %Dt %_ Hf
    iapply fileOldG_wrap (hG := ⟨G, L'⟩) R sd img E i Dt $$ Hosi Hsh Hf
  ihave HF := BigSepM.bigSepM_impl (Ψ := fun i (_ : Unit) =>
    freeG (hG := ⟨G, L'⟩) (osInv (L := L')) (osSharedInv (L := L')) (snap.snapDBPath sd i)) $$ HF []
  · iintro !> %i %_ %_ Hf
    iapply freeG_wrap (hG := ⟨G, L'⟩) R (snap.snapDBPath sd i) $$ Hosi Hsh Hf
  ihave HM := (BigSepM.bigSepM_mono_of_forall (Ψ := fun i Dt =>
    iprop(snapFileAt (hG := ⟨G, L'⟩) sd E i Dt ∗ □ img i Dt))
    (fun {i Dt} => by rw [hfileN])) $$ HM
  ihave HF := (BigSepM.bigSepM_mono_of_forall (Ψ := fun i (_ : Unit) =>
    fileFreeDur (hG := ⟨G, L'⟩) (snap.snapDBPath sd i)) (fun {i _} => by rw [hfreeN])) $$ HF
  imod token_alloc (GF := GF) with ⟨%γk', Htok'⟩
  imod dghostVar_alloc (GF := GF) () with ⟨%γl', Hl'⟩
  imod ghostVar_alloc (GF := GF) ((J, h) : Ino × NamesH) with ⟨%γh', Hh'⟩
  icases (ghostVar_split_half γh' 1 _).1 $$ Hh' with ⟨Hh1, Hh2⟩
  imod (inv_alloc snapDirN Em (snapDirInvK (hG := ⟨G, L'⟩) sd γd γk' γl' γh' img Rm)) $$ [Hown Hh1 Ha HM HF]
    with #Hinv'
  · inext
    iunfold snapDirInvK
    isplitl [Hown Hh1]
    · iexists J, h
      iframe Hown
      ileft
      iexact Hh1
    ileft
    iunfold snapDirBody
    iexists M, E, F
    iframe Ha HM HF
    isplitr
    · ipureintro; exact hMF
    isplitr
    · iexact HEs
    iexact HRm
  imodintro
  isplitl [Htok']
  · unfold snapDirKeep
    iexists γk', γl', γh'
    iframe Hinv' Htok'
  iunfold snapDirPre
  iexists γk', γl', γh', J, h
  iframe Hinv' Hh2 Hl' Htouch

/-- (window, #92 7608694065) **A slot whose name the crashed tree leaves absent is a free name** (`stepG_free`'s
last step: the new generation's settled claim on index `i`'s name, at no entry). -/
theorem slotR_free (L' : GooseLocalGS GF) (V' : Hist) (hV : V'.2 = []) (R : Roots) (sd : GoString) (J : Ino) (i : w64)
    (hv : V'.now.entry J (snap.snapDBName i) = none) :
    ⊢ slotR (hG := ⟨G, L'⟩) R sd J V' i ==∗ freeG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) (snap.snapDBPath sd i) := by
  iintro Hs
  unfold slotR
  icases Hs with ⟨%dq', %qc', Hp', Hc', Hn', %hfits'⟩
  imod osCommitLb_zero (L := L') with #H0
  have hcur := namesOf_cur V' J (snap.snapDBName i)
  imodintro
  unfold freeG nameCrash rootsIs
  iexists R, sd, snap.snapDBName i, dq', J, qc', namesOf V' J (.only [snap.snapDBName i])
  isplitr
  · ipureintro
    exact ⟨bootSnap.snapDBPath_child sd i, snap.snapDBName_nameOk i, by rw [hcur, hv], hfits'⟩
  isplitr; · iempintro
  isplitr; · ipureintro; rfl
  iframe Hp' Hc' Hn'
  iexists 0
  iframe H0
  ipureintro
  exact crashLeaves_mono (crashLeaves_fresh V' hV J (snap.snapDBName i)) (fun v h => h.trans hv)

/-- (window, #92 7608694065) **A not-born snapshot directory raw, from the new generation's claims alone** (the
window's crash: `member/snap` made, its invariant never allocated, so no old contents to step): the crashed tree names
in the directory nothing but `.touch` (nothing or a file, `snapTouchOwn`) and `db` (`hnd`), so the new directory claim
is `dirR`'s at the commit bound `0` and every index's slot a free name. -/
theorem snapDirRawNA_fresh (L' : GooseLocalGS GF) (V' : Hist) (hV : V'.2 = []) (R : Roots) (sd : GoString) (J : Ino)
    (hnd : ∀ b, b ≠ go!".touch" → b ≠ go!"db" → V'.now.entry J b = none) :
    ⊢ dirOwnRawR (hG := ⟨G, L'⟩) R sd J V' -∗ ([∗list] i ∈ snap.allW64, slotR (hG := ⟨G, L'⟩) R sd J V' i) -∗
      snapTouchOwn (hG := ⟨G, L'⟩) (namesOf V' J (.except snap.snapDirNames)) ==∗
      snapDirRawNA (hG := ⟨G, L'⟩) R sd := by
  iintro Hown Hsl Ht
  have hndb : ∀ i, V'.now.entry J (snap.snapDBName i) = none := fun i =>
    hnd _ (bootSnap.touch_not_snapName _ (by simp [snap.snapDirNames, bootSnap.mem_allW64]))
      (fun h => by
        have := congrArg List.length h
        rw [bootSnap.snapDBName_length] at this
        simp at this)
  ihave Hfr : iprop(|==> [∗list] i ∈ snap.allW64, freeG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) (snap.snapDBPath sd i))
    $$ [Hsl]
  · iapply BigSepL.bigSepL_bupd
    iapply BigSepL.bigSepL_impl $$ Hsl
    iintro !> %k %i %_ Hs
    iapply slotR_free L' V' hV R sd J i (hndb i) $$ Hs
  imod Hfr with Hfr
  ihave HF := bootSnap.sepL_toMap (fun i => freeG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) (snap.snapDBPath sd i))
    snap.allW64 bootSnap.allW64_nodup $$ Hfr
  icases HF with ⟨%F, %hF, HF⟩
  imod osCommitLb_zero (L := L') with #H0
  iunfold dirOwnRawR at Hown
  icases Hown with ⟨%q1, %qc1, Hp1, Hc1, Hn1⟩
  imodintro
  iunfold snapDirRawNA
  iexists J, namesOf V' J (.except snap.snapDirNames), F
  isplitl [Hp1 Hc1 Hn1]
  · iunfold dirR
    iexists q1, qc1, 0
    iframe Hp1 Hc1 Hn1 H0
    ipureintro
    refine ⟨fun b hb ht K _ J' h => ?_, fun b hb K _ hne => ?_⟩
    · rw [namesOf_nil_valAfterN V' hV J _ b hb K] at h
      have hdb : b ≠ go!"db" := fun e => by subst e; simp [NameSet.Mem, snap.snapDirNames] at hb
      rw [hnd b ht hdb] at h; cases h
    · rw [namesOf_nil_valAfterN V' hV J _ b hb K] at hne
      by_cases ht : b = go!".touch"
      · subst ht; decide
      · have hdb : b ≠ go!"db" := fun e => by subst e; simp [NameSet.Mem, snap.snapDirNames] at hb
        exact absurd (hnd b ht hdb) hne
  iframe Ht HF
  ipureintro; intro i; exact (hF i).2 (bootSnap.mem_allW64 i)

end core

end snapCrash
end EtcdGrove
end Perennial
