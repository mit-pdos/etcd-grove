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

* `snapDirRaw_crash` (credit-free): the raw directory crosses a crash, with the new generation's claims pinned at `R`
  (`dirOwnRawR`, `slotR`).
* `snapDir_crashOpen`, `snapDir_crashFin`: the running generation's directory crosses a crash into the raw form, with the
  law's one credit (what (3) crash leaves at rest), in two halves: between them the owner of a file taken out and not
  durably renamed says what the crash made of it (`takeLeft`, `outDone`, `reviveG`).
* `snapDirRaw_alloc`: the raw directory with the new generation's `osInv` and `osSharedInv R` gives
  `snapDirKeep ∗ snapDirPre` (what (2) boot from rest calls).
* `snapDir_crash_law_holds`: the crash law, from the three.

The per-index steps (`stepG_*`, `loopGK`) are generic in the old files' file-system invariants (`Oi`, `Sh`, with `shEq`
giving the roots).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirCrash
public import GooseLang.Ext.Fs.PathAgree
public import GooseLang.Ext.Fs.TreeSharedRoots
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

/-- **A gone name** (`takenGone` without its removal fact), over `Oi` and `Sh`: the whole claim on index `i`'s name, with
no directory there, now or after a crash. -/
def goneG (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (i : w64) : IProp GF :=
  iprop(∃ (R : Roots) (d : GoString) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH),
    ⌜snap.snapDBPath sd i = child d (snap.snapDBName i) ∧ notDir (h.cur !! snap.snapDBName i) ∧
      PathFits (snap.snapDBPath sd i)⌝ ∗ Oi ∗ Sh R ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
    osNames j (.only [snap.snapDBName i]) (DFrac.own 1) h ∗ nameCrash h j (snap.snapDBName i) notDir)

/-- **The claims on the directory's names without a file**: the free names (`F`), and the gone names, of the indices saved
(`E`) and no longer in the files (`M`). -/
def restNames (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (E : GMap w64 Unit) (M : GMap w64 Data)
    (F : GMap w64 Unit) : IProp GF :=
  iprop(([∗map] i ↦ _x ∈ F, freeG Oi Sh (snap.snapDBPath sd i)) ∗
    ∃ Gn : GMap w64 Unit, ⌜∀ i, Gn !! i ≠ none ↔ (E !! i ≠ none ∧ M !! i = none)⌝ ∗
      [∗map] i ↦ _x ∈ Gn, goneG Oi Sh sd i)

/-- A file of the directory with its certificate, over `Oi` and `Sh` (`snapFileAt`'s form). -/
def fileOldG (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (img : w64 → Data → IProp GF)
    (E : GMap w64 Unit) (i : w64) (D : Data) : IProp GF :=
  iprop(((⌜E !! i ≠ none⌝ ∗ fileG Oi Sh (snap.snapDBPath sd i) D durNamed) ∨
    (⌜E !! i = none⌝ ∗ fileG Oi Sh (snap.snapDBPath sd i) D pendNamed)) ∗ □ img i D)

/-- **The directory's contents over `Oi` and `Sh`** (`snapDirBody`'s with no file taken out, at its files' file-system
invariants). -/
def bodyG (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) : IProp GF :=
  iprop(∃ (M : GMap w64 Data) (E F : GMap w64 Unit),
    ghostMapAuth γd 1 E ∗ ⌜∀ i, F !! i ≠ none ↔ (E !! i = none ∧ M !! i = none)⌝ ∗
    ([∗map] i ↦ D ∈ M, fileOldG Oi Sh sd img E i D) ∗ restNames Oi Sh sd E M F ∗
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

theorem restNames_timeless (R : Roots) (sd : GoString) (E : GMap w64 Unit) (M : GMap w64 Data) (F : GMap w64 Unit) :
    Timeless (restNames (GF := GF) iprop(emp) (rootsIs R) sd E M F) := by
  haveI : ∀ j cs dq j', Timeless (osSpine (GF := GF) j cs dq j') := osSpine_timelessR
  haveI : ∀ R p dq j, Timeless (osPathS (GF := GF) R p dq j) := fun R p dq j => by
    unfold osPathS; infer_instance
  haveI : ∀ p, Timeless (freeG (GF := GF) iprop(emp) (rootsIs R) p) := fun p => by
    unfold freeG nameCrash rootsIs; infer_instance
  haveI : ∀ i, Timeless (goneG (GF := GF) iprop(emp) (rootsIs R) sd i) := fun i => by
    unfold goneG nameCrash rootsIs; infer_instance
  unfold restNames; infer_instance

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
  haveI : ∀ E M F, Timeless (restNames (GF := GF) iprop(emp) (rootsIs R) sd E M F) := restNames_timeless R sd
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

/-- The free names of an empty directory: no index is saved, none is gone. -/
theorem restNames_empty (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (F : GMap w64 Unit) :
    ([∗map] i ↦ _x ∈ F, freeG Oi Sh (snap.snapDBPath sd i)) ⊢ restNames Oi Sh sd ∅ ∅ F := by
  iintro HF
  iunfold restNames
  iframe HF
  iexists ∅
  isplitr
  · ipureintro; intro i; simp only [GMap.lookup_empty]; simp
  iapply BigSepM.bigSepM_empty.2
  iempintro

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
    restNames iprop(emp) (rootsIs R) sd E M F ∗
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
  iunfold restNames at HF
  icases HF with ⟨HF, -⟩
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
  ihave HF := restNames_empty iprop(emp) (rootsIs R) sd F $$ HF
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
  ihave HF := restNames_empty iprop(emp) (rootsIs R) sd F $$ HF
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

/-- A raw gone name with the file system's invariants is one of the invariant's form. -/
theorem goneG_wrap (R : Roots) (sd : GoString) (i : w64) :
    ⊢ (osInv : IProp GF) -∗ osSharedInv R -∗ goneG iprop(emp) (rootsIs R) sd i -∗
      goneG (osInv : IProp GF) (osSharedInv : Roots → IProp GF) sd i := by
  unfold goneG rootsIs
  iintro #Hosi #Hsh ⟨%R0, %d, %dq, %j, %qc, %h, %hp, -, %hR, Hp, Hc, Hn, Hnc⟩
  subst hR
  iexists R0, d, dq, j, qc, h
  isplitr
  · ipureintro; exact hp
  isplitr; · iexact Hosi
  isplitr; · iexact Hsh
  iframe Hp Hc Hn Hnc

/-- A gone name of the invariant's form is the slot of a removed or moved file, with its removal fact. -/
theorem takenGone_goneG [ne : FsNoErrAll] (sd : GoString) (Rm : SnapRel GF) (i : w64) :
    takenGone sd Rm i ⊣⊢ goneG (osInv : IProp GF) (osSharedInv : Roots → IProp GF) sd i ∗ □ Rm.rm i := by
  have hfs := theFs_eq GF (ne := ne)
  unfold takenGone goneG snapClaim
  rw [onFs_some hfs]
  constructor
  · iintro ⟨⟨%J, %h, ⟨%R, %d, %dq, %qc, %hp, #Hi, #Hs, Hp, Hc, Hn⟩, %hd, Hnc⟩, #Hr⟩
    iframe Hr
    iexists R, d, dq, J, qc, h
    iframe Hi Hs Hp Hc Hn Hnc
    ipureintro; exact ⟨hp.1, hd, hp.2.2⟩
  · iintro ⟨⟨%R, %d, %dq, %J, %qc, %h, %hp, #Hi, #Hs, Hp, Hc, Hn, Hnc⟩, #Hr⟩
    iframe Hr
    iexists J, h
    iframe Hnc
    isplitl
    · iexists R, d, dq, qc
      iframe Hi Hs Hp Hc Hn
      ipureintro; exact ⟨hp.1, snap.snapDBName_nameOk i, hp.2.2⟩
    ipureintro; exact hp.2.1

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

/-! ### The file taken out, at the crash

At a crash one index may be out: its file taken to be renamed, the rename not known to be durable (`takenSlot`, held or
moved). `snapDir_crashOpen` gives its slot apart (`takeLeft`), with what the crash left at its name (`takeCrash`). Its
owner then says what became of it: the crash lost the rename and the file is the directory's again (`reviveG`, the kit), or
the index is removed (`outDone`). -/

/-- What a crash leaves at a taken file's name: held, the file; moved, no directory (the file, if the crash lost the
rename; nothing; or a file a later save linked there). -/
def takeCrash (V' : Hist) (J : Ino) (i : w64) (st : TakeSt) : Prop :=
  st.1.1 = J ∧ match st.2 with
    | none => V'.now.entry J (snap.snapDBName i) = some (.file st.1.2.2.1)
    | some _ => notDir (V'.now.entry J (snap.snapDBName i))

theorem takeCrash_notDir {V' : Hist} {J : Ino} {i : w64} {st : TakeSt} (h : takeCrash V' J i st) :
    notDir (V'.now.entry J (snap.snapDBName i)) := by
  obtain ⟨p, o⟩ := st
  cases o with
  | none => intro K; rw [h.2]; simp
  | some _ => exact h.2

/-- **The slot of the file taken out at a crash**, if any, with the take map's authority. -/
def takeLeft (sd : GoString) (img : w64 → Data → IProp GF) (Rm : SnapRel GF) (J : Ino) (V' : Hist)
    (γt : GName) : Option (w64 × TakeSt) → IProp GF
  | none => ghostMapAuth γt 1 (∅ : GMap w64 TakeSt)
  | some (i, st) => iprop(ghostMapAuth γt 1 ({[i := st]} : GMap w64 TakeSt) ∗ takenSlot sd img Rm i st ∗
      ⌜takeCrash V' J i st⌝)

/-- **The taker's ticket names the slot at the crash.** -/
theorem takeLeft_ticket (sd : GoString) (img : w64 → Data → IProp GF) (Rm : SnapRel GF) (J : Ino)
    (V' : Hist) (γt : GName) (o : Option (w64 × TakeSt)) (i : w64) (st : TakeSt) :
    takeLeft sd img Rm J V' γt o ∗ snapTicket γt i st ⊢
      ⌜o = some (i, st)⌝ ∗ takenSlot sd img Rm i st ∗ ⌜takeCrash V' J i st⌝ := by
  unfold snapTicket
  rcases o with _ | ⟨i', st'⟩
  · unfold takeLeft
    iintro ⟨Ha, Ht⟩
    ihave %hl := ghost_map_lookup $$ Ha Ht
    rw [GMap.lookup_empty] at hl; cases hl
  · unfold takeLeft
    iintro ⟨⟨Ha, Hs, %hc⟩, Ht⟩
    ihave %hl := ghost_map_lookup $$ Ha Ht
    obtain ⟨rfl, rfl⟩ := (GMap.lookup_singleton_Some _ _ _ _).1 hl
    iframe Hs
    ipureintro; exact ⟨rfl, hc⟩

/-- **At most one file is taken out** (two holds contradict each other). -/
theorem takenSlots_one (sd : GoString) (img : w64 → Data → IProp GF) (Rm : SnapRel GF)
    (T : GMap w64 TakeSt) :
    ([∗map] i ↦ st ∈ T, takenSlot sd img Rm i st) ⊢ ⌜T = ∅ ∨ ∃ i st, T = {[i := st]}⌝ := by
  by_cases hall : ∀ k, T !! k = none
  · iintro -; ipureintro; exact .inl ((GMap.lookup_empty_iff _).1 hall)
  obtain ⟨i, hi⟩ := Classical.not_forall.1 hall
  obtain ⟨st, hst⟩ := Option.ne_none_iff_exists'.1 hi
  by_cases hrest : ∀ k, (GMap.delete i T) !! k = none
  · iintro -; ipureintro
    refine .inr ⟨i, st, GMap.ext fun k => ?_⟩
    by_cases hik : i = k
    · subst hik; rw [GMap.lookup_singleton]; exact hst
    · rw [GMap.lookup_singleton_ne st hik, ← GMap.lookup_delete_ne T hik]; exact hrest k
  obtain ⟨j, hj⟩ := Classical.not_forall.1 hrest
  obtain ⟨st', hst'⟩ := Option.ne_none_iff_exists'.1 hj
  iintro H
  icases (BigSepM.bigSepM_delete (Φ := fun (j : w64) (st : TakeSt) => takenSlot sd img Rm j st) hst).1 $$ H with ⟨Hs, H⟩
  icases (BigSepM.bigSepM_delete (Φ := fun (j : w64) (st : TakeSt) => takenSlot sd img Rm j st) hst').1 $$ H
    with ⟨Hs', -⟩
  ihave Hh := takenSlot_hold sd img Rm j st' $$ Hs'
  iexfalso
  iapply takenSlot_excl sd img Rm i st j
  iframe Hs Hh

/-- **The kit of a file put back** (`ko = some (j, Dj)`): the crashed tree names the file `x` at `<j>.snap.db`, and the old
generation's settled file `x` with its image's certificate. Nothing at `none`. -/
def reviveG (J : Ino) (V' : Hist) (img : w64 → Data → IProp GF) : Option (w64 × Data) → IProp GF
  | none => iprop(emp)
  | some (j, Dj) => iprop(∃ x : Ino, ⌜V'.now.entry J (snap.snapDBName j) = some (.file x)⌝ ∗
      fileHoldsMDurS x Dj ∗ □ img j Dj)

/-- The kit at index `i` (the whole kit at the revived index, nothing elsewhere). -/
def reviveAt (J : Ino) (V' : Hist) (img : w64 → Data → IProp GF) (ko : Option (w64 × Data)) (i : w64) : IProp GF :=
  match ko with
  | some (j, Dj) => if i = j then reviveG J V' img (some (j, Dj)) else iprop(emp)
  | none => iprop(emp)

end gdefs

/-- The revived index. -/
def kidx (ko : Option (w64 × Data)) : Option w64 := ko.map Prod.fst

open Classical in
/-- The new generation's gone names: the indices saved and not in the files, but the revived one. -/
def goneK (E : GMap w64 Unit) (M : GMap w64 Data) (ko : Option (w64 × Data)) (i : w64) : Option Unit :=
  if E !! i ≠ none ∧ M !! i = none ∧ kidx ko ≠ some i then some () else none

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

theorem reviveAt_ne (J : Ino) (V' : Hist) (img : w64 → Data → IProp GF)
    (ko : Option (w64 × Data)) (i : w64) (hk : ¬ ∃ Dj, ko = some (i, Dj)) :
    reviveAt J V' img ko i = iprop(emp) := by
  rcases ko with _ | ⟨j, Dj⟩
  · rfl
  · have h : ¬ i = j := fun h => by subst h; exact hk ⟨Dj, rfl⟩
    simp only [reviveAt, h, ↓reduceIte]

theorem reviveAt_eq (J : Ino) (V' : Hist) (img : w64 → Data → IProp GF) (i : w64) (Dj : Data) :
    reviveAt J V' img (some (i, Dj)) i = reviveG J V' img (some (i, Dj)) := by
  simp only [reviveAt, ↓reduceIte]

/-- No kit outside the list. -/
theorem bigSepL_reviveEmp (J : Ino) (V' : Hist) (img : w64 → Data → IProp GF)
    (ko : Option (w64 × Data)) :
    ∀ (l : List w64), (∀ j Dj, ko = some (j, Dj) → j ∉ l) → ⊢ [∗list] i ∈ l, reviveAt J V' img ko i
  | [], _ => by iapply BigSepL.bigSepL_nil.2; iempintro
  | a :: l, h => by
    iapply BigSepL.bigSepL_cons.2
    rw [reviveAt_ne J V' img ko a (fun ⟨Dj, hk⟩ => h a Dj hk (List.mem_cons_self ..))]
    isplitl []
    · iempintro
    iapply bigSepL_reviveEmp J V' img ko l (fun j Dj hk hm => h j Dj hk (List.mem_cons_of_mem _ hm))

/-- **The kit spread over a list holding its index once.** -/
theorem bigSepL_revive (J : Ino) (V' : Hist) (img : w64 → Data → IProp GF)
    (ko : Option (w64 × Data)) :
    ∀ (l : List w64), l.Nodup → (∀ j Dj, ko = some (j, Dj) → j ∈ l) →
    reviveG J V' img ko ⊢ [∗list] i ∈ l, reviveAt J V' img ko i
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
      iapply bigSepL_reviveEmp J V' img (some (a, Dj)) l
        (fun j Dj' hk hm => by
          simp only [Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨rfl, -⟩ := hk
          exact hl'.1 hm)
    · iintro Hk
      iapply BigSepL.bigSepL_cons.2
      rw [reviveAt_ne J V' img ko a ha]
      isplitl []
      · iempintro
      iapply bigSepL_revive J V' img ko l hl'.2 (fun j Dj hk => by
        rcases List.mem_cons.1 (h j Dj hk) with he | hm
        · subst he; exact absurd ⟨Dj, hk⟩ ha
        · exact hm) $$ Hk

/-- **What became of the index taken out** (`out`): it is the revived one (`ko`), or none is revived and its removal fact
holds. -/
def outDone (Rm' : w64 → IProp GF) (out : Option w64) (ko : Option (w64 × Data)) : IProp GF :=
  iprop(⌜kidx ko = out⌝ ∨ ⌜ko = none⌝ ∗ □ ∀ i, ⌜out = some i⌝ → Rm' i)

instance outDone_persistent (Rm' : w64 → IProp GF) (out : Option w64) (ko : Option (w64 × Data)) :
    Persistent (outDone (GF := GF) Rm' out ko) := by
  unfold outDone; infer_instance

theorem outDone_ko (Rm' : w64 → IProp GF) (out : Option w64) (ko : Option (w64 × Data)) :
    outDone (GF := GF) Rm' out ko ⊢ ⌜∀ j Dj, ko = some (j, Dj) → out = some j⌝ := by
  unfold outDone
  iintro (%h | ⟨%h, -⟩)
  · ipureintro; intro j Dj hj; subst hj; exact h.symm
  · ipureintro; intro j Dj hj; subst hj; cases h

theorem outDone_rm (Rm' : w64 → IProp GF) (out : Option w64) (ko : Option (w64 × Data)) (i : w64)
    (ho : out = some i) (hk : kidx ko ≠ some i) : outDone (GF := GF) Rm' out ko ⊢ Rm' i := by
  unfold outDone
  iintro (%h | ⟨-, #H⟩)
  · exact absurd (h.trans ho) hk
  · iapply H $$ %i %ho

/-- **What a crash finds of the running generation's directory**, its invariant opened: the saved indices' authority, the
files and the free names, and of each index saved and no longer in the files: no directory at its name in the crashed tree,
and its removal fact, but for the one taken out (`out`). With the directory's path (`keptJ`) and its other names'
facts. -/
def dirLeft (R : Roots) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (J : Ino)
    (V' : Hist) (M : GMap w64 Data) (E : GMap w64 Unit) (out : Option w64) : IProp GF :=
  iprop(∃ F : GMap w64 Unit, ghostMapAuth γd 1 E ∗ ⌜∀ i, F !! i ≠ none ↔ (E !! i = none ∧ M !! i = none)⌝ ∗
    ([∗map] i ↦ D ∈ M, fileOldG (osInv : IProp GF) (osSharedInv : Roots → IProp GF) sd img E i D) ∗
    ([∗map] i ↦ _x ∈ F, freeG (osInv : IProp GF) (osSharedInv : Roots → IProp GF) (snap.snapDBPath sd i)) ∗
    ⌜(∀ i, E !! i ≠ none → M !! i = none → notDir (V'.now.entry J (snap.snapDBName i))) ∧
      (∀ i, out = some i → E !! i ≠ none ∧ M !! i = none) ∧ namesSafeAt V' J (.except snap.snapDirNames)⌝ ∗
    □ (∀ i, ⌜E !! i ≠ none⌝ → snapSaved γd i) ∗
    □ (∀ i, ⌜E !! i ≠ none ∧ M !! i = none ∧ out ≠ some i⌝ → Rm i) ∗ keptJ R sd J)

end gdefs2

/-! ### One index across the crash, generic in the old files' invariants -/

section step
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext] [go.BasicIntoValInj]
variable [sem : go.Semantics]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **An old claim on index `i`'s name, read across the crash**: its path is under `sd`, at `J`, and the crashed tree
has there what the claim's crash promise says. The claim is given back. -/
theorem claim_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino) (tt : Bool)
    (V' : Hist) (R : Roots) (J : Ino) (sd : GoString) (i : w64) (Sh : Roots → IProp GF)
    (R0 : Roots) (d b : GoString) (dq dn : DFrac) (j : Ino) (h : NamesH) (P : Option Node → Prop)
    (hb : NameOk b) (hpe : snap.snapDBPath sd i = child d b) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      Sh R0 -∗ osPathS (L := L) R0 d dq j -∗ osNames (L := L) j (.only [b]) dn h -∗
      nameCrash (hG := ⟨G, L⟩) h j b P ={⊤}=∗
      ⌜d = sd ∧ b = snap.snapDBName i ∧ j = J ∧ P (V'.now.entry J (snap.snapDBName i))⌝ ∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' ∗
      osPathS (L := L) R0 d dq j ∗ osNames (L := L) j (.only [b]) dn h := by
  rw [bootSnap.snapDBPath_child] at hpe
  obtain ⟨rfl, rfl⟩ := child_inj (snap.snapDBName_nameOk i) hb hpe
  iintro #Hk #HshR #HE Hcr Hsh0 Hp Hn #Hnc
  iunfold shEq at HE
  imod HE $$ %R0 %Dl Hsh0 Hcr with ⟨%hR0, Hcr⟩
  subst R0
  iunfold keptJ at Hk
  ihave %hj := Hk $$ %dq %j Hp
  subst j
  imod nameCrash_crash Q L L' Dl tt V' R J (snap.snapDBName i) dn h P ⊤
    CoPset.subseteq_top $$ HshR Hcr Hn Hnc with ⟨%hv, Hcr, Hn⟩
  imodintro
  iframe Hcr Hp Hn
  ipureintro; exact ⟨rfl, rfl, rfl, hv⟩

/-- A settled file taken across the crash: whole at the new generation, taken from `crashRest`. -/
theorem fileS_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino) (tt : Bool)
    (V' : Hist) (x : Ino) (hx : x ∉ Dl) (hnm : Named V'.now x) (Dt : Data) :
    ⊢ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      fileHoldsMDurS (hG := ⟨G, L⟩) x Dt -∗
      fileHoldsMDurS (hG := ⟨G, L'⟩) x Dt ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (x :: Dl) tt V' := by
  iintro Hcr Hfh
  ihave Hfh : fileHoldsMDur (hG := ⟨G, L⟩) x Dt $$ [Hfh]
  · iunfold fileHoldsMDurS at Hfh
    iunfold fileHoldsMDur
    icases Hfh with ⟨%m, %bs, Hm, Hb, %hf, Hr⟩
    obtain ⟨h1, h2, h3, h4, -, -, h7, h8⟩ := hf
    iexists m, bs
    iframe Hm Hb Hr
    ipureintro; exact ⟨h1, h2, h3, h4, h7, h8⟩
  iapply fileHoldsMDurS_crash Q L L' Dl tt V' x hx hnm Dt $$ Hcr Hfh

/-- **A fresh claim, settled**: every crash of the new generation leaves its name as the crashed tree has it. -/
theorem slotR_settled (L' : GooseLocalGS GF) (V' : Hist) (hV : V'.2 = []) (R : Roots) (sd : GoString) (J : Ino) (i : w64)
    (P : Option Node → Prop) (hP : P (V'.now.entry J (snap.snapDBName i))) :
    ⊢ slotR (hG := ⟨G, L'⟩) R sd J V' i ==∗ ∃ (dq : DFrac) (qc : Qp),
      osPathS (L := L') R sd dq J ∗ osCallPerm (L := L') (callKey R sd) qc ∗
      osNames (L := L') J (.only [snap.snapDBName i]) (DFrac.own 1) (namesOf V' J (.only [snap.snapDBName i])) ∗
      nameCrash (hG := ⟨G, L'⟩) (namesOf V' J (.only [snap.snapDBName i])) J (snap.snapDBName i) P ∗
      ⌜PathFits (snap.snapDBPath sd i)⌝ := by
  iintro Hs
  unfold slotR
  icases Hs with ⟨%dq', %qc', Hp', Hc', Hn', %hfits'⟩
  imod osCommitLb_zero (L := L') with #H0
  imodintro
  iexists dq', qc'
  iframe Hp' Hc' Hn'
  isplitl
  · unfold nameCrash
    iexists 0
    iframe H0
    ipureintro
    exact crashLeaves_mono (crashLeaves_fresh V' hV J (snap.snapDBName i)) (fun v h => by rw [h]; exact hP)
  ipureintro; exact hfits'

/-- (window, #92 7608694065) **A slot whose name the crashed tree leaves absent is a free name.** -/
theorem slotR_free (L' : GooseLocalGS GF) (V' : Hist) (hV : V'.2 = []) (R : Roots) (sd : GoString) (J : Ino) (i : w64)
    (hv : V'.now.entry J (snap.snapDBName i) = none) :
    ⊢ slotR (hG := ⟨G, L'⟩) R sd J V' i ==∗ freeG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) (snap.snapDBPath sd i) := by
  iintro Hs
  imod slotR_settled L' V' hV R sd J i (· = none) hv $$ Hs with ⟨%dq', %qc', Hp', Hc', Hn', #Hnc, %hfits'⟩
  imodintro
  unfold freeG rootsIs
  iexists R, sd, snap.snapDBName i, dq', J, qc', namesOf V' J (.only [snap.snapDBName i])
  isplitr
  · ipureintro
    exact ⟨bootSnap.snapDBPath_child sd i, snap.snapDBName_nameOk i,
      by rw [namesOf_cur V' J (snap.snapDBName i), hv], hfits'⟩
  isplitr; · iempintro
  isplitr; · ipureintro; rfl
  iframe Hp' Hc' Hn' Hnc

/-- **A slot whose name the crashed tree leaves without a directory** is the claim on a gone name. -/
theorem slotR_gone (L' : GooseLocalGS GF) (V' : Hist) (hV : V'.2 = []) (R : Roots) (sd : GoString) (J : Ino) (i : w64)
    (hv : notDir (V'.now.entry J (snap.snapDBName i))) :
    ⊢ slotR (hG := ⟨G, L'⟩) R sd J V' i ==∗ goneG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) sd i := by
  iintro Hs
  imod slotR_settled L' V' hV R sd J i notDir hv $$ Hs with ⟨%dq', %qc', Hp', Hc', Hn', #Hnc, %hfits'⟩
  imodintro
  unfold goneG rootsIs
  iexists R, sd, dq', J, qc', namesOf V' J (.only [snap.snapDBName i])
  isplitr
  · ipureintro
    exact ⟨bootSnap.snapDBPath_child sd i, by rw [namesOf_cur V' J (snap.snapDBName i)]; exact hv, hfits'⟩
  isplitr; · iempintro
  isplitr; · ipureintro; rfl
  iframe Hp' Hc' Hn' Hnc

/-- **A slot whose name the crashed tree has a file at**, with that file, is a settled file. -/
theorem slotR_file (L' : GooseLocalGS GF) (V' : Hist) (hV : V'.2 = []) (R : Roots) (sd : GoString) (J : Ino) (i : w64)
    (x : Ino) (Dt : Data) (hv : V'.now.entry J (snap.snapDBName i) = some (.file x)) :
    ⊢ slotR (hG := ⟨G, L'⟩) R sd J V' i -∗ fileHoldsMDurS (hG := ⟨G, L'⟩) x Dt ==∗
      fileG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) (snap.snapDBPath sd i) Dt durNamed := by
  iintro Hs Hfh
  imod slotR_settled L' V' hV R sd J i (durNamed x) hv $$ Hs with ⟨%dq', %qc', Hp', Hc', Hn', #Hnc, %hfits'⟩
  imodintro
  unfold fileG rootsIs
  iexists R, sd, snap.snapDBName i, dq', J, qc', namesOf V' J (.only [snap.snapDBName i]), x
  isplitr
  · ipureintro
    exact ⟨bootSnap.snapDBPath_child sd i, snap.snapDBName_nameOk i,
      by rw [namesOf_cur V' J (snap.snapDBName i), hv], hfits'⟩
  isplitr; · iempintro
  isplitr; · ipureintro; rfl
  iframe Hp' Hc' Hn' Hnc Hfh

/-- **A file of the old generation at index `i`, across the crash**: what the crash promised of its name (`P`, durable
or pending), and the name now nothing (the new slot becomes a free name) or the file (taken from `crashRest`, whole,
with the new slot; settled). Generic in the old file's invariants, the new one raw at the new roots `Rn`. -/
theorem stepG_file (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R Rn : Roots) (J : Ino) (sd : GoString) (i : w64) (Dt : Data)
    (hDl : ∀ x ∈ Dl, V'.now.entry J (snap.snapDBName i) ≠ some (.file x))
    (P : Ino → Option Node → Prop) (hP : ∀ x v, P x v → v = none ∨ v = some (.file x))
    (Oi : IProp GF) (Sh : Roots → IProp GF) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      fileG (hG := ⟨G, L⟩) Oi Sh (snap.snapDBPath sd i) Dt P -∗
      slotR (hG := ⟨G, L'⟩) Rn sd J V' i ={⊤}=∗
      ∃ Dn : List Ino, ⌜∀ x ∈ Dn, V'.now.entry J (snap.snapDBName i) = some (.file x)⌝ ∗
        ⌜∃ x, P x (V'.now.entry J (snap.snapDBName i))⌝ ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (Dn ++ Dl) tt V' ∗
        ((⌜V'.now.entry J (snap.snapDBName i) = none⌝ ∗
            freeG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs Rn) (snap.snapDBPath sd i)) ∨
          (⌜(V'.now.entry J (snap.snapDBName i)).isSome⌝ ∗
            fileG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs Rn) (snap.snapDBPath sd i) Dt durNamed)) := by
  iintro #Hk #HshR #HE Hcr Hf Hs
  iunfold fileG at Hf
  icases Hf with ⟨%R0, %d, %b, %dq, %j, %qc, %h, %x, %hp, -, Hsh0, Hp, -, Hn, #Hnc, Hfh⟩
  obtain ⟨hpe, hb, -, -⟩ := hp
  imod claim_crash Q L L' Dl tt V' R J sd i Sh R0 d b dq (DFrac.own 1) j h (P x) hb hpe
    $$ Hk HshR HE Hcr Hsh0 Hp Hn Hnc with ⟨%hc, Hcr, -, -⟩
  obtain ⟨-, -, -, hPv⟩ := hc
  rcases hP x _ hPv with hv | hv
  · imod slotR_free L' V' hV Rn sd J i hv $$ Hs with Hfr
    imodintro
    iexists []
    rw [List.nil_append]
    iframe Hcr
    isplitr
    · ipureintro; intro y hy; simp at hy
    isplitr
    · ipureintro; exact ⟨x, hPv⟩
    ileft
    iframe Hfr
    ipureintro; exact hv
  · have hx : x ∉ Dl := fun hm => hDl x hm hv
    icases fileS_crash Q L L' Dl tt V' x hx ⟨J, snap.snapDBName i, hv⟩ Dt $$ Hcr Hfh with ⟨Hfh', Hcr⟩
    imod slotR_file L' V' hV Rn sd J i x Dt hv $$ Hs Hfh' with Hf'
    imodintro
    iexists [x]
    rw [List.singleton_append]
    iframe Hcr
    isplitr
    · ipureintro; intro y hy; simp at hy; subst hy; exact hv
    isplitr
    · ipureintro; exact ⟨x, hPv⟩
    iright
    iframe Hf'
    ipureintro; rw [hv]; rfl

/-- **A free name of the old generation at index `i`, across the crash**: still free. -/
theorem stepG_free (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R Rn : Roots) (J : Ino) (sd : GoString) (i : w64)
    (Oi : IProp GF) (Sh : Roots → IProp GF) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      freeG (hG := ⟨G, L⟩) Oi Sh (snap.snapDBPath sd i) -∗
      slotR (hG := ⟨G, L'⟩) Rn sd J V' i ={⊤}=∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' ∗
      freeG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs Rn) (snap.snapDBPath sd i) := by
  iintro #Hk #HshR #HE Hcr Hf Hs
  iunfold freeG at Hf
  icases Hf with ⟨%R0, %d, %b, %dq, %j, %qc, %h, %hp, -, Hsh0, Hp, -, Hn, #Hnc⟩
  obtain ⟨hpe, hb, -, -⟩ := hp
  imod claim_crash Q L L' Dl tt V' R J sd i Sh R0 d b dq (DFrac.own 1) j h (· = none) hb hpe
    $$ Hk HshR HE Hcr Hsh0 Hp Hn Hnc with ⟨%hc, Hcr, -, -⟩
  imod slotR_free L' V' hV Rn sd J i hc.2.2.2 $$ Hs with Hfr
  imodintro
  iframe Hcr Hfr

/-- **The gone names of the old generation, across the crash**: none has a directory. -/
theorem goneNames_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino) (tt : Bool)
    (V' : Hist) (R : Roots) (J : Ino) (sd : GoString) (Oi : IProp GF) (Sh : Roots → IProp GF) :
    ∀ Gn : GMap w64 Unit,
    (iprop(keptJ (hG := ⟨G, L⟩) R sd J ∗ osSharedInv (L := L) R ∗
      shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh ∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' ∗
      [∗map] i ↦ _x ∈ Gn, goneG (hG := ⟨G, L⟩) Oi Sh sd i) : IProp GF) ⊢ |={⊤}=>
      (⌜∀ i, Gn !! i ≠ none → notDir (V'.now.entry J (snap.snapDBName i))⌝ ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V') := by
  refine GMap.map_ind ?_ ?_
  · iintro ⟨-, -, -, Hcr, -⟩
    imodintro
    iframe Hcr
    ipureintro; intro i hi; exact absurd (GMap.lookup_empty i) hi
  · intro k v m hk IH
    iintro ⟨#Hk, #HshR, #HE, Hcr, HG⟩
    icases (BigSepM.bigSepM_insert (Φ := fun (i : w64) (_x : Unit) => goneG (hG := ⟨G, L⟩) Oi Sh sd i) hk).1 $$ HG
      with ⟨Hg, HG⟩
    iunfold goneG at Hg
    icases Hg with ⟨%R0, %d, %dq, %j, %qc, %h, %hp, -, Hsh0, Hp, -, Hn, #Hnc⟩
    imod claim_crash Q L L' Dl tt V' R J sd k Sh R0 d (snap.snapDBName k) dq (DFrac.own 1) j h notDir
      (snap.snapDBName_nameOk k) hp.1 $$ Hk HshR HE Hcr Hsh0 Hp Hn Hnc with ⟨%hc, Hcr, -, -⟩
    imod IH $$ [Hcr HG] with ⟨%hm, Hcr⟩
    · iframe Hk HshR HE Hcr HG
    imodintro
    iframe Hcr
    ipureintro
    intro i hi
    by_cases hik : k = i
    · subst hik; exact hc.2.2.2
    · rw [GMap.lookup_insert_ne m v hik] at hi; exact hm i hi

/-- What the old generation holds at index `i`, over `Oi` and `Sh`. -/
def oldAtG (L : GooseLocalGS GF) (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString)
    (img : w64 → Data → IProp GF) (E : GMap w64 Unit) (M : GMap w64 Data) (F : GMap w64 Unit) (i : w64) :
    IProp GF :=
  iprop(optF (M !! ·) (fun i D => fileOldG (hG := ⟨G, L⟩) Oi Sh sd img E i D) i ∗
    optF (F !! ·) (fun i _ => freeG (hG := ⟨G, L⟩) Oi Sh (snap.snapDBPath sd i)) i)

/-- What the new generation holds at index `i`, raw at `R`, with the revived index `ko`. -/
def newAtRK (L' : GooseLocalGS GF) (R : Roots) (V' : Hist) (J : Ino) (sd : GoString)
    (img : w64 → Data → IProp GF) (E : GMap w64 Unit) (M : GMap w64 Data) (F : GMap w64 Unit)
    (ko : Option (w64 × Data)) (i : w64) : IProp GF :=
  iprop(optF (keepMK V' J E M ko) (fun i D => fileOldG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) sd img E i D) i ∗
    optF (keepF V' J E M F) (fun i _ => freeG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) (snap.snapDBPath sd i)) i ∗
    optF (goneK E M ko) (fun i _ => goneG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) sd i) i)

/-- **Index `i` across the crash**: a durable file comes back whole under its name; a pending one whole or gone (its name
then free); a free name stays free; an index saved and no longer in the files (`E ∖ M`) is a gone name, but for the
revived one (`ko`), a settled file from its kit. -/
theorem stepG_indexK (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R Rn : Roots) (J : Ino) (sd : GoString) (img : w64 → Data → IProp GF)
    (E : GMap w64 Unit) (M : GMap w64 Data) (F : GMap w64 Unit)
    (hMF : ∀ i, F !! i ≠ none ↔ (E !! i = none ∧ M !! i = none)) (ko : Option (w64 × Data))
    (hko : ∀ j Dj, ko = some (j, Dj) → E !! j ≠ none ∧ M !! j = none)
    (hgone : ∀ i, E !! i ≠ none → M !! i = none → notDir (V'.now.entry J (snap.snapDBName i))) (i : w64)
    (hDl : ∀ x ∈ Dl, V'.now.entry J (snap.snapDBName i) ≠ some (.file x))
    (Oi : IProp GF) (Sh : Roots → IProp GF) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      oldAtG L Oi Sh sd img E M F i -∗ slotR (hG := ⟨G, L'⟩) Rn sd J V' i -∗
      reviveAt (hG := ⟨G, L⟩) J V' img ko i ={⊤}=∗
      ∃ Dn : List Ino, ⌜∀ x ∈ Dn, V'.now.entry J (snap.snapDBName i) = some (.file x)⌝ ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (Dn ++ Dl) tt V' ∗
        newAtRK L' Rn V' J sd img E M F ko i := by
  classical
  by_cases hk : ∃ Dj, ko = some (i, Dj)
  · -- the revived index
    obtain ⟨Dj, rfl⟩ := hk
    obtain ⟨hEi, hMi⟩ := hko i Dj rfl
    have hFi : F !! i = none := Classical.byContradiction fun h => hEi ((hMF i).1 h).1
    have hkM : keepMK V' J E M (some (i, Dj)) i = some Dj := by simp [keepMK]
    have hkF : keepF V' J E M F i = none := by unfold keepF; rw [hMi]; exact hFi
    have hkG : goneK E M (some (i, Dj)) i = none := by simp [goneK, kidx]
    rw [reviveAt_eq (hG := ⟨G, L⟩)]
    unfold newAtRK
    rw [optF_some hkM, optF_none hkF, optF_none hkG]
    iintro #Hk #HshR #HE Hcr - Hs Hkit
    iunfold reviveG at Hkit
    icases Hkit with ⟨%x, %hv, Hfh, #Himg⟩
    have hx : x ∉ Dl := fun hm => hDl x hm hv
    icases fileS_crash Q L L' Dl tt V' x hx ⟨J, snap.snapDBName i, hv⟩ Dj $$ Hcr Hfh with ⟨Hfh', Hcr⟩
    imod slotR_file L' V' hV Rn sd J i x Dj hv $$ Hs Hfh' with Hf
    imodintro
    iexists [x]
    rw [List.singleton_append]
    iframe Hcr
    isplitr
    · ipureintro; intro y hy; simp at hy; subst hy; exact hv
    isplitl [Hf]
    · unfold fileOldG
      isplitl [Hf]
      · ileft; iframe Hf; ipureintro; exact hEi
      iexact Himg
    isplitr <;> iempintro
  rw [reviveAt_ne (hG := ⟨G, L⟩) _ _ _ ko i hk]
  have hopt : ∀ (Φ : w64 → Data → IProp GF),
      optF (keepMK V' J E M ko) Φ i = optF (keepM V' J E M) Φ i := fun Φ => by
    unfold optF; rw [keepMK_ne hk]
  iintro #Hk #HshR #HE Hcr Ho Hs -
  unfold oldAtG newAtRK
  rw [hopt]
  icases Ho with ⟨HoM, HoF⟩
  cases hMi : M !! i with
  | some D =>
    have hkG : goneK E M ko i = none := by simp [goneK, hMi]
    rw [optF_some (f := (M !! ·)) hMi, optF_none hkG]
    unfold fileOldG
    icases HoM with ⟨Hd, #Himg⟩
    icases Hd with (⟨%hE, Hf⟩ | ⟨%hE, Hf⟩)
    · imod stepG_file Q L L' Dl tt V' hV R Rn J sd i D hDl durNamed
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
      isplitr <;> iempintro
    · imod stepG_file Q L L' Dl tt V' hV R Rn J sd i D hDl pendNamed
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
        isplitr <;> iempintro
  | none =>
    have hkM : keepM V' J E M i = none := by unfold keepM; rw [hMi]
    have hkF : keepF V' J E M F i = F !! i := by unfold keepF; rw [hMi]
    rw [optF_none hkM]
    cases hFi : F !! i with
    | some u =>
      have hkG : goneK E M ko i = none := by
        have hE := ((hMF i).1 (by rw [hFi]; simp)).1
        simp [goneK, hE]
      rw [optF_some (f := (F !! ·)) hFi, optF_some (f := keepF V' J E M F) (hkF.trans hFi), optF_none hkG]
      imod stepG_free Q L L' Dl tt V' hV R Rn J sd i Oi Sh $$ Hk HshR HE Hcr HoF Hs with ⟨Hcr, Hfr⟩
      imodintro
      iexists []
      rw [List.nil_append]
      iframe Hcr Hfr
      ipureintro; exact fun x hx => by simp at hx
    | none =>
      have hEi : E !! i ≠ none := fun hE => (hMF i).2 ⟨hE, hMi⟩ hFi
      have hkG : goneK E M ko i = some () := by simp [goneK, hEi, hMi, kidx_ne hk]
      rw [optF_none (f := keepF V' J E M F) (hkF.trans hFi), optF_some hkG]
      imod slotR_gone L' V' hV Rn sd J i (hgone i hEi hMi) $$ Hs with Hg
      imodintro
      iexists []
      rw [List.nil_append]
      iframe Hcr Hg
      ipureintro; exact fun x hx => by simp at hx

/-- **Every index of `l` across the crash**: the files the crash kept taken from `crashRest` one by one (a file is named
once in the crashed tree: `TreeWf`). -/
theorem loopGK (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R Rn : Roots) (J : Ino) (sd : GoString) (img : w64 → Data → IProp GF)
    (E : GMap w64 Unit) (M : GMap w64 Data) (F : GMap w64 Unit)
    (hMF : ∀ i, F !! i ≠ none ↔ (E !! i = none ∧ M !! i = none)) (ko : Option (w64 × Data))
    (hko : ∀ j Dj, ko = some (j, Dj) → E !! j ≠ none ∧ M !! j = none)
    (hgone : ∀ i, E !! i ≠ none → M !! i = none → notDir (V'.now.entry J (snap.snapDBName i)))
    (huniq : ∀ j1 b1 j2 b2 n, V'.now.entry j1 b1 = some n → V'.now.entry j2 b2 = some n →
      j1 = j2 ∧ b1 = b2) (Oi : IProp GF) (Sh : Roots → IProp GF) :
    ∀ (l : List w64) (Dl : List Ino), l.Nodup →
    (∀ x ∈ Dl, ∀ i ∈ l, V'.now.entry J (snap.snapDBName i) ≠ some (.file x)) →
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      ([∗list] i ∈ l, (oldAtG L Oi Sh sd img E M F i ∗ slotR (hG := ⟨G, L'⟩) Rn sd J V' i) ∗
        reviveAt (hG := ⟨G, L⟩) J V' img ko i) ={⊤}=∗
      ∃ D' : List Ino, crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D' ++ Dl) tt V' ∗
        [∗list] i ∈ l, newAtRK L' Rn V' J sd img E M F ko i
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
    imod stepG_indexK Q L L' Dl tt V' hV R Rn J sd img E M F hMF ko hko hgone i
      (fun x hx => hDl x hx i (List.mem_cons_self ..)) Oi Sh $$ Hk HshR HE Hcr Ho Hs Hkt
      with ⟨%Dn, %hDn, Hcr, Hn⟩
    imod loopGK Q L L' tt V' hV R Rn J sd img E M F hMF ko hko hgone huniq Oi Sh l (Dn ++ Dl) hl'.2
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

/-- Rebuild the new whole directory claim from facts read from the
old generation. No old ownership crosses the crash. -/
theorem dirOwnRawR_safe (L' : GooseLocalGS GF) (R : Roots) (J : Ino) (sd : GoString)
    (V : Hist) (hV : V.2 = []) (hs : namesSafeAt V J (.except snap.snapDirNames)) :
    dirOwnRawR (hG := ⟨G, L'⟩) R sd J V ⊢ |==>
      dirR (hG := ⟨G, L'⟩) R sd J (namesOf V J (.except snap.snapDirNames)) := by
  unfold dirOwnRawR dirR
  iintro ⟨%q, %qc, Hp, Hc, Hn⟩
  imod osCommitLb_zero (L := L') with #H0
  imodintro
  iexists q, qc, 0
  iframe Hp Hc Hn H0
  ipureintro
  refine ⟨fun b hb ht K _ j h => ?_, fun b hb K _ h => ?_⟩
  · rw [namesOf_nil_valAfterN V hV J _ b hb K] at h
    exact (hs b hb).1 ht j h
  · rw [namesOf_nil_valAfterN V hV J _ b hb K] at h
    exact (hs b hb).2 h

/-- (window, #92 7608694065) **The leftover probe file across a crash** (`bodyCrashMK`'s first step, alone): taken from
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

/-- **The directory's contents across the crash**: the leftover probe file taken from `crashRest`, every index stepped
(`loopGK`), the new contents raw at the new roots `Rn`, at `img'` and `Rm'`. Generic in the old files' invariants (`Oi`,
`Sh`): the raw form's and the running invariant's.

An index of `E ∖ M` (saved, no longer in the files) has no directory at its name in the crashed tree (`hgone`) and its
removal fact, but for the one index `out`, taken out and not durably renamed: the caller puts its file back
(`ko`, `reviveG`: the crash lost the rename) or gives its removal fact (`outDone`). The removal facts are weakened once, by
a wand that may own what it reads (`HW`). -/
theorem bodyCrashMK (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R Rn : Roots) (J : Ino) (sd : GoString) (γd : GName)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF) (ko : Option (w64 × Data)) (out : Option w64)
    (hD : ∀ x ∈ D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x))
    (hDt : ∀ x ∈ D, V'.now.entry J go!".touch" ≠ some (.file x))
    (Oi : IProp GF) (Sh : Roots → IProp GF) (M : GMap w64 Data) (E F : GMap w64 Unit)
    (hMF : ∀ i, F !! i ≠ none ↔ (E !! i = none ∧ M !! i = none))
    (hgone : ∀ i, E !! i ≠ none → M !! i = none → notDir (V'.now.entry J (snap.snapDBName i)))
    (hout : ∀ i, out = some i → E !! i ≠ none ∧ M !! i = none) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      shEq (hG := ⟨G, L⟩) Q L L' tt V' R Sh -∗
      (∀ S : w64 → Prop, □ (∀ i, ⌜S i⌝ → Rm i) -∗ □ (∀ i, ⌜S i⌝ → Rm' i)) -∗ outDone Rm' out ko -∗
      □ (∀ j Dt, img j Dt -∗ img' j Dt) -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      ghostMapAuth γd 1 E -∗ ([∗map] i ↦ D ∈ M, fileOldG (hG := ⟨G, L⟩) Oi Sh sd img E i D) -∗
      ([∗map] i ↦ _x ∈ F, freeG (hG := ⟨G, L⟩) Oi Sh (snap.snapDBPath sd i)) -∗
      □ (∀ i, ⌜E !! i ≠ none⌝ → snapSaved (hG := ⟨G, L⟩) γd i) -∗
      □ (∀ i, ⌜E !! i ≠ none ∧ M !! i = none ∧ out ≠ some i⌝ → Rm i) -∗
      ([∗list] i ∈ snap.allW64, slotR (hG := ⟨G, L'⟩) Rn sd J V' i) -∗
      reviveG (hG := ⟨G, L⟩) J V' img ko ={⊤}=∗
      ∃ (D' : List Ino) (M' : GMap w64 Data) (F' : GMap w64 Unit), ⌜(∀ i, M' !! i = keepMK V' J E M ko i) ∧
          ∀ j Dj, ko = some (j, Dj) → E !! j ≠ none⌝ ∗
        snapTouchOwn (hG := ⟨G, L'⟩) (namesOf V' J (.except snap.snapDirNames)) ∗
        ghostMapAuth γd 1 E ∗ ⌜∀ i, F' !! i ≠ none ↔ (E !! i = none ∧ M' !! i = none)⌝ ∗
        ([∗map] i ↦ D ∈ M', fileOldG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs Rn) sd img' E i D) ∗
        restNames (hG := ⟨G, L'⟩) iprop(emp) (rootsIs Rn) sd E M' F' ∗
        □ (∀ i, ⌜E !! i ≠ none⌝ → snapSaved (hG := ⟨G, L'⟩) γd i) ∗
        □ (∀ i, ⌜E !! i ≠ none ∧ M' !! i = none⌝ → Rm' i) ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D' ++ D) tt V' := by
  classical
  iintro #Hk #Hsh #HE HW #Hod #Himg Hcr Ha HM HF #HEs #HRm Hslots Hkit
  imod crashRest_treeWf' Q L L' D tt V' R ⊤ CoPset.subseteq_top $$ Hsh Hcr with ⟨%hwf, Hcr⟩
  -- the revived index is the one taken out
  ihave %hkout := outDone_ko (hG := ⟨G, L⟩) Rm' out ko $$ Hod
  have hko : ∀ j Dj, ko = some (j, Dj) → E !! j ≠ none ∧ M !! j = none := fun j Dj hj =>
    hout j (hkout j Dj hj)
  -- the removal facts weakened, away from the taken index
  ihave #HRm2 := HW $$ %(fun i => E !! i ≠ none ∧ M !! i = none ∧ out ≠ some i) HRm
  ihave HM := map_toList _ snap.allW64 M bootSnap.allW64_nodup (fun i _ => bootSnap.mem_allW64 i) $$ HM
  ihave HF := map_toList _ snap.allW64 F bootSnap.allW64_nodup (fun i _ => bootSnap.mem_allW64 i) $$ HF
  ihave Hold := BigSepL.bigSepL_sep_eqv_symm.1 $$ [HM HF]
  · iframe HM HF
  ihave Hall := BigSepL.bigSepL_sep_eqv_symm.1 $$ [Hold Hslots]
  · iframe Hold Hslots
  ihave Hkits := bigSepL_revive (hG := ⟨G, L⟩) J V' img ko snap.allW64 bootSnap.allW64_nodup
    (fun j _ _ => bootSnap.mem_allW64 j) $$ Hkit
  ihave Hall := BigSepL.bigSepL_sep_eqv_symm.1 $$ [Hall Hkits]
  · iframe Hall Hkits
  -- the leftover probe file: taken from `crashRest`, whole
  have htouchName : ∀ i, snap.snapDBName i ≠ go!".touch" := by
    intro i h
    have hl := congrArg List.length h
    rw [bootSnap.snapDBName_length] at hl
    simp at hl
  icases snapTouch_crash Q L L' D tt V' J hDt $$ Hcr with ⟨%Dt, %hDtT, Hcr, HtouchO⟩
  have hDl : ∀ x ∈ Dt ++ D, ∀ i ∈ snap.allW64, V'.now.entry J (snap.snapDBName i) ≠ some (.file x) := by
    intro x hx i _ hxi
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨-, hn⟩ := hwf.2.2.2.2 J _ J _ _ hxi (hDtT x hx)
      exact htouchName i hn
    · exact hD x hx i hxi
  imod loopGK Q L L' tt V' hV R Rn J sd img E M F hMF ko hko hgone hwf.2.2.2.2 Oi Sh snap.allW64 (Dt ++ D)
    bootSnap.allW64_nodup hDl $$ Hk Hsh HE Hcr [Hall] with ⟨%D', Hcr, Hnew⟩
  · unfold oldAtG; iexact Hall
  -- the new generation's maps
  unfold newAtRK
  icases BigSepL.bigSepL_sep_eqv.1 $$ Hnew with ⟨HM', Hnew⟩
  icases BigSepL.bigSepL_sep_eqv.1 $$ Hnew with ⟨HF', HG'⟩
  icases list_toMap _ _ snap.allW64 bootSnap.allW64_nodup $$ HM' with ⟨%M', %hM', -, HM'⟩
  icases list_toMap _ _ snap.allW64 bootSnap.allW64_nodup $$ HF' with ⟨%F', %hF', -, HF'⟩
  icases list_toMap _ _ snap.allW64 bootSnap.allW64_nodup $$ HG' with ⟨%G', %hG', -, HG'⟩
  have hM'i : ∀ i, M' !! i = keepMK V' J E M ko i := fun i => hM' i (bootSnap.mem_allW64 i)
  have hF'i : ∀ i, F' !! i = keepF V' J E M F i := fun i => hF' i (bootSnap.mem_allW64 i)
  have hG'i : ∀ i, G' !! i = goneK E M ko i := fun i => hG' i (bootSnap.mem_allW64 i)
  -- an index saved and not in the new files was so before, and is not the revived one
  have hback : ∀ i, E !! i ≠ none → (M' !! i = none ↔ M !! i = none ∧ kidx ko ≠ some i) := by
    intro i hEi
    rw [hM'i]
    by_cases hk : ∃ Dj, ko = some (i, Dj)
    · obtain ⟨Dj, rfl⟩ := hk
      simp [keepMK, kidx]
    rw [keepMK_ne hk]
    have hkp : keepP V' J E i := Or.inr hEi
    cases hMi : M !! i with
    | none => simp [keepM, hMi, kidx_ne hk]
    | some Dt => simp [keepM, hMi, hkp]
  -- the image facts weakened, `img → img'`
  ihave HM' := BigSepM.bigSepM_impl (Ψ := fun i Dt =>
    fileOldG (hG := ⟨G, L'⟩) iprop(emp) (rootsIs Rn) sd img' E i Dt) $$ HM' []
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
  isplitr; · ipureintro; exact ⟨hM'i, fun j Dj hj => (hko j Dj hj).1⟩
  iframe Ha HM'
  isplitr
  · ipureintro
    intro i
    rw [hF'i, hM'i]
    by_cases hk : ∃ Dj, ko = some (i, Dj)
    · obtain ⟨Dj, hkd⟩ := hk
      obtain ⟨hEi, hMi⟩ := hko i Dj hkd
      have hFi : F !! i = none := Classical.byContradiction fun h => hEi ((hMF i).1 h).1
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
  isplitl [HF' HG']
  · iunfold restNames
    iframe HF'
    iexists G'
    iframe HG'
    ipureintro
    intro i
    rw [hG'i]
    by_cases hEi : E !! i = none
    · simp [goneK, hEi]
    · rw [hback i hEi]
      simp [goneK, hEi]
  isplitr
  · iintro !> %i %hi
    iapply snapSaved_gen L L'
    iapply HEs $$ %i %hi
  iintro !> %i %hi
  obtain ⟨hMi, hki⟩ := (hback i hi.1).1 hi.2
  by_cases ho : out = some i
  · iapply outDone_rm (hG := ⟨G, L⟩) Rm' out ko i ho hki $$ Hod
  · iapply HRm2 $$ %i %(And.intro hi.1 (And.intro hMi ho))

/-- **Raw contents cross a crash** (`bodyCrashMK` at the raw form, nothing taken out): what `snapDirRawM_crash` and the
pinned form's share. -/
theorem rawContents_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R : Roots) (J J0 : Ino) (h0 : NamesH) (sd : GoString) (γd : GName)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF) (M : GMap w64 Data) (E F : GMap w64 Unit)
    (hJ : lookupH R V' sd = some (.dir J))
    (hD : ∀ x ∈ D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x))
    (hDt : ∀ x ∈ D, V'.now.entry J go!".touch" ≠ some (.file x))
    (hMF : ∀ i, F !! i ≠ none ↔ (E !! i = none ∧ M !! i = none)) :
    ⊢ dirR (hG := ⟨G, L⟩) R sd J0 h0 -∗ ghostMapAuth γd 1 E -∗
      ([∗map] i ↦ D ∈ M, fileOldG (hG := ⟨G, L⟩) iprop(emp) (rootsIs R) sd img E i D) -∗
      restNames (hG := ⟨G, L⟩) iprop(emp) (rootsIs R) sd E M F -∗
      □ (∀ i, ⌜E !! i ≠ none⌝ → snapSaved (hG := ⟨G, L⟩) γd i) -∗
      □ (∀ i, ⌜E !! i ≠ none ∧ M !! i = none⌝ → Rm i) -∗ osSharedInv (L := L) R -∗
      □ (∀ j, Rm j -∗ Rm' j) -∗ □ (∀ j Dt, img j Dt -∗ img' j Dt) -∗
      snapDirKeptF (hG := ⟨G, L⟩) R V' sd -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      dirOwnRawR (hG := ⟨G, L'⟩) R sd J V' -∗
      ([∗list] i ∈ snap.allW64, slotR (hG := ⟨G, L'⟩) R sd J V' i) ={⊤}=∗
      ∃ (D' : List Ino) (M' : GMap w64 Data), ⌜∀ i, M' !! i = keepM V' J E M i⌝ ∗
        snapDirRawM (hG := ⟨G, L'⟩) R sd γd img' Rm' M' E ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D' ++ D) tt V' := by
  iintro Hd0 Ha HM Hrest #HEs #HRm #Hsh #Hrm #Himg #Hk Hcr Hown Hslots
  ihave #HkJ : keptJ (hG := ⟨G, L⟩) R sd J $$ []
  · iunfold keptJ
    iintro !> %dq %j Hp
    iunfold snapDirKeptF at Hk
    ihave %h := Hk $$ Hp
    ipureintro; rw [hJ] at h; injection h with h; injection h with h; exact h.symm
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
  iunfold restNames at Hrest
  icases Hrest with ⟨HF, %Gn, %hG, HG⟩
  imod goneNames_crash Q L L' D tt V' R J sd iprop(emp) (rootsIs R) Gn $$ [Hcr HG] with ⟨%hgn, Hcr⟩
  · iframe HkJ Hsh HE Hcr HG
  imod bodyCrashMK Q L L' D tt V' hV R R J sd γd img img' Rm Rm' none none hD hDt iprop(emp) (rootsIs R) M E F hMF
    (fun i hE hM => hgn i ((hG i).2 ⟨hE, hM⟩)) (fun i h => by cases h)
    $$ HkJ Hsh HE [] [] Himg Hcr Ha HM HF HEs [] Hslots []
    with ⟨%D', %M', %F', %hM', Ht, Ha, %hMF', HM', HF', #HEs', #HRm', Hcr⟩
  · iintro %S #Hr
    iintro !> %i %hi
    iapply Hrm
    iapply Hr $$ %i %hi
  · iunfold outDone; ileft; ipureintro; rfl
  · iintro !> %i %hi
    iapply HRm $$ %i %(And.intro hi.1 hi.2.1)
  · iunfold reviveG; iempintro
  imodintro
  iexists D', M'
  iframe Hcr
  isplitr; · ipureintro; exact hM'.1
  iunfold snapDirRawM
  iexists J, namesOf V' J (.except snap.snapDirNames), F'
  iframe Hdn Ht Ha HM' HF' HEs' HRm'
  ipureintro; exact hMF'

/-- **The raw form with its contents named crosses a crash, credit-free** (see the file header; D10, I-S: the durable names
`E` are kept, the files are `keepM`'s): from the old generation's raw form at `R` (its probe file left behind), the old
generation's shared invariant at `R`, the image and removal facts' weakenings, T7's `snapDirKeptF`, the crash rest, and
the new generation's claims pinned at `R` (`dirOwnRawR`, `slotR`): the new generation's raw form at `R`, with the kept
files taken from `crashRest`. -/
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
  iunfold snapDirRawM at Hraw
  icases Hraw with ⟨%J0, %h0, %F, Hd0, -, Ha, %hMF, HM, HF, #HEs, #HRm⟩
  iapply rawContents_crash Q L L' D tt V' hV R J J0 h0 sd γd img img' Rm Rm' M E F hJ hD hDt hMF
    $$ Hd0 Ha HM HF HEs HRm Hsh Hrm Himg Hk Hcr Hown Hslots

/-- **The raw directory crosses a crash, credit-free** (`snapDirRawM_crash`, the contents hidden). -/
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
  icases (snapDirRaw_iff_M (hG := ⟨G, L⟩) R sd γd img Rm).1 $$ Hraw with ⟨%M, %E, Hraw⟩
  imod snapDirRawM_crash Q L L' D tt V' hV R J sd γd img img' Rm Rm' M E hJ hD hDt
    $$ Hraw Hsh Hrm Himg Hk Hcr Hown Hslots with ⟨%D', %M', -, Hraw, Hcr⟩
  imodintro
  iexists D'
  iframe Hcr
  iapply (snapDirRaw_iff_M (hG := ⟨G, L'⟩) R sd γd img' Rm').2
  iexists M', E
  iexact Hraw

/-- **The slot of a taken file, across the crash** (`takeCrash`): a held file is there; of a moved one's name the crash
leaves no directory. The slot is given back: its owner may read the claim against more of the crash (`crashRest_region'`,
the rename's two names together). -/
theorem takenSlot_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino) (tt : Bool)
    (V' : Hist) (R : Roots) (J : Ino) (sd : GoString) (img : w64 → Data → IProp GF) (Rm : SnapRel GF) (i : w64)
    (st : TakeSt) :
    ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      shEq (hG := ⟨G, L⟩) Q L L' tt V' R (osSharedInv (L := L)) -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      takenSlot (hG := ⟨G, L⟩) sd img Rm i st ={⊤}=∗
      ⌜takeCrash V' J i st⌝ ∗ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' ∗
        takenSlot (hG := ⟨G, L⟩) sd img Rm i st := by
  have hfs := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  obtain ⟨⟨J0, h, is, D⟩, o⟩ := st
  cases o with
  | none =>
    unfold takenSlot takenHeld
    simp only [onFs_some hfs]
    iintro #Hk #HshR #HE Hcr ⟨⟨Hn, #Hnc, Hf⟩, #Hi, Hh⟩
    iunfold nameAtFQH at Hn
    icases Hn with ⟨%R0, %d, %dq, %qc, %hp, #Hinv, #Hsh0, Hp, Hc, Hn⟩
    imod claim_crash Q L L' Dl tt V' R J sd i (osSharedInv (L := L)) R0 d (snap.snapDBName i) dq _ J0 h (durNamed is)
      hp.2.1 hp.1 $$ Hk HshR HE Hcr Hsh0 Hp Hn Hnc with ⟨%hc, Hcr, Hp, Hn⟩
    imodintro
    iframe Hcr Hf Hh Hi Hnc
    isplitr
    · ipureintro; exact ⟨hc.2.2.1, hc.2.2.2⟩
    iunfold nameAtFQH
    iexists R0, d, dq, qc
    iframe Hinv Hsh0 Hp Hc Hn
    ipureintro; exact hp
  | some xe =>
    obtain ⟨x, e⟩ := xe
    unfold takenSlot takenMoved
    simp only [onFs_some hfs]
    iintro #Hk #HshR #HE Hcr ⟨⟨%h', Hc, %hm, #Hnc, Hf⟩, #Hi, Hh⟩
    iunfold snapClaim at Hc
    icases Hc with ⟨%R0, %d, %dq, %qc, %hp, #Hinv, #Hsh0, Hp, Hc, Hn⟩
    ihave #Hnc' : nameCrash (hG := ⟨G, L⟩) h' J0 (snap.snapDBName i) notDir $$ []
    · iunfold nameCrash at Hnc
      icases Hnc with ⟨%n, #Hlb, %hcl⟩
      iunfold nameCrash
      iexists n
      iframe Hlb
      ipureintro; exact (movedHist_notDir J0 (snap.snapDBName i) h h' is x n e hm.2 hcl).2
    imod claim_crash Q L L' Dl tt V' R J sd i (osSharedInv (L := L)) R0 d (snap.snapDBName i) dq _ J0 h' notDir
      hp.2.1 hp.1 $$ Hk HshR HE Hcr Hsh0 Hp Hn Hnc' with ⟨%hc, Hcr, Hp, Hn⟩
    imodintro
    iframe Hcr Hh
    isplitr
    · ipureintro; exact ⟨hc.2.2.1, hc.2.2.2⟩
    isplitl
    rotate_left
    · iexact Hi
    iexists h'
    iframe Hnc Hf
    isplitl
    · iunfold snapClaim
      iexists R0, d, dq, qc
      iframe Hinv Hsh0 Hp Hc Hn
      ipureintro; exact hp
    ipureintro; exact hm

/-- **The running generation's directory opened at a crash** (the first half of its crossing): the old generation's
invariant with its crash token, its `crashed` and the law's one credit (the invariant's later), and a one-shot reading of
the directory's path as the crashed tree's (`readPath`: not persistent, it may own the claims it reads; from T7's
`snapDirKeptF`, `kept_readPath`). The invariant is closed on its crashed arm. Gives the contents (`dirLeft`), and apart
from them the slot of the one file taken out, if any, with what the crash left at its name (`takeLeft`): its owner decides
what becomes of it before `snapDir_crashFin`. -/
theorem snapDir_crashOpen (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (R : Roots) (J : Ino) (sd : GoString) (γd γt : GName)
    (img : w64 → Data → IProp GF) (Rm : SnapRel GF) (hJ : lookupH R V' sd = some (.dir J)) :
    ⊢ £ 1 -∗ keepInput L sd γd γt img Rm -∗ crashed (hC := L.goose_crashGS) -∗
      readPath L R V' sd (⊤ \ ↑snapDirN) -∗ osSharedInv (L := L) R -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' ={⊤}=∗
      ∃ (M : GMap w64 Data) (E : GMap w64 Unit) (o : Option (w64 × TakeSt)),
        dirLeft (hG := ⟨G, L⟩) R sd γd img Rm.rm J V' M E (o.map Prod.fst) ∗
        takeLeft (hG := ⟨G, L⟩) sd img Rm J V' γt o ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' := by
  classical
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
  iintro Hlc Hkeep #Hcrd HK1 #Hsh Hcr
  imod keep_crash_read nec Q L L' D tt V' R J sd γd γt img Rm hJ
    $$ Hlc Hkeep Hcrd HK1 Hsh Hcr with ⟨Hb, Hcr, #Hpd, %hsafe⟩
  ihave #HkJ : keptJ (hG := ⟨G, L⟩) R sd J $$ []
  · iunfold keptJ
    iintro !> %dq %j Hp
    iapply osPathS_agree (L := L) R sd dq DFrac.discard j J $$ Hp Hpd
  ihave #HE : shEq (hG := ⟨G, L⟩) Q L L' tt V' R (osSharedInv (L := L)) $$ []
  · iunfold shEq
    iintro !> %R0 %Dl #Hr Hcr
    iapply crashRest_roots Q L L' Dl tt V' R R0 ⊤ CoPset.subseteq_top $$ Hsh Hr Hcr
  iunfold snapDirBody at Hb
  icases Hb with ⟨%M, %E, %F, %Gn, %T, Ha, HT, %hMF, %hTG, %hTn, HM, HF, HTs, HGs, #HEs⟩
  ihave HM := (BigSepM.bigSepM_mono_of_forall (Ψ := fun i Dt =>
    fileOldG (hG := ⟨G, L⟩) (osInv (L := L)) (osSharedInv (L := L)) sd img E i Dt)
    (fun {i Dt} => by rw [hfileO])) $$ HM
  ihave HF := (BigSepM.bigSepM_mono_of_forall (Ψ := fun i (_ : Unit) =>
    freeG (hG := ⟨G, L⟩) (osInv (L := L)) (osSharedInv (L := L)) (snap.snapDBPath sd i))
    (fun {i _} => by rw [hfreeO])) $$ HF
  -- the gone names
  ihave HGs := (BigSepM.bigSepM_mono_of_forall (Ψ := fun i (_ : Unit) =>
    iprop(goneG (hG := ⟨G, L⟩) (osInv (L := L)) (osSharedInv (L := L)) sd i ∗ □ Rm.rm i))
    (fun {i _} => (takenGone_goneG (hG := ⟨G, L⟩) (ne := nec) sd Rm i).1)) $$ HGs
  icases (BiEntails.of_eq BigSepM.bigSepM_sep_eq).1 $$ HGs with ⟨HG, #HGr⟩
  imod goneNames_crash Q L L' D tt V' R J sd (osInv (L := L)) (osSharedInv (L := L)) Gn $$ [Hcr HG] with ⟨%hgn, Hcr⟩
  · iframe HkJ Hsh HE Hcr HG
  -- the taken file: at most one
  ihave %hT1 := takenSlots_one (hG := ⟨G, L⟩) sd img Rm T $$ HTs
  -- the contents, once what is taken out is known
  have hleft : ∀ out : Option w64, (∀ i, T !! i ≠ none ↔ out = some i) →
      (∀ i, out = some i → notDir (V'.now.entry J (snap.snapDBName i))) →
      ⊢ keptJ (hG := ⟨G, L⟩) R sd J -∗ ghostMapAuth γd 1 E -∗
        ([∗map] i ↦ D ∈ M, fileOldG (hG := ⟨G, L⟩) (osInv (L := L)) (osSharedInv (L := L)) sd img E i D) -∗
        ([∗map] i ↦ _x ∈ F, freeG (hG := ⟨G, L⟩) (osInv (L := L)) (osSharedInv (L := L)) (snap.snapDBPath sd i)) -∗
        □ (∀ i, ⌜E !! i ≠ none⌝ → snapSaved (hG := ⟨G, L⟩) γd i) -∗ □ ([∗map] i ↦ _x ∈ Gn, □ Rm.rm i) -∗
        dirLeft (hG := ⟨G, L⟩) R sd γd img Rm.rm J V' M E out := by
    intro out hTo hod
    iintro #Hk Ha HM HF #HEs #HGr
    iunfold dirLeft
    iexists F
    iframe Ha HM HF HEs Hk
    isplitr; · ipureintro; exact hMF
    isplitr
    · ipureintro
      refine ⟨fun i hEi hMi => ?_, fun i hi => (hTG i).1 (.inl ((hTo i).2 hi)), hsafe⟩
      rcases (hTG i).2 ⟨hEi, hMi⟩ with ht | hg
      · exact hod i ((hTo i).1 ht)
      · exact hgn i hg
    iintro !> %i %hi
    have hg : Gn !! i ≠ none := by
      rcases (hTG i).2 ⟨hi.1, hi.2.1⟩ with ht | hg
      · exact absurd ((hTo i).1 ht) hi.2.2
      · exact hg
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hg
    ihave #Hr := (BigSepM.bigSepM_lookup (Φ := fun (i : w64) (_x : Unit) => iprop(□ Rm.rm i)) hu) $$ HGr
    iexact Hr
  rcases hT1 with rfl | ⟨i, st, rfl⟩
  · imodintro
    iexists M, E, none
    iframe Hcr
    isplitl [Ha HM HF]
    · iapply hleft ((none : Option (w64 × TakeSt)).map Prod.fst) (fun i => by simp) (fun i h => by cases h) $$ HkJ Ha HM HF HEs HGr
    iunfold takeLeft
    iexact HT
  · ihave Hs := (BigSepM.bigSepM_lookup (Φ := fun (i : w64) (st : TakeSt) => takenSlot (hG := ⟨G, L⟩) sd img Rm i st)
      (GMap.lookup_singleton i st)) $$ HTs
    imod takenSlot_crash Q L L' D tt V' R J sd img Rm i st $$ HkJ Hsh HE Hcr Hs with ⟨%htc, Hcr, Hs⟩
    imodintro
    iexists M, E, some (i, st)
    iframe Hcr
    isplitl [Ha HM HF]
    · iapply hleft ((some (i, st)).map Prod.fst) (fun k => ?_) (fun k h => ?_) $$ HkJ Ha HM HF HEs HGr
      · show _ ↔ some i = some k
        by_cases hik : i = k
        · subst hik; simp
        · rw [GMap.lookup_singleton_ne st hik]
          simp [hik]
      · have h : some i = some k := h
        cases h; exact takeCrash_notDir htc
    iapply (show iprop(ghostMapAuth γt 1 ({[i := st]} : GMap w64 TakeSt) ∗ takenSlot (hG := ⟨G, L⟩) sd img Rm i st ∗
      ⌜takeCrash V' J i st⌝) ⊢ takeLeft (hG := ⟨G, L⟩) sd img Rm J V' γt (some (i, st)) from .rfl)
    iframe HT Hs
    ipureintro; exact htc

/-- **The opened directory crosses the crash into the raw form** (the second half): the contents (`dirLeft`), the one
file taken out either put back (`ko` with its kit `reviveG`: the crash lost the rename) or its removal fact given
(`outDone`), the weakenings, the crash rest and the new generation's claims pinned at its roots `Rn`. -/
theorem snapDir_crashFin (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (hV : V'.2 = []) (R Rn : Roots) (J : Ino) (sd : GoString) (γd : GName)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF) (M : GMap w64 Data) (E : GMap w64 Unit)
    (out : Option w64) (ko : Option (w64 × Data))
    (hD : ∀ x ∈ D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x))
    (hDt : ∀ x ∈ D, V'.now.entry J go!".touch" ≠ some (.file x)) :
    ⊢ dirLeft (hG := ⟨G, L⟩) R sd γd img Rm J V' M E out -∗ osSharedInv (L := L) R -∗
      (∀ S : w64 → Prop, □ (∀ i, ⌜S i⌝ → Rm i) -∗ □ (∀ i, ⌜S i⌝ → Rm' i)) -∗ outDone Rm' out ko -∗
      □ (∀ j Dt, img j Dt -∗ img' j Dt) -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      dirOwnRawR (hG := ⟨G, L'⟩) Rn sd J V' -∗
      ([∗list] i ∈ snap.allW64, slotR (hG := ⟨G, L'⟩) Rn sd J V' i) -∗
      reviveG (hG := ⟨G, L⟩) J V' img ko ={⊤}=∗
      ∃ (D' : List Ino) (M' : GMap w64 Data), ⌜(∀ i, M' !! i = keepMK V' J E M ko i) ∧
          ∀ j Dj, ko = some (j, Dj) → E !! j ≠ none⌝ ∗
        snapDirRawM (hG := ⟨G, L'⟩) Rn sd γd img' Rm' M' E ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D' ++ D) tt V' := by
  iintro Hl #Hsh HW #Hod #Himg Hcr Hown Hslots Hkit
  iunfold dirLeft at Hl
  icases Hl with ⟨%F, Ha, %hMF, HM, HF, %hp, #HEs, #HRm, #HkJ⟩
  obtain ⟨hgone, hout, hsafe⟩ := hp
  ihave #HE : shEq (hG := ⟨G, L⟩) Q L L' tt V' R (osSharedInv (L := L)) $$ []
  · iunfold shEq
    iintro !> %R0 %Dl #Hr Hcr
    iapply crashRest_roots Q L L' Dl tt V' R R0 ⊤ CoPset.subseteq_top $$ Hsh Hr Hcr
  imod dirOwnRawR_safe L' Rn J sd V' hV hsafe $$ Hown with Hdn
  imod bodyCrashMK Q L L' D tt V' hV R Rn J sd γd img img' Rm Rm' ko out hD hDt (osInv (L := L))
    (osSharedInv (L := L)) M E F hMF hgone hout $$ HkJ Hsh HE HW Hod Himg Hcr Ha HM HF HEs HRm Hslots Hkit
    with ⟨%D', %M', %F', %hM', Ht, Ha, %hMF', HM', HF', #HEs', #HRm', Hcr⟩
  imodintro
  iexists D', M'
  iframe Hcr
  isplitr; · ipureintro; exact hM'
  iunfold snapDirRawM
  iexists J, namesOf V' J (.except snap.snapDirNames), F'
  iframe Hdn Ht Ha HM' HF' HEs' HRm'
  ipureintro; exact hMF'

/-- ((a′), H7-d11 2026-12-09) **The snapshot map's authority out of a crashed generation's directory invariant whose
directory the crash lost**: the old invariant opened with one credit, closed on its crashed arm with the keep's token;
the body's images and removal facts refuted by `U` (the unborn mark), so its maps are empty and its authority is
`ghostMapAuth γd 1 ∅`; the files are dropped (their directory is gone). -/
theorem snapDirKeep_takeAuth (L : GooseLocalGS GF) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : SnapRel GF) (U : IProp GF) :
    ⊢ £ 1 -∗ snapDirKeep (hG := ⟨G, L⟩) sd γd img Rm -∗ crashed (hC := L.goose_crashGS) -∗
      □ (∀ i D, U -∗ img i D -∗ False) -∗ □ (∀ i, U -∗ Rm i -∗ False) -∗ U ={⊤}=∗
      ghostMapAuth γd 1 (∅ : GMap w64 Unit) ∗ U := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  iintro Hlc Hkeep #Hcrd #Hni #Hnr HU
  unfold snapDirKeep
  icases Hkeep with ⟨%γt, %γk, %γl, %γh, #Hinv, Htok⟩
  iinv Hinv with Hi Hclose
  imod (lc_fupd_elim_later (P := snapDirInvK (hG := ⟨G, L⟩) sd γd γt γk γl γh img Rm)) $$ Hlc Hi with Hi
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
  icases Hb with ⟨%M, %E, %F, %Gn, %T, Ha, -, %hMF, %hTG, -, HM, -, HTs, HGs, -⟩
  icases bigSepM_empty_of_refute M (fun i Dt => iprop(snapFileAt (hG := ⟨G, L⟩) sd E i Dt ∗ □ img i Dt)) U
      $$ [] HU HM with ⟨%hM, HU⟩
  · iintro !> %i %Dt HU ⟨-, #Hi⟩
    iapply Hni $$ HU Hi
  subst hM
  icases bigSepM_empty_of_refute T (fun i st => takenSlot (hG := ⟨G, L⟩) sd img Rm i st) U $$ [] HU HTs with ⟨%hT, HU⟩
  · iintro !> %i %st HU Hs
    ihave #Hi := takenSlot_img (hG := ⟨G, L⟩) sd img Rm i st $$ Hs
    iapply Hni $$ HU Hi
  icases bigSepM_empty_of_refute Gn (fun i (_ : Unit) => takenGone (hG := ⟨G, L⟩) sd Rm i) U $$ [] HU HGs with ⟨%hG, HU⟩
  · iintro !> %i %_ HU Hg
    iunfold takenGone at Hg
    icases Hg with ⟨-, #Hr⟩
    iapply Hnr $$ HU Hr
  subst hT hG
  have hE : E = ∅ := (GMap.lookup_empty_iff _).1 fun i => Classical.byContradiction fun h => by
    rcases (hTG i).2 ⟨h, GMap.lookup_empty i⟩ with h | h <;> exact h (GMap.lookup_empty i)
  subst hE
  imodintro
  iframe Ha HU

/-- **The raw directory as the snapshot directory's invariant** (what (2) boot from rest calls): with the new
generation's `osInv` and shared invariant at `R`, the invariant with its crash token (`snapDirKeep`) and the restart's
prefix handle (`snapDirPre`), pinned at the raw claim's history, as `snapDir_crash.law` gives them. (row 6b-2,
2026-12-19) The keep with the defragmentation names' crash reader (`snapDirKeepR`) and the prefix with its publication at
codex-1's `tmpCell` (`tmpGate_prepare`), as the law's. -/
theorem snapDirRaw_alloc (L' : GooseLocalGS GF) (R : Roots) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : SnapRel GF) (Em : CoPset) :
    ⊢ snapDirRaw (hG := ⟨G, L'⟩) R sd γd img Rm.rm -∗ osInv (L := L') -∗ osSharedInv (L := L') R ={Em}=∗
      snapDirKeepR (hG := ⟨G, L'⟩) sd γd img Rm ∗
        snapDirPre (hG := ⟨G, L'⟩) sd γd img Rm (etcd_dist.Skel.tmpCell L' sd) := by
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
  -- (row 6b-2) the defragmentation names' crash home, inactive, its reader for the keep, its publication for the prefix
  imod dghostVar_alloc (GF := GF) false with ⟨%γl', Hl'⟩
  imod (etcd_dist.Skel.tmpGate_prepare L' R sd J q qc γl' nec Em) $$ [Hosi Hsh Hp Hc Hl']
    with ⟨Hp, Hc, #Hacc, Hl', Hpub⟩
  · iframe Hosi Hsh Hp Hc Hl'
  ihave Hown : snap.snapDirOwnAt (hG := ⟨G, L'⟩) (snap.snapDBPath sd) J h $$ [Hp Hc Hn]
  · iunfold snap.snapDirOwnAt
    rw [onFs_some hfs]
    iexists sd, R, q.half, qc.half, n
    isplitr; · ipureintro; rfl
    isplitr; · iexact Hosi
    isplitr; · iexact Hsh
    iframe Hp Hc Hn Hlb
    ipureintro; exact ⟨hnd, hsh⟩
  iunfold bodyG at Hb
  icases Hb with ⟨%M, %E, %F, Ha, %hMF, HM, HF, #HEs, #HRm⟩
  iunfold restNames at HF
  icases HF with ⟨HF, %Gn, %hG, HG⟩
  ihave HM := BigSepM.bigSepM_impl (Ψ := fun i Dt =>
    fileOldG (hG := ⟨G, L'⟩) (osInv (L := L')) (osSharedInv (L := L')) sd img E i Dt) $$ HM []
  · iintro !> %i %Dt %_ Hf
    iapply fileOldG_wrap (hG := ⟨G, L'⟩) R sd img E i Dt $$ Hosi Hsh Hf
  ihave HF := BigSepM.bigSepM_impl (Ψ := fun i (_ : Unit) =>
    freeG (hG := ⟨G, L'⟩) (osInv (L := L')) (osSharedInv (L := L')) (snap.snapDBPath sd i)) $$ HF []
  · iintro !> %i %_ %_ Hf
    iapply freeG_wrap (hG := ⟨G, L'⟩) R (snap.snapDBPath sd i) $$ Hosi Hsh Hf
  -- the gone names, with their removal facts
  ihave HG := BigSepM.bigSepM_impl (Ψ := fun i (_ : Unit) => takenGone (hG := ⟨G, L'⟩) sd Rm i) $$ HG []
  · iintro !> %i %_ %hi Hg
    iapply (takenGone_goneG (hG := ⟨G, L'⟩) (ne := nec) sd Rm i).2
    isplitl
    · iapply goneG_wrap (hG := ⟨G, L'⟩) R sd i $$ Hosi Hsh Hg
    iintro !>
    have hi : Gn !! i = some _ := hi
    iapply HRm $$ %i %((hG i).1 (by rw [hi]; simp))
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := TakeSt) with ⟨%γt, HT⟩
  ihave HM := (BigSepM.bigSepM_mono_of_forall (Ψ := fun i Dt =>
    iprop(snapFileAt (hG := ⟨G, L'⟩) sd E i Dt ∗ □ img i Dt))
    (fun {i Dt} => by rw [hfileN])) $$ HM
  ihave HF := (BigSepM.bigSepM_mono_of_forall (Ψ := fun i (_ : Unit) =>
    fileFreeDur (hG := ⟨G, L'⟩) (snap.snapDBPath sd i)) (fun {i _} => by rw [hfreeN])) $$ HF
  imod token_alloc (GF := GF) with ⟨%γk', Htok'⟩
  imod ghostVar_alloc (GF := GF) (some (J, h) : SnapPinSt) with ⟨%γh', Hh'⟩
  icases (ghostVar_split_half γh' 1 _).1 $$ Hh' with ⟨Hh1, Hh2⟩
  imod (inv_alloc (snapDirNh γh') Em (snapDirInvK (hG := ⟨G, L'⟩) sd γd γt γk' γl' γh' img Rm)) $$ [Hown Hh1 Ha HM HF HG HT]
    with #Hinv'
  · inext
    iunfold snapDirInvK
    isplitl [Hown Hh1]
    · iexists J, h
      ileft
      iframe Hown Hh1
    ileft
    iunfold snapDirBody
    iexists M, E, F, Gn, (∅ : GMap w64 TakeSt)
    iframe Ha HT HM HF HG HEs
    isplitr
    · ipureintro; exact hMF
    isplitr
    · ipureintro; intro i; rw [← hG i]
      exact ⟨fun h => h.resolve_left (fun h => h (GMap.lookup_empty i)), .inr⟩
    isplitr
    · ipureintro; intro i h; exact absurd (GMap.lookup_empty i) h
    iapply BigSepM.bigSepM_empty.2; iempintro
  imodintro
  isplitl [Htok']
  · unfold snapDirKeepR
    iexists γt, γk', γl', γh'
    iframe Hinv' Htok'
    iintro !> Ho
    iunfold snapDirOpen at Ho
    iapply Hacc $$ Ho
  iunfold snapDirPre
  iexists γt, γk', γl', γh', J, h
  iframe Hinv' Hh2 Hl' Htouch
  iapply etcd_dist.Skel.snapDirPublish_tmp L' nec sd J γl' $$ Hpub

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

/-! ### The crash law -/

section lawp
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The snapshot directory's crash law** (`snapDir_crash.law`): the running generation's directory opened
(`snapDir_crashOpen`), the slot of a taken file given up for the removal fact (its hold), crossed into the raw form
(`snapDir_crashFin`), and the raw form put into the new generation's invariant (`snapDirRaw_alloc`). -/
theorem snapDir_crash_law_holds : snapDir_crash.law (GF := GF) := by
  intro L L' c c' Q tt V' D R J sd γd γt img img' Rm Rm' hfs hfs' hV hJ hD hDt
  obtain ⟨S, ok, has, ne⟩ := c
  obtain ⟨S', ok', has', ne'⟩ := c'
  have hS : S' = S := has'.sem_eq.symm.trans has.sem_eq
  subst S'
  have hok : ok' = ok := Subsingleton.elim _ _
  have hhas : has' = has := Subsingleton.elim _ _
  subst ok' has'
  letI := S; letI := ok; letI := has; letI := ne
  have hslot : ∀ i, snapSlot (hG := ⟨G, atC L'⟩) sd J V' i = snapSlotF (hG := ⟨G, atC L'⟩) sd J V' i := by
    intro i; unfold snapSlot; rw [onFs_some hfs']
  have hkept : snapDirKept (hG := ⟨G, atC L⟩) R V' sd = snapDirKeptF (hG := ⟨G, atC L⟩) R V' sd := by
    unfold snapDirKept; rw [onFs_some hfs]
  rw [hkept]
  simp only [hslot]
  iintro Hlc Hkeep #Hcrd #Hrm Hhold #Himg #Hk ⟨#Hsh, Hcr⟩ Hown Hslots
  -- the new generation's claims, pinned at its roots
  irevert Hown
  unfold snap.snapDirOwnRaw
  rw [onFs_some hfs']
  iintro ⟨%R1, %q1, %qc1, #Hosi1, #Hsh1, Hp1, Hc1, Hn1⟩
  imod osSharedInv_roots (L := atC L') R1 ⊤ CoPset.subseteq_top $$ Hsh1 with #Hr1
  ihave Hslots : iprop(|={⊤}=> [∗list] i ∈ snap.allW64, slotR (hG := ⟨G, atC L'⟩) R1 sd J V' i) $$ [Hslots]
  · iapply BigSepL2.bigSepL_fupd
    iapply BigSepL.bigSepL_impl $$ Hslots
    iintro !> %k %i %_ Hs
    iunfold snapSlotF at Hs
    icases Hs with ⟨%R2, %dq, %qc, -, #Hsh2, Hp, Hc, Hn, %hfits⟩
    imod osSharedInv_roots (L := atC L') R2 ⊤ CoPset.subseteq_top $$ Hsh2 with #Hr2
    ihave %hR := osRoots_agree (L := atC L') R2 R1 $$ Hr2 Hr1
    subst R2
    imodintro
    iunfold slotR
    iexists dq, qc
    iframe Hp Hc Hn
    ipureintro; exact hfits
  imod Hslots with Hslots
  -- the old generation's directory opened
  ihave HK := kept_readPath (atC L) R V' sd (⊤ \ ↑snapDirN) $$ Hk
  imod snapDir_crashOpen (atC L) (atC L') D tt V' R J sd γd γt img Rm hJ (Q := Q)
    $$ Hlc Hkeep Hcrd HK Hsh Hcr with ⟨%M, %E, %o, Hl, Hto, Hcr⟩
  -- a taken file's slot gives the new removal fact
  ihave Hod : iprop(|={⊤}=> outDone Rm'.rm (o.map Prod.fst) none) $$ [Hto Hhold]
  · rcases o with _ | ⟨i, st⟩
    · imodintro; iunfold outDone; ileft; ipureintro; rfl
    iunfold takeLeft at Hto
    icases Hto with ⟨-, Hs, -⟩
    ihave Hh := takenSlot_hold (hG := ⟨G, atC L⟩) sd img Rm i st $$ Hs
    imod Hhold $$ %i Hh with #Hr
    imodintro
    iunfold outDone
    iright
    isplitr; · ipureintro; rfl
    iintro !> %k %hk
    simp only [Option.map_some, Option.some.injEq] at hk
    subst hk
    iexact Hr
  imod Hod with Hod
  imod snapDir_crashFin Q (atC L) (atC L') D tt V' hV R R1 J sd γd img img' Rm.rm Rm'.rm M E (o.map Prod.fst) none hD hDt
    $$ Hl Hsh [] Hod Himg Hcr [Hp1 Hc1 Hn1] Hslots [] with ⟨%D', %M', -, Hraw, Hcr⟩
  · iintro %S #Hr
    iintro !> %i %hi
    iapply Hrm
    iapply Hr $$ %i %hi
  · iunfold dirOwnRawR
    iexists q1, qc1
    iframe Hp1 Hc1 Hn1
  · iunfold reviveG; iempintro
  ihave Hraw := (snapDirRaw_iff_M (hG := ⟨G, atC L'⟩) R1 sd γd img' Rm'.rm).2 $$ [Hraw]
  · iexists M', E; iexact Hraw
  imod snapDirRaw_alloc (atC L') R1 sd γd img' Rm' ⊤ $$ Hraw Hosi1 Hsh1 with ⟨Hk', Hpre⟩
  imodintro
  iexists D'
  iframe Hk' Hpre Hcr

end lawp

end snapCrash
end EtcdGrove
end Perennial
