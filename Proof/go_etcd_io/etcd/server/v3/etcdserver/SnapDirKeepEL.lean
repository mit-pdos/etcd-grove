/- Lean-first (no Rocq counterpart).

**Full live snapshot directory invariant `snapDirKeepEL` / `snapDirInvHEL` / `snapDirInvBEL` / `snapDirPreEL`
over `snapDirBodyEL` with REAL `storage.snapHeld` / `storage.snapHeldQ` takes and D63/D64/D80 operations**
(I-S, I-B, D63, D64, D80; v6/v6.1 snapshot track, #92 7659949689, 7660073931).

Side module (0 existing specs edited, 0 TCB rows moved):
1. **Handle family at parity with `api/rafthttp/Net.lean` (`snapDirInvKEL`, `snapDirKeepEL`,
   `snapDirInvHEL`, `snapDirInvBEL`, `snapDirPreEL`)**:
   - Holds `snap.snapDirOwnAt (snap.snapDBPath sd) J h` with the restart-prefix pin (`snapDirOpen γl`),
     plus either `snapDirBodyEL osInv osSharedInv sd γd γlink img Rm` or `crashed ∗ token γk`.
   - `snapDirKeepEL_alloc` / `snapDirPreEL_open` / `snapDirInvHEL_bare` / `snapDirKeepEL_handle`.
2. **D64 `SaveDBFrom` & `ReleaseSnapDBs` live transitions on `snapDirBodyEL`**:
   - `snapDirBodyEL_link_fresh`: fresh `os.Link`, inserts `k` into `Lset`, mints persistent `snapLinked γlink k`.
   - `snapDirBodyEL_link_eexist`: `EEXIST`, inserts `k` into `Lset`, mints persistent `snapLinked γlink k` AND extracts
     D80 `∃ D_win, □ img k D_win`.
   - `snapDirBodyEL_unlink`: D64 `ReleaseSnapDBs` unlink preserving `Lset` and pending-absence crash soundness.
3. **D63 `OpenSnapshotBackend` take / put-back / drop + REAL `storage.snapHeld` / `storage.snapHeldQ`**:
   - `snapDirBodyEL_take` / `snapDirBodyEL_putBack` / `snapDirBodyEL_drop_taken`: body-level take (recovering
     exact `backend.durNamed x` via `snapEntrySCard`), rollback on error, and post-rename drop.
   - `snapDirE_takeQ_mask` / `snapDirE_takeQ` / `snapDirE_take`: drop-in counterparts to
     `Net.snapDir_takeQ_mask` / `Net.snapDir_takeQ` / `Net.snapDir_take`, automatically running `Fs.osNames_histCoh`
     and producing the REAL `storage.snapHeld (snap.snapDBPath sd k) D R' ∗ □ img k D`.
   - `snapDirE_take_lend`: composes `snapDirE_takeQ_mask` with `storage.snapHeld_lend`, producing code's REAL
     `storage.snapHeldQ ... (1 : Qp).half js (fun i' => ⌜i' = x⌝) R'` and the store's half claim +
     `fileHoldsMDurS x D` + `nameCrash h js (snapDBName k) (durNamed x)` ready for `storage.OpenSnapshotBackend.spec`.
4. **Uniform crash law (`snapDirKeepEL_crash`)**:
   - Crashes `snapDirKeepEL` at `L` into settled at-rest `snapDirBodyE iprop(emp) (rootsIs R)` at `L'`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirKeepEOps
public import Proof.go_etcd_io.etcd.server.v3.storage.SnapHeld
public import GooseLang.Ext.Fs.TreeSharedCoh

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace snapEntry

open Iris Iris.BI Iris.ProofMode Fs backend snapCrash

/-! ### Part 1: Full `Net.lean`-par live invariant family (`snapDirKeepEL`, `snapDirInvHEL`, `snapDirInvBEL`, `snapDirPreEL`) -/

section handles
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- **Full live snapshot directory invariant body over `snapDirBodyEL`** (I-S, I-B):
holds `snap.snapDirOwnAt` with the restart-prefix pin (`snapDirOpen γl`), plus either the live
uniform `snapDirBodyEL osInv osSharedInv sd γd γlink img Rm` or `crashed ∗ token γk`. -/
def snapDirInvKEL (sd : GoString) (γd γlink γk γl γh : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) : IProp GF :=
  iprop((∃ (J : Ino) (h : NamesH), snap.snapDirOwnAt (snap.snapDBPath sd) J h ∗
      (ghostVar γh (1 : Qp).half (J, h) ∨ snapDirOpen γl)) ∗
    (snapDirBodyEL osInv osSharedInv sd γd γlink img Rm ∨
      crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token γk))

/-- **Crash-side handle of the live snapshot directory (`snapDirKeepEL`)** (I-S, I-B). -/
def snapDirKeepEL (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) : IProp GF :=
  iprop(∃ γlink γk γl γh : GName, inv snapDirN (snapDirInvKEL sd γd γlink γk γl γh img Rm) ∗ token γk)

/-- **Persistent open caller handle (`snapDirInvHEL`)** (I-S, I-B): drop-in counterpart to `Net.snapDirInvH`
for `SaveDBFrom`, `snapshotHandler.ServeHTTP`, `ReleaseSnapDBs`, `storage.Release`, and `OpenSnapshotBackend`. -/
def snapDirInvHEL (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) : IProp GF :=
  iprop(∃ γlink γk γl γh : GName,
    inv snapDirN (snapDirInvKEL sd γd γlink γk γl γh img Rm) ∗ snapDirOpen γl)

instance snapDirInvHEL_persistent (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) :
    Persistent (snapDirInvHEL (GF := GF) sd γd img Rm) := by
  unfold snapDirInvHEL; infer_instance

/-- **Persistent bare handle (`snapDirInvBEL`)** (I-S, I-B): drop-in counterpart to `Net.snapDirInvB`
(valid both before and after a restart's prefix opens the directory). -/
def snapDirInvBEL (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) : IProp GF :=
  iprop(∃ γlink γk γl γh : GName, inv snapDirN (snapDirInvKEL sd γd γlink γk γl γh img Rm))

instance snapDirInvBEL_persistent (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) :
    Persistent (snapDirInvBEL (GF := GF) sd γd img Rm) := by
  unfold snapDirInvBEL; infer_instance

/-- **Exclusive restart-prefix pinned handle (`snapDirPreEL`)** (I-S, I-B): drop-in counterpart to `Net.snapDirPre`. -/
def snapDirPreEL (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) : IProp GF :=
  iprop(∃ (γlink γk γl γh : GName) (J : Ino) (h : NamesH),
    inv snapDirN (snapDirInvKEL sd γd γlink γk γl γh img Rm) ∗
    ghostVar γh (1 : Qp).half (J, h) ∗ dghostVar γl (DFrac.own 1) () ∗ snapTouchOwn h)

theorem snapDirKeepEL_handle (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) :
    snapDirKeepEL (GF := GF) sd γd img Rm ⊢ snapDirInvBEL sd γd img Rm ∗ snapDirKeepEL sd γd img Rm := by
  unfold snapDirKeepEL snapDirInvBEL
  iintro ⟨%γlink, %γk, %γl, %γh, #Hi, Ht⟩
  isplitr
  · iexists γlink, γk, γl, γh; iexact Hi
  · iexists γlink, γk, γl, γh; iframe Hi Ht

theorem snapDirInvHEL_bare (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) :
    snapDirInvHEL (GF := GF) sd γd img Rm ⊢ snapDirInvBEL sd γd img Rm := by
  unfold snapDirInvHEL snapDirInvBEL
  iintro ⟨%γlink, %γk, %γl, %γh, #Hi, -⟩
  iexists γlink, γk, γl, γh; iexact Hi

/-- **Open a restart-prefix pinned handle into the persistent open handle (`snapDirPreEL_open`)** (I-S). -/
theorem snapDirPreEL_open (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E : CoPset) (hE : (↑snapDirN : CoPset) ⊆ E) :
    snapDirPreEL (GF := GF) sd γd img Rm ⊢ |={E}=> snapDirInvHEL sd γd img Rm := by
  unfold snapDirPreEL snapDirInvHEL
  iintro ⟨%γlink, %γk, %γl, %γh, %J, %h, #Hi, -, Hl, -⟩
  imod dghostVar_persist γl 1 () $$ Hl with #Hop
  imod inv_acc hE $$ Hi with ⟨Hk, Hclose⟩
  imod Hclose $$ [Hk] with -
  · inext
    iunfold snapDirInvKEL at Hk
    iunfold snapDirInvKEL
    icases Hk with ⟨⟨%J', %h', Ho, -⟩, Hb⟩
    iframe Hb
    iexists J', h'
    iframe Ho
    iright; iunfold snapDirOpen; iexact Hop
  imodintro
  iexists γlink, γk, γl, γh
  iframe Hi
  iunfold snapDirOpen; iexact Hop

/-- **Allocate `snapDirKeepEL ∗ snapDirInvHEL` from `snap.snapDirOwn` and `snapDirBodyE`** (I-S). -/
theorem snapDirKeepEL_alloc (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E : CoPset) :
    ⊢ snap.snapDirOwn (snap.snapDBPath sd) -∗
      snapDirBodyE osInv osSharedInv sd γd img Rm ={E}=∗
      snapDirKeepEL sd γd img Rm ∗ snapDirInvHEL sd γd img Rm := by
  iintro Ho Hb
  iunfold snap.snapDirOwn at Ho
  icases Ho with ⟨%J, %h, Ho⟩
  imod snapDirBodyEL_alloc osInv osSharedInv sd γd img Rm $$ Hb with ⟨%γlink, HbL⟩
  imod token_alloc (GF := GF) with ⟨%γk, Htk⟩
  imod dghostVar_alloc (GF := GF) () with ⟨%γl, Hl⟩
  imod dghostVar_persist γl 1 () $$ Hl with #Hop
  imod ghostVar_alloc (GF := GF) ((J, h) : Ino × NamesH) with ⟨%γh, -⟩
  imod (inv_alloc snapDirN E (snapDirInvKEL sd γd γlink γk γl γh img Rm)) $$ [Ho HbL] with #Hi
  · inext
    iunfold snapDirInvKEL
    isplitl [Ho]
    · iexists J, h; iframe Ho; iright; iunfold snapDirOpen; iexact Hop
    · ileft; iexact HbL
  imodintro
  isplitl [Htk]
  · iunfold snapDirKeepEL; iexists γlink, γk, γl, γh; iframe Hi Htk
  · iunfold snapDirInvHEL; iexists γlink, γk, γl, γh; iframe Hi; iunfold snapDirOpen; iexact Hop

end handles

/-! ### Part 2: D64 (`SaveDBFrom` link/EEXIST, `ReleaseSnapDBs` unlink) on `snapDirBodyEL` -/

section bodyELOps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- Insert `k ↦ ()` into `Lset` (idempotently) and mint persistent `snapLinked γlink k`. -/
private theorem lset_ensure_linked (γlink : GName) (Lset : GMap w64 Unit) (k : w64) :
    ghostMapAuth (GF := GF) γlink 1 Lset ∗
      □ (∀ k' : w64, ⌜Lset !! k' ≠ none⌝ → snapLinked γlink k') ⊢ |==>
      ∃ Lset' : GMap w64 Unit,
        ⌜Lset' = Lset ∨ (Lset !! k = none ∧ Lset' = Lset.insert k ())⌝ ∗
        ⌜Lset' !! k = some ()⌝ ∗
        ghostMapAuth γlink 1 Lset' ∗
        □ (∀ k' : w64, ⌜Lset' !! k' ≠ none⌝ → snapLinked γlink k') ∗
        snapLinked γlink k := by
  iintro ⟨HL, #HLwit⟩
  cases hL : Lset !! k with
  | none =>
    imod ghost_map_insert_persist (GF := GF) (γ := γlink) k () hL $$ HL with ⟨HL', #Hlk⟩
    imodintro
    iexists Lset.insert k ()
    iframe HL'
    isplitr; · ipureintro; exact .inr ⟨rfl, rfl⟩
    isplitr; · ipureintro; rw [GMap.lookup_insert]
    isplitr
    · iintro !> %k' %hk'
      by_cases ek : k = k'
      · subst ek; iunfold snapLinked; iexact Hlk
      · have h1 : Lset !! k' ≠ none := by
          have hk'' : (Lset.insert k ()).lookup k' ≠ none := hk'
          rw [GMap.lookup_insert_eq_iff, ite_eq_right ek] at hk''; exact hk''
        iapply HLwit $$ %k' %h1
    · iunfold snapLinked; iexact Hlk
  | some u =>
    cases u
    have hkne : Lset !! k ≠ none := by rw [hL]; simp
    ihave #Hlk := HLwit $$ %k %hkne
    imodintro
    iexists Lset
    iframe HL HLwit Hlk
    ipureintro; exact ⟨.inl rfl, hL⟩

/-- **D64 `SaveDBFrom` fresh-link step on `snapDirBodyEL`** (I-S, D64):
inserts `k` into `Lset`, mints persistent `snapLinked γlink k` for Step 2 `fsyncDir(sd)`,
and installs `snapEntryLinked` at `k`. -/
theorem snapDirBodyEL_link_fresh (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd γlink : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E U Lset : GMap w64 Unit) (k : w64)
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
      ghostMapAuth γlink 1 Lset -∗
      ([∗map] k' ↦ _x ∈ U.delete k,
        if (Lset !! k').isSome then snapEntryLinked Oi Sh sd img Rm E k'
        else snapEntryInv Oi Sh sd img Rm E k') -∗
      □ (∀ k' : w64, ⌜E !! k' ≠ none⌝ → snapSaved γd k') -∗
      □ (∀ k' : w64, ⌜Lset !! k' ≠ none⌝ → snapLinked γlink k') -∗
      □ (∀ k' : w64, ⌜U !! k' = none⌝ → ⌜E !! k' ≠ none⌝ ∗ Rm k') -∗
      Oi -∗ Sh R -∗ osPathS R sd dq j -∗ osCallPerm (callKey R sd) qc -∗
      osNames j (.only [snap.snapDBName k]) (DFrac.own 1) h' -∗
      ([∗map] x ↦ D ∈ S, fileHoldsMDurS x D ∗ □ img k D) -∗
      fileHoldsMDurS x_new D_new -∗ □ img k D_new -∗
      nameCrash h j (snap.snapDBName k) (entryCrashOk E k S allowAbsent) -∗
      □ (⌜allowAbsent = true⌝ → Rm k) ==∗
      snapDirBodyEL Oi Sh sd γd γlink img Rm ∗ snapLinked γlink k := by
  iintro Ha HL HUrest #HE #HLwit #Hout HOi HSh Hp Hc Hn' HS Hfx #Himg #Hnc #Hrm
  icases snapEntryInv_link Oi Sh sd img Rm E k h h' j x_new D_new S allowAbsent hcur' hfresh hstep
    $$ HS Hfx Himg Hnc with ⟨HS', #Hnc', %hcurS⟩
  imod lset_ensure_linked γlink Lset k $$ [HL] with ⟨%Lset', %hL', %hLk', HL', #HLwit', #Hlnk⟩
  · iframe HL HLwit
  imodintro
  iframe Hlnk
  iunfold snapDirBodyEL
  iexists E, U, Lset'
  iframe Ha HL' HE HLwit' Hout
  iapply (BigSepM.bigSepM_delete (Φ := fun k' _ =>
      if (Lset' !! k').isSome then snapEntryLinked Oi Sh sd img Rm E k'
      else snapEntryInv Oi Sh sd img Rm E k') hUk).2
  isplitl [HOi HSh Hp Hc Hn' HS']
  · rw [hLk']; simp only [Option.isSome_some, ↓reduceIte]
    iunfold snapEntryLinked
    iexists R, dq, j, qc, h', (S.insert x_new D_new), allowAbsent
    iframe HOi HSh Hp Hc Hn' HS' Hnc' Hrm
    ipureintro
    refine ⟨⟨hfits, snapEntrySCard_link hcard hfree x_new D_new⟩, hcurS, fun hn => by rw [hcur'] at hn; cases hn⟩
  · rcases hL' with rfl | ⟨-, rfl⟩
    · iexact HUrest
    · iapply BigSepM.bigSepM_impl
        (Ψ := fun k' _ =>
          if ((Lset.insert k ()) !! k').isSome then snapEntryLinked Oi Sh sd img Rm E k'
          else snapEntryInv Oi Sh sd img Rm E k') $$ HUrest []
      iintro !> %k' %_ %hk' Hk'
      have hne : k ≠ k' := by
        intro heq; subst heq
        have hk'' : (U.delete k) !! k = some () := hk'
        rw [GMap.lookup_delete_eq] at hk''; cases hk''
      have hlu : (Lset.insert k ()) !! k' = Lset !! k' := by
        show (Lset.insert k ()).lookup k' = Lset.lookup k'
        rw [GMap.lookup_insert_eq_iff, ite_eq_right hne]
      rw [hlu]; iexact Hk'

/-- **D64 + D80 `SaveDBFrom` `EEXIST` step on `snapDirBodyEL`** (I-S, D64, D80):
when `os.Link` sees `EEXIST` (`h.cur !! snapDBName k = some (.file x_win)`), inserts `k` into `Lset`,
mints persistent `snapLinked γlink k` for Step 2 `fsyncDir(sd)`, AND extracts the **winning** file's
certificate `∃ D_win, □ img k D_win` directly from `S !! x_win`. -/
theorem snapDirBodyEL_link_eexist (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd γlink : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E U Lset : GMap w64 Unit) (k : w64)
    (R : Roots) (dq : DFrac) (j x_win : Ino) (qc : Qp) (h : NamesH) (S : GMap Ino Data)
    (allowAbsent : Bool)
    (hUk : U !! k = some ())
    (hfits : PathFits (snap.snapDBPath sd k))
    (hcard : snapEntrySCard S true allowAbsent)
    (hcur : h.cur !! snap.snapDBName k = some (.file x_win))
    (hSwin : S !! x_win ≠ none) :
    ⊢ ghostMapAuth γd 1 E -∗
      ghostMapAuth γlink 1 Lset -∗
      ([∗map] k' ↦ _x ∈ U.delete k,
        if (Lset !! k').isSome then snapEntryLinked Oi Sh sd img Rm E k'
        else snapEntryInv Oi Sh sd img Rm E k') -∗
      □ (∀ k' : w64, ⌜E !! k' ≠ none⌝ → snapSaved γd k') -∗
      □ (∀ k' : w64, ⌜Lset !! k' ≠ none⌝ → snapLinked γlink k') -∗
      □ (∀ k' : w64, ⌜U !! k' = none⌝ → ⌜E !! k' ≠ none⌝ ∗ Rm k') -∗
      Oi -∗ Sh R -∗ osPathS R sd dq j -∗ osCallPerm (callKey R sd) qc -∗
      osNames j (.only [snap.snapDBName k]) (DFrac.own 1) h -∗
      ([∗map] x ↦ D ∈ S, fileHoldsMDurS x D ∗ □ img k D) -∗
      nameCrash h j (snap.snapDBName k) (entryCrashOk E k S allowAbsent) -∗
      □ (⌜allowAbsent = true⌝ → Rm k) ==∗
      snapDirBodyEL Oi Sh sd γd γlink img Rm ∗ snapLinked γlink k ∗ (∃ D_win : Data, □ img k D_win) := by
  iintro Ha HL HUrest #HE #HLwit #Hout HOi HSh Hp Hc Hn HS #Hnc #Hrm
  cases hSx : S !! x_win with
  | none => exact absurd hSx hSwin
  | some D_win =>
    icases (BigSepM.bigSepM_lookup_acc (Φ := fun x D => iprop(fileHoldsMDurS x D ∗ □ img k D)) hSx) $$ HS
      with ⟨⟨Hfx, #Himg⟩, Hback⟩
    ihave HS := Hback $$ [Hfx]
    · iframe Hfx Himg
    imod lset_ensure_linked γlink Lset k $$ [HL] with ⟨%Lset', %hL', %hLk', HL', #HLwit', #Hlnk⟩
    · iframe HL HLwit
    imodintro
    isplitl [Ha HL' HUrest HOi HSh Hp Hc Hn HS]
    · iunfold snapDirBodyEL
      iexists E, U, Lset'
      iframe Ha HL' HE HLwit' Hout
      iapply (BigSepM.bigSepM_delete (Φ := fun k' _ =>
          if (Lset' !! k').isSome then snapEntryLinked Oi Sh sd img Rm E k'
          else snapEntryInv Oi Sh sd img Rm E k') hUk).2
      isplitl [HOi HSh Hp Hc Hn HS]
      · rw [hLk']; simp only [Option.isSome_some, ↓reduceIte]
        iunfold snapEntryLinked
        iexists R, dq, j, qc, h, S, allowAbsent
        iframe HOi HSh Hp Hc Hn HS Hnc Hrm
        ipureintro
        refine ⟨⟨hfits, hcard⟩, ?_, fun hn => by rw [hcur] at hn; cases hn⟩
        rw [hcur]; exact ⟨x_win, rfl, hSwin⟩
      · rcases hL' with rfl | ⟨-, rfl⟩
        · iexact HUrest
        · iapply BigSepM.bigSepM_impl
            (Ψ := fun k' _ =>
              if ((Lset.insert k ()) !! k').isSome then snapEntryLinked Oi Sh sd img Rm E k'
              else snapEntryInv Oi Sh sd img Rm E k') $$ HUrest []
          iintro !> %k' %_ %hk' Hk'
          have hne : k ≠ k' := by
            intro heq; subst heq
            have hk'' : (U.delete k) !! k = some () := hk'
            rw [GMap.lookup_delete_eq] at hk''; cases hk''
          have hlu : (Lset.insert k ()) !! k' = Lset !! k' := by
            show (Lset.insert k ()).lookup k' = Lset.lookup k'
            rw [GMap.lookup_insert_eq_iff, ite_eq_right hne]
          rw [hlu]; iexact Hk'
    · iframe Hlnk; iexists D_win; iexact Himg

/-- **D64 `ReleaseSnapDBs` atomic unlink step on `snapDirBodyEL`** (I-S, D64):
preserves `Lset` (and `snapEntryLinked` if `k ∈ Lset`) across the pending-absence window so a racing
`SaveDBFrom`'s `fsyncDir(sd)` still unconditionally mints `snapSaved γd k` without polluting crashes. -/
theorem snapDirBodyEL_unlink (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd γlink : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E U Lset : GMap w64 Unit) (k : w64)
    (R : Roots) (dq : DFrac) (j : Ino) (qc : Qp) (h h' : NamesH) (S : GMap Ino Data)
    (everLinked allowAbsent : Bool)
    (hUk : U !! k = some ())
    (hL : (Lset !! k).isSome → everLinked = true)
    (hfits : PathFits (snap.snapDBPath sd k))
    (hcard : snapEntrySCard S everLinked allowAbsent)
    (hcur' : h'.cur !! snap.snapDBName k = none)
    (hstep : ∀ P : Option Node → Prop, nameCrash (GF := GF) h j (snap.snapDBName k) P ⊢
      nameCrash h' j (snap.snapDBName k) (fun v => v = none ∨ P v)) :
    ⊢ ghostMapAuth γd 1 E -∗
      ghostMapAuth γlink 1 Lset -∗
      ([∗map] k' ↦ _x ∈ U.delete k,
        if (Lset !! k').isSome then snapEntryLinked Oi Sh sd img Rm E k'
        else snapEntryInv Oi Sh sd img Rm E k') -∗
      □ (∀ k' : w64, ⌜E !! k' ≠ none⌝ → snapSaved γd k') -∗
      □ (∀ k' : w64, ⌜Lset !! k' ≠ none⌝ → snapLinked γlink k') -∗
      □ (∀ k' : w64, ⌜U !! k' = none⌝ → ⌜E !! k' ≠ none⌝ ∗ Rm k') -∗
      □ Rm k -∗
      Oi -∗ Sh R -∗ osPathS R sd dq j -∗ osCallPerm (callKey R sd) qc -∗
      osNames j (.only [snap.snapDBName k]) (DFrac.own 1) h' -∗
      ([∗map] x ↦ D ∈ S, fileHoldsMDurS x D ∗ □ img k D) -∗
      nameCrash h j (snap.snapDBName k) (entryCrashOk E k S allowAbsent) -∗
      snapDirBodyEL Oi Sh sd γd γlink img Rm := by
  iintro Ha HL HUrest #HE #HLwit #Hout #Hrmk HOi HSh Hp Hc Hn' HS #Hnc
  icases snapEntryInv_unlink E k h h' j S allowAbsent Rm hcur' hstep $$ Hrmk Hnc with ⟨#Hnc', -, #Hrm'⟩
  iunfold snapDirBodyEL
  iexists E, U, Lset
  iframe Ha HL HE HLwit Hout
  iapply (BigSepM.bigSepM_delete (Φ := fun k' _ =>
      if (Lset !! k').isSome then snapEntryLinked Oi Sh sd img Rm E k'
      else snapEntryInv Oi Sh sd img Rm E k') hUk).2
  iframe HUrest
  cases hLk : Lset !! k with
  | some _ =>
    simp only [Option.isSome_some, ↓reduceIte]
    have hev : everLinked = true := hL (by rw [hLk]; rfl)
    subst hev
    iunfold snapEntryLinked
    iexists R, dq, j, qc, h', S, true
    iframe HOi HSh Hp Hc Hn' HS Hnc'
    isplitr; · ipureintro; exact ⟨hfits, snapEntrySCard_unlink hcard⟩
    isplitr; · ipureintro; rw [hcur']; trivial
    isplitr; · ipureintro; intro _; rfl
    · iintro !> %_; iexact Hrmk
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    iunfold snapEntryInv
    iexists R, dq, j, qc, h', S, everLinked, true
    iframe HOi HSh Hp Hc Hn' HS Hnc'
    isplitr; · ipureintro; exact ⟨hfits, snapEntrySCard_unlink hcard⟩
    isplitr; · ipureintro; rw [hcur']; trivial
    isplitr; · ipureintro; intro _; rfl
    · iintro !> %_; iexact Hrmk

end bodyELOps

/-! ### Part 3: D63 `OpenSnapshotBackend` take / put-back / drop + REAL `storage.snapHeld` / `storage.snapHeldQ` -/

section d63EL
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- **D63 body-level take on `snapDirBodyEL`** (I-S, D63):
given `snapSaved γd k` and `Rm k -∗ False`, extracts the unique live durable file `x` holding `D`
with exact `nameCrash h j (snapDBName k) (backend.durNamed x)` and `snapEntrySCard S true false`. -/
theorem snapDirBodyEL_take (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd γlink : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (k : w64)
    (hcohAll : ∀ (R : Roots) (j : Ino) (h : NamesH),
      Sh R -∗ osNames (GF := GF) j (.only [snap.snapDBName k]) (DFrac.own 1) h -∗
        Sh R ∗ osNames j (.only [snap.snapDBName k]) (DFrac.own 1) h ∗
        ⌜HistCoh h j (.only [snap.snapDBName k])⌝) :
    ⊢ snapDirBodyEL Oi Sh sd γd γlink img Rm -∗
      snapSaved γd k -∗ (Rm k -∗ False) -∗
      ∃ (E U Lset : GMap w64 Unit) (R : Roots) (dq : DFrac) (j x : Ino) (qc : Qp) (h : NamesH)
          (S : GMap Ino Data) (D : Data),
        ⌜E !! k ≠ none ∧ U !! k = some () ∧ PathFits (snap.snapDBPath sd k) ∧
          snapEntrySCard S true false ∧
          h.cur !! snap.snapDBName k = some (.file x) ∧ S !! x = some D⌝ ∗
        ghostMapAuth γd 1 E ∗
        ghostMapAuth γlink 1 Lset ∗
        ([∗map] k' ↦ _x ∈ U.delete k,
          if (Lset !! k').isSome then snapEntryLinked Oi Sh sd img Rm E k'
          else snapEntryInv Oi Sh sd img Rm E k') ∗
        □ (∀ k' : w64, ⌜E !! k' ≠ none⌝ → snapSaved γd k') ∗
        □ (∀ k' : w64, ⌜Lset !! k' ≠ none⌝ → snapLinked γlink k') ∗
        □ (∀ k' : w64, ⌜U !! k' = none⌝ → ⌜E !! k' ≠ none⌝ ∗ Rm k') ∗
        Oi ∗ Sh R ∗ osPathS R sd dq j ∗ osCallPerm (callKey R sd) qc ∗
        osNames j (.only [snap.snapDBName k]) (DFrac.own 1) h ∗
        fileHoldsMDurS x D ∗ □ img k D ∗
        ([∗map] x' ↦ D' ∈ S.delete x, fileHoldsMDurS x' D' ∗ □ img k D') ∗
        nameCrash h j (snap.snapDBName k) (entryCrashOk E k S false) ∗
        nameCrash h j (snap.snapDBName k) (backend.durNamed x) := by
  iintro Hb #Hsav HnoRm
  iunfold snapDirBodyEL at Hb
  icases Hb with ⟨%E, %U, %Lset, Ha, HL, HU, #HE, #HLwit, #Hout⟩
  iunfold snapSaved at Hsav
  ihave %hEk := ghost_map_lookup $$ Ha Hsav
  have hEkNe : E !! k ≠ none := by rw [hEk]; simp
  cases hUk : U !! k with
  | none =>
    icases Hout $$ %k %hUk with ⟨-, Hrmk⟩
    iexfalso; iapply HnoRm $$ Hrmk
  | some u =>
    cases u
    icases (BigSepM.bigSepM_delete (Φ := fun k' _ =>
        if (Lset !! k').isSome then snapEntryLinked Oi Sh sd img Rm E k'
        else snapEntryInv Oi Sh sd img Rm E k') hUk).1 $$ HU with ⟨Hent0, HUrest⟩
    ihave Hent : snapEntryInv Oi Sh sd img Rm E k $$ [Hent0]
    · cases hLk : Lset !! k with
      | none => simp only [hLk, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at *; iexact Hent0
      | some _ =>
        isimp only [hLk, Option.isSome_some, ↓reduceIte] at Hent0
        iapply snapEntryLinked_to_inv $$ Hent0
    iunfold snapEntryInv at Hent
    icases Hent with ⟨%R, %dq, %j, %qc, %h, %S, %ev, %aa, ⟨%hfits, %hcard⟩, HOi, HSh, Hp, Hc, Hn, HS, %hcur, #Hnc, %hel, #Hrm⟩
    cases aa with
    | true =>
      ihave Hrmk := Hrm $$ %rfl
      iexfalso; iapply HnoRm $$ Hrmk
    | false =>
      icases hcohAll R j h $$ HSh Hn with ⟨HSh, Hn, %hcoh⟩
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
          iexists E, U, Lset, R, dq, j, x, qc, h, S, D
          iframe Ha HL HUrest HE HLwit Hout HOi HSh Hp Hc Hn Hfx Himg HSrest Hnc Hdur
          ipureintro
          exact ⟨hEkNe, hUk, hfits, hcard, hc, hSx⟩

/-- **D63 body-level put-back on `snapDirBodyEL`** (I-S, D63):
returns an untouched taken entry (from `snapDirBodyEL_take`) back into `snapDirBodyEL` on `os.Rename` error. -/
theorem snapDirBodyEL_putBack (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd γlink : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E U Lset : GMap w64 Unit) (k : w64)
    (R : Roots) (dq : DFrac) (j x : Ino) (qc : Qp) (h : NamesH) (S : GMap Ino Data) (D : Data)
    (hUk : U !! k = some ())
    (hfits : PathFits (snap.snapDBPath sd k))
    (hcard : snapEntrySCard S true false)
    (hcur : h.cur !! snap.snapDBName k = some (.file x))
    (hSx : S !! x = some D) :
    ⊢ ghostMapAuth γd 1 E -∗
      ghostMapAuth γlink 1 Lset -∗
      ([∗map] k' ↦ _x ∈ U.delete k,
        if (Lset !! k').isSome then snapEntryLinked Oi Sh sd img Rm E k'
        else snapEntryInv Oi Sh sd img Rm E k') -∗
      □ (∀ k' : w64, ⌜E !! k' ≠ none⌝ → snapSaved γd k') -∗
      □ (∀ k' : w64, ⌜Lset !! k' ≠ none⌝ → snapLinked γlink k') -∗
      □ (∀ k' : w64, ⌜U !! k' = none⌝ → ⌜E !! k' ≠ none⌝ ∗ Rm k') -∗
      Oi -∗ Sh R -∗ osPathS R sd dq j -∗ osCallPerm (callKey R sd) qc -∗
      osNames j (.only [snap.snapDBName k]) (DFrac.own 1) h -∗
      fileHoldsMDurS x D -∗ □ img k D -∗
      ([∗map] x' ↦ D' ∈ S.delete x, fileHoldsMDurS x' D' ∗ □ img k D') -∗
      nameCrash h j (snap.snapDBName k) (entryCrashOk E k S false) -∗
      snapDirBodyEL Oi Sh sd γd γlink img Rm := by
  iintro Ha HL HUrest #HE #HLwit #Hout HOi HSh Hp Hc Hn Hfx #Himg HSrest #Hnc
  ihave HS : ([∗map] x' ↦ D' ∈ S, fileHoldsMDurS x' D' ∗ □ img k D') $$ [Hfx HSrest]
  · iapply (BigSepM.bigSepM_delete (Φ := fun x' D' => iprop(fileHoldsMDurS x' D' ∗ □ img k D')) hSx).2
    iframe Hfx Himg HSrest
  ihave Hlnk : snapEntryLinked Oi Sh sd img Rm E k $$ [HOi HSh Hp Hc Hn HS]
  · iunfold snapEntryLinked
    iexists R, dq, j, qc, h, S, false
    iframe HOi HSh Hp Hc Hn HS Hnc
    isplitr; · ipureintro; exact ⟨hfits, hcard⟩
    isplitr
    · ipureintro; rw [hcur]; exact ⟨x, rfl, by rw [hSx]; simp⟩
    isplitr
    · ipureintro; intro hnone; rw [hcur] at hnone; cases hnone
    · iintro !> %hbad; cases hbad
  iunfold snapDirBodyEL
  iexists E, U, Lset
  iframe Ha HL HE HLwit Hout
  iapply (BigSepM.bigSepM_delete (Φ := fun k' _ =>
      if (Lset !! k').isSome then snapEntryLinked Oi Sh sd img Rm E k'
      else snapEntryInv Oi Sh sd img Rm E k') hUk).2
  iframe HUrest
  cases hLk : Lset !! k with
  | some _ => simp only [Option.isSome_some, ↓reduceIte]; iexact Hlnk
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    iapply snapEntryLinked_to_inv $$ Hlnk

/-- **D63 body-level drop on `snapDirBodyEL`** (I-S, D63):
drops `k` permanently from `U` in `snapDirBodyEL` given `E !! k ≠ none` and `□ Rm k`. -/
theorem snapDirBodyEL_drop_taken (Oi : IProp GF) (Sh : Roots → IProp GF) (sd : GoString) (γd γlink : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) (E U Lset : GMap w64 Unit) (k : w64)
    (hEk : E !! k ≠ none) :
    ⊢ ghostMapAuth γd 1 E -∗
      ghostMapAuth γlink 1 Lset -∗
      ([∗map] k' ↦ _x ∈ U.delete k,
        if (Lset !! k').isSome then snapEntryLinked Oi Sh sd img Rm E k'
        else snapEntryInv Oi Sh sd img Rm E k') -∗
      □ (∀ k' : w64, ⌜E !! k' ≠ none⌝ → snapSaved γd k') -∗
      □ (∀ k' : w64, ⌜Lset !! k' ≠ none⌝ → snapLinked γlink k') -∗
      □ (∀ k' : w64, ⌜U !! k' = none⌝ → ⌜E !! k' ≠ none⌝ ∗ Rm k') -∗
      □ Rm k -∗
      snapDirBodyEL Oi Sh sd γd γlink img Rm := by
  iintro Ha HL HUrest #HE #HLwit #Hout #Hrmk
  iunfold snapDirBodyEL
  iexists E, U.delete k, Lset
  iframe Ha HL HUrest HE HLwit
  iintro !> %k' %hdel
  by_cases heq : k' = k
  · subst heq; iframe Hrmk; ipureintro; exact hEk
  · have hUk' : U !! k' = none := by
      have hne : k ≠ k' := fun h => heq h.symm
      rwa [GMap.lookup_delete_ne U hne] at hdel
    iapply Hout $$ %k' %hUk'

/-- **REAL `storage.snapHeld` take from `snapDirInvBEL` at any mask containing `snapDirN` and `osShN`**
(I-S, D63; exact drop-in counterpart to `Net.snapDir_takeQ_mask`):
automatically checks `Fs.osNames_histCoh`, extracts exact `backend.durNamed x` via `snapEntrySCard`,
constructs `backend.fileAtDurS (snap.snapDBPath sd k) D`, and seals **`storage.snapHeld`** via
`storage.snapHeld_intro` (0 TCB moves, ready for `storage.OpenSnapshotBackend.spec`!). -/
theorem snapDirE_takeQ_mask [nec : FsNoErrAll] (E : CoPset)
    (hE : (↑snapDirN : CoPset) ⊆ E) (hSh : (↑osShN : CoPset) ⊆ E \ ↑snapDirN)
    (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF)
    (k : w64) (R R' : IProp GF) (Q : Data → IProp GF) :
    ⊢ £ 1 -∗ snapDirInvBEL sd γd img Rm -∗ snapSaved γd k -∗ R -∗
      (R -∗ Rm k -∗ False) -∗ (∀ D : Data, R -∗ □ img k D ==∗ R' ∗ Q D ∗ □ Rm k) -∗
      |NC={E}=> ∃ D : Data, Q D ∗ storage.snapHeld (snap.snapDBPath sd k) D R' ∗ □ img k D := by
  iintro Hlc #Hh #Hsv HR Hno Hup Hnc
  iunfold snapDirInvBEL at Hh
  icases Hh with ⟨%γlink, %γk, %γl, %γh, #Hinv⟩
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod (lc_fupd_elim_later (P := snapDirInvKEL sd γd γlink γk γl γh img Rm)) $$ Hlc Hi with Hi
  iunfold snapDirInvKEL at Hi
  icases Hi with ⟨Hdi, Hb⟩
  icases Hb with (Hb | ⟨Hc, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hc
  iunfold snapDirBodyEL at Hb
  icases Hb with ⟨%Es, %U, %Lset, Ha, HL, HU, #HEs, #HLwit, #Hout⟩
  iunfold snapSaved at Hsv
  ihave %hEk := ghost_map_lookup $$ Ha Hsv
  have hEkNe : Es !! k ≠ none := by rw [hEk]; simp
  cases hUk : U !! k with
  | none =>
    icases Hout $$ %k %hUk with ⟨-, Hrmk⟩
    iexfalso; iapply Hno $$ HR Hrmk
  | some u =>
    cases u
    icases (BigSepM.bigSepM_delete (Φ := fun k' _ =>
        if (Lset !! k').isSome then snapEntryLinked osInv osSharedInv sd img Rm Es k'
        else snapEntryInv osInv osSharedInv sd img Rm Es k') hUk).1 $$ HU with ⟨Hent0, HUrest⟩
    ihave Hent : snapEntryInv osInv osSharedInv sd img Rm Es k $$ [Hent0]
    · cases hLk : Lset !! k with
      | none => isimp only [hLk, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at Hent0; iexact Hent0
      | some _ =>
        isimp only [hLk, Option.isSome_some, ↓reduceIte] at Hent0
        iapply snapEntryLinked_to_inv $$ Hent0
    iunfold snapEntryInv at Hent
    icases Hent with ⟨%R0, %dq, %j, %qc, %h, %S, %ev, %aa, ⟨%hfits, %hcard⟩, #HOi, #HSh, Hp, Hc, Hn, HS, %hcur, #Hnc0, %hel, #Hrm⟩
    cases aa with
    | true =>
      ihave Hrmk := Hrm $$ %rfl
      iexfalso; iapply Hno $$ HR Hrmk
    | false =>
      imod Fs.osNames_histCoh (L := hG.goose_localGS) R0 j (.only [snap.snapDBName k]) (DFrac.own 1) h hSh
        $$ HSh Hn with ⟨Hn, %hcoh⟩
      cases hc : h.cur !! snap.snapDBName k with
      | none =>
        iunfold nameCrash at Hnc0
        icases Hnc0 with ⟨%n, -, %hcl⟩
        have hok : entryCrashOk Es k S false (h.cur !! snap.snapDBName k) := by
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
            with ⟨⟨Hfx, #Himg⟩, -⟩
          imod Hup $$ %D HR Himg with ⟨HR', HQ, #Hrmk⟩
          ihave #Hdur : nameCrash h j (snap.snapDBName k) (backend.durNamed x) $$ []
          · iapply nameCrash_entryCrashOk_durNamed hEkNe hSx (hcard.2 rfl) $$ Hnc0
          imod Hclose $$ [Hdi Ha HL HUrest] with -
          · inext
            iunfold snapDirInvKEL
            iframe Hdi
            ileft
            iapply snapDirBodyEL_drop_taken osInv osSharedInv sd γd γlink img Rm Es U Lset k hEkNe
              $$ Ha HL HUrest HEs HLwit Hout Hrmk
          imodintro
          iframe Hnc
          iexists D
          iframe HQ Himg
          iapply storage.snapHeld_intro
          iframe HR'
          have hfs := backend.theFs_eq GF (ne := nec)
          unfold backend.fileAtDurS
          rw [backend.onFs_some hfs]
          iapply backend.fileAtCrashFS_join (snap.snapDBPath sd k) D backend.durNamed j (snap.snapDBName k) h x
          iframe Hdur Hfx
          iunfold backend.nameAtFQH
          iexists R0, sd, dq, qc
          iframe HOi HSh Hp Hc Hn
          ipureintro
          exact ⟨bootSnap.snapDBPath_child sd k, snap.snapDBName_nameOk k, hc, hfits⟩

/-- **REAL `storage.snapHeld` take from `snapDirInvBEL` at `E := ⊤`** (I-S, D63). -/
theorem snapDirE_takeQ [nec : FsNoErrAll] (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF)
    (k : w64) (R R' Q : IProp GF) :
    ⊢ £ 1 -∗ snapDirInvBEL sd γd img Rm -∗ snapSaved γd k -∗ R -∗
      (R -∗ Rm k -∗ False) -∗ (R ==∗ R' ∗ Q ∗ □ Rm k) -∗
      |NC={⊤}=> Q ∗ ∃ D : Data, storage.snapHeld (snap.snapDBPath sd k) D R' ∗ □ img k D := by
  iintro Hlc #Hh #Hsv HR Hno Hup Hnc
  have hSh : (↑osShN : CoPset) ⊆ (⊤ : CoPset) \ ↑snapDirN := by
    have h : (↑snapDirN : CoPset) ## ↑Fs.osShN := ndot_ne_disjoint nroot (by decide)
    intro p hp
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h p ⟨hn, hp⟩⟩
  imod snapDirE_takeQ_mask (⊤ : CoPset) CoPset.subseteq_top hSh sd γd img Rm k R R' (fun _ => Q)
    $$ Hlc Hh Hsv HR Hno [Hup] Hnc with ⟨Hnc, %D, HQ, Hheld, #Himg⟩
  · iintro %_ HR -; iapply Hup $$ HR
  imodintro
  iframe Hnc HQ
  iexists D
  iframe Hheld Himg

/-- **REAL `storage.snapHeldQ` lend take from `snapDirInvBEL`** (I-S, D63):
composes `snapDirE_takeQ_mask` + `storage.snapHeld_lend`, yielding code's sealed half claim
`storage.snapHeldQ (snap.snapDBPath sd k) (1 : Qp).half js (fun i' => ⌜i' = x⌝) R'` AND the
store's matching half claim + `nameCrash h js (snapDBName k) (durNamed x)` + `fileHoldsMDurS x D`
ready to hand directly to **`storage.OpenSnapshotBackend.spec`**! -/
theorem snapDirE_take_lend [nec : FsNoErrAll] (E : CoPset)
    (hE : (↑snapDirN : CoPset) ⊆ E) (hSh : (↑osShN : CoPset) ⊆ E \ ↑snapDirN)
    (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF)
    (k : w64) (R R' : IProp GF) (Q : Data → IProp GF) :
    ⊢ £ 1 -∗ snapDirInvBEL sd γd img Rm -∗ snapSaved γd k -∗ R -∗
      (R -∗ Rm k -∗ False) -∗ (∀ D : Data, R -∗ □ img k D ==∗ R' ∗ Q D ∗ □ Rm k) -∗
      |NC={E}=> ∃ (D : Data) (js x : Ino),
        Q D ∗ □ img k D ∗
        storage.snapHeldQ (snap.snapDBPath sd k) (1 : Qp).half js (fun i' => iprop(⌜i' = x⌝)) R' ∗
        ∃ (R0 : Roots) (h : NamesH),
          ⌜h.cur !! snap.snapDBName k = some (.file x)⌝ ∗
          osSharedInv R0 ∗ osPathS R0 sd DFrac.discard js ∗
          osNames js (.only [snap.snapDBName k]) (DFrac.own (1 : Qp).half) h ∗
          nameCrash h js (snap.snapDBName k) (backend.durNamed x) ∗
          fileHoldsMDurS x D := by
  iintro Hlc #Hh #Hsv HR Hno Hup Hnc
  imod snapDirE_takeQ_mask E hE hSh sd γd img Rm k R R' Q
    $$ Hlc Hh Hsv HR Hno Hup Hnc with ⟨Hnc, %D, HQ, Hheld, #Himg⟩
  imod storage.snapHeld_lend (snap.snapDBPath sd k) D R' $$ Hheld with ⟨%js, %x, Hcode, Hrec⟩
  have hfs := backend.theFs_eq GF (ne := nec)
  isimp only [backend.onFs_some hfs] at Hrec
  icases Hrec with ⟨%R0, %dr, %b, %h, %hp, #Hsi, #Hp, Hnm, #Hnc0, Hfx⟩
  obtain ⟨hpd, hb, hhb⟩ := hp
  rw [bootSnap.snapDBPath_child] at hpd
  obtain ⟨rfl, rfl⟩ := child_inj hb (snap.snapDBName_nameOk k) hpd.symm
  imodintro
  iframe Hnc
  iexists D, js, x
  iframe HQ Himg Hcode
  iexists R0, h
  iframe Hsi Hp Hnm Hnc0 Hfx
  ipureintro; exact hhb

end d63EL

/-! ### Part 4: Uniform crash law for `snapDirKeepEL` -/

section crashEL
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Uniform crash law for `snapDirKeepEL`** (I-S, I-B):
opens `inv snapDirN (snapDirInvKEL ...)`, strips `▷` with `£ 1`, parks `crashed ∗ token γk`,
weakens `snapDirBodyEL` to `snapDirBodyE` via `snapDirBodyEL_to_E`, and crashes into settled
at-rest `snapDirBodyE iprop(emp) (rootsIs R)` at `L'` via `SnapDirEntryDir.snapDirBodyE_crash`. -/
theorem snapDirKeepEL_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino)
    (tt : Bool) (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString) (γd : GName)
    (img img' : w64 → Data → IProp GF) (Rm Rm' : w64 → IProp GF)
    (hJ : lookupH R V' sd = some (.dir J))
    (huniq : ∀ j1 b1 j2 b2 n, V'.now.entry j1 b1 = some n → V'.now.entry j2 b2 = some n →
      j1 = j2 ∧ b1 = b2)
    (hDl : ∀ x ∈ Dl, ∀ k : w64, V'.now.entry J (snap.snapDBName k) ≠ some (.file x)) :
    ⊢ £ 1 -∗
      snapDirKeepEL (hG := ⟨G, L⟩) sd γd img Rm -∗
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
  iunfold snapDirKeepEL at Hkeep
  icases Hkeep with ⟨%γlink, %γk, %γl, %γh, #Hinv, Htk⟩
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  iunfold snapDirInvKEL at Hi
  icases Hi with ⟨Hdi, (HbL | ⟨-, Htk2⟩)⟩
  · imod Hclose $$ [Hdi Htk] with -
    · inext; iunfold snapDirInvKEL; iframe Hdi; iright; iframe Hcr Htk
    ihave Hb : snapDirBodyE (hG := ⟨G, L⟩) (osInv (L := L)) (osSharedInv (L := L)) sd γd img Rm $$ [HbL]
    · iapply (snapDirBodyEL_to_E (hG := ⟨G, L⟩) (osInv (L := L)) (osSharedInv (L := L)) sd γd γlink img Rm) $$ HbL
    iapply snapDirBodyE_crash Q L L' Dl tt V' hV R J sd γd img img' Rm Rm' hJ huniq hDl
      (osInv (L := L)) (osSharedInv (L := L)) $$ Hk HshR [] Himg' HRm' HcrRest Hb Hslots
    iunfold shEq
    iintro !> %R0 %Dl0 #Hsh0 Hcr0
    iapply crashRest_roots Q L L' Dl0 tt V' R R0 ⊤ CoPset.subseteq_top $$ HshR Hsh0 Hcr0
  · iexfalso
    iapply token_exclusive $$ Htk Htk2

end crashEL

end snapEntry
end EtcdGrove
end Perennial
