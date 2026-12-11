/- Lean-first (no Rocq counterpart).

# `ValidSnapshotEntries`' pin of every segment (W8 of `notes/wal-fsext-plan.md`)

`validSnapshotEntries` reads the WAL directory's names and opens every segment read-only, from the first.
As `Repair`'s (`RepairPin.lean`, which pins the last segment), the proof commits the client's update
unchanged and pins the WAL at one ghost step, here every segment (`walInvBody_pinIdle` at `k = 0`), in read
mode (no pipeline names): `walInv_openAll`. It does so once, before `ValidSnapshotEntries`' retry loop, so
that every attempt reads the same pinned segments; the put-back after the loop is `walInv_unpin` in read
mode over every segment (`walInv_unpinAll`). Besides the pin, the client's state `o` is below the pinned
one (`walOptLe`): the same history and read position, so the result's `walValidSnaps` is the client's.
The pin also returns the step bound `⧖ |d.H|` (`walInvBody_stepsAt`), which `Unsaved` uses to bound the
first segment's sequence (P6).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RepairPin

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
  [W : WalGS GF]

/-- The pure facts of the pin of every segment: the layout `lay` of the WAL `d` in the directory
`lay.j` (its claim `(lay.j, .except X, hj)`), its tail idle. -/
def VsePinOk (C : WalCodec) (Mr : WalMarshal) (jr : Ino) (d : WalDur) (lay : WalLay) (X : List GoString)
    (hj : NamesH) : Prop :=
  lay.jr = jr ∧ (∀ b ∈ X, walNameP b = false) ∧ ClaimCoh hj lay.j (.except X) ∧
    WalAbsD C Mr d lay hj.cur ∧ TailIdle C Mr d lay ∧ (lay.segs.map (·.ino)).Nodup ∧
    SegsNamed lay.segs hj.cur

/-- **What the pin of every segment hands the program**: the WAL's key, the lock token, the tails' and
names' program halves, the out record of the segments and of the directory's claim, the program's
halves of every segment and of the claim. -/
def walPinAllRes (dir : GoString) (lay : WalLay) (X : List GoString) (hj : NamesH) : IProp GF :=
  iprop(∃ I : GMap GoString Nat, walDirKey (W := W) dir (incOf I dir) lay.j X ∗ walLockedTokI (W := W) I ∗
    (walTailsFrag (W := W) ∅ ∗ walNamesFrag (W := W) none) ∗
    walOutFrag (W := W) ⟨lay.segs.map (·.ino), [(lay.j, .except X)], []⟩ ∗
    ([∗list] g ∈ lay.segs, segRes (L := L) g) ∗
    osNames (L := L) lay.j (.except X) (DFrac.own (1 : Qp).half) hj)

/-- **The pin of every segment, with an optional clean token** (`walInvBody_pinIdleC` at `k = 0`; hNS H7,
N1 option (c)): `walInvBody_pinAll`'s, and the pinned layout's F-Z given `walCleanI dir ic` when `cln` and `ic`
is `I0`'s incarnation of `dir`. -/
theorem walInvBody_pinAllC (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString)
    (s : AbsDiskState) (dir : GoString) (d : WalDur) (hd : s.wal !! dir = some d) (I0 : GMap GoString Nat)
    (cln : Bool) (ic : Nat) :
    ⊢ walInvBody (L := L) (W := W) C Mr R jr r s -∗ walUnlockedTok (W := W) -∗ walIncQ (W := W) I0 -∗
      (if cln then walCleanI (W := W) dir ic else emp) ==∗
      walInvBody (L := L) (W := W) C Mr R jr r s ∗ walIncQ (W := W) I0 ∗
        ∃ (lay : WalLay) (X : List GoString) (hj : NamesH),
        ⌜VsePinOk C Mr jr d lay X hj⌝ ∗ walPinAllRes (L := L) (W := W) dir lay X hj ∗
        (⌜¬ TailTorn C Mr d lay⌝ ∨ walTornI (W := W) dir (incOf I0 dir)) ∗
        (⌜¬ TailHard C Mr d lay ∨ TailTorn C Mr d lay⌝ ∨ walDecStopI (W := W) dir (incOf I0 dir)) ∗
        (∃ H0, walPreH (W := W) dir H0 ∗ ⌜oldTgt lay ≠ [] → H0 = lay.pre⌝) ∗
        ⌜cln = true → ic = incOf I0 dir → TailZeros lay⌝ := by
  iintro Hb Hu HI0 Hcln
  imod walInvBody_pinIdleC C Mr R jr r s dir d hd (fun _ => 0) cln ic false 0 $$ Hb Hu Hcln [] with
    ⟨%lay, %X, %hj, %I, %hp, Hkey, Hb, Hl, Htf, Hnf, Ho, HS, Hj, Htorn, Hhard, Hpre, %hzc, -⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
  icases walLockedTokI_incQ_agree (W := W) I I0 $$ Hl HI0 with ⟨Hl, HI0, %e⟩
  subst e
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7⟩ := hp
  simp only [List.drop_zero]
  imodintro
  iframe Hb HI0
  iexists lay, X, hj
  isplitr
  · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  iframe Htorn Hhard Hpre
  isplitl [Hkey Hl Htf Hnf Ho HS Hj]
  · unfold walPinAllRes
    iexists I
    iframe
  · ipureintro; exact hzc

/-- **The pin of every segment** (`walInvBody_pinIdle` at `k = 0`), and `dir`'s layout not torn, or recorded
torn at the incarnation of a share `I0` (W1 Type bytes; the lock's incarnations are `I0`'s):
`walInvBody_pinAllC` with no clean token. -/
theorem walInvBody_pinAll (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString)
    (s : AbsDiskState) (dir : GoString) (d : WalDur) (hd : s.wal !! dir = some d) (I0 : GMap GoString Nat) :
    ⊢ walInvBody (L := L) (W := W) C Mr R jr r s -∗ walUnlockedTok (W := W) -∗ walIncQ (W := W) I0 ==∗
      walInvBody (L := L) (W := W) C Mr R jr r s ∗ walIncQ (W := W) I0 ∗
        ∃ (lay : WalLay) (X : List GoString) (hj : NamesH),
        ⌜VsePinOk C Mr jr d lay X hj⌝ ∗ walPinAllRes (L := L) (W := W) dir lay X hj ∗
        (⌜¬ TailTorn C Mr d lay⌝ ∨ walTornI (W := W) dir (incOf I0 dir)) ∗
        (∃ H0, walPreH (W := W) dir H0 ∗ ⌜oldTgt lay ≠ [] → H0 = lay.pre⌝) := by
  iintro Hb Hu HI0
  imod walInvBody_pinAllC C Mr R jr r s dir d hd I0 false 0 $$ Hb Hu HI0 [] with
    ⟨Hb, HI0, %lay, %X, %hj, %hp, Hp, Htorn, -, Hpre, -⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]; iempintro
  imodintro
  iframe Hb HI0
  iexists lay, X, hj
  iframe Hp Htorn Hpre
  ipureintro; exact hp

/-- **The WALs' step bound at `dir`, at a look** (`walGhost_steps`, `walStepsLb_at`; Steps.lean's
`walInvBody_tailSteps` without a tail record): the history of the WAL at `dir` is within it. -/
theorem walInvBody_stepsAt (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString)
    (s : AbsDiskState) (dir : GoString) (d : WalDur) (hd : s.wal !! dir = some d) :
    ⊢ walInvBody (L := L) (W := W) C Mr R jr r s -∗
      walInvBody (L := L) (W := W) C Mr R jr r s ∗ ⧖ d.H.length := by
  iintro Hb
  unfold walInvBody
  icases Hb with ⟨%Ls, %cl, %n, %F, Hg, Hrest⟩
  icases walGhost_steps (W := W) s $$ Hg with ⟨Hg, #Hst⟩
  ihave #Hd := walStepsLb_at s dir d hd $$ Hst
  iframe Hd
  iexists Ls, cl, n, F
  iframe

/-- **`ValidSnapshotEntries`' update and pin, with an optional clean token** (hNS H7, N1 option (c); see the
file header): the update committed unchanged;
the WAL absent (the area holds nothing at `nm`, the token kept), or the pin of every segment of the WAL
`d`, the client's state below it, and `d`'s layout not torn or recorded torn at `ic` (W1 Type bytes); given `walCleanI dir ic` when `cln`, the pinned layout's F-Z (`walInvBody_pinAllC`). -/
theorem walInv_openAllC (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString)
    (dir nm : GoString) (N : NameSet) (dq : DFrac)
    (h : NamesH) (Wn : List GoString) (Q : Option WalDur → IProp GF) (ic : Nat)
    (hin : InArea r dir nm) (hN : N.Mem nm ∨ nm ∈ Wn) (cln : Bool) :
    ⊢ walInv (L := L) (W := W) C Mr R jr r -∗ osSharedInv (L := L) R -∗
      notCrashed (hC := L.goose_crashGS) -∗ walUnlockedTok (W := W) -∗
      (notCrashed (hC := L.goose_crashGS) -∗ AU <{ ∃∃ o : Option WalDur, walDirIsI (W := W) dir ic o }> @ walAuMask, ∅
        <{ walDirIsI (W := W) dir ic o, COMM notCrashed (hC := L.goose_crashGS) ∗ Q o }>) -∗
      osNames (L := L) jr N dq h -∗ walSplitFrag (W := W) Wn -∗
      (if cln then walCleanI (W := W) dir ic else emp) ={⊤}=∗
      notCrashed (hC := L.goose_crashGS) ∗ osNames (L := L) jr N dq h ∗ walSplitFrag (W := W) Wn ∗
      ∃ o : Option WalDur, Q o ∗
        ((⌜o = none ∧ N.Mem nm ∧ h.cur !! nm = none⌝ ∗ walUnlockedTok (W := W)) ∨
         (∃ (d : WalDur) (lay : WalLay) (X : List GoString) (hj : NamesH),
           ⌜walOptLe o (some d) ∧ VsePinOk C Mr jr d lay X hj⌝ ∗
           walPinAllRes (L := L) (W := W) dir lay X hj ∗ ⧖ d.H.length ∗
           (⌜¬ TailTorn C Mr d lay⌝ ∨ walTornI (W := W) dir ic) ∗
           (⌜¬ TailHard C Mr d lay ∨ TailTorn C Mr d lay⌝ ∨ walDecStopI (W := W) dir ic) ∗
           (∃ H0, walPreH (W := W) dir H0 ∗ ⌜oldTgt lay ≠ [] → H0 = lay.pre⌝) ∗
           ⌜cln = true → TailZeros lay⌝)) := by
  iintro #Hinv #Hsi Hnc Hu Hau Hn Hsf Hcln
  imod walInv_open C Mr R jr r ⊤ CoPset.subseteq_top $$ Hinv Hnc with ⟨⟨%s, Hb⟩, Hnc, Hcl⟩
  imod walInvBody_areaAt C Mr R jr r s dir nm N dq h Wn hin hN walN_osShN_top' $$ Hb Hsi Hn Hsf
    with ⟨Hb, Hn, Hsf, %Hat⟩
  ihave Hau := Hau $$ Hnc
  ihave Hau := atomic_update_mask_weaken walAuMask_sub_top' $$ Hau
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%o, Ho, Hucl⟩
  unfold walDirIsI
  icases Ho with ⟨%M, %I, HM, HI, %HMd, %hic⟩
  icases walInvBody_mapLe C Mr R jr r s M $$ Hb HM with ⟨%HMs, Hb, HM⟩
  icases Hucl with ⟨-, Hcommit⟩
  isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
  cases o with
  | none =>
    imod Hcommit $$ [HM HI] with ⟨Hnc, HQ⟩
    · iexists M, I; iframe HM HI; ipureintro; exact ⟨HMd, hic⟩
    have hMd : M !! dir = none := (walOptLe_none_iff _).1 HMd
    have hsd : s.wal !! dir = none := by
      have := HMs dir; rw [hMd] at this; exact (walOptLe_none_iff _).1 this
    imod Hcl $$ [Hb] with -
    · iexists s; iexact Hb
    imodintro
    iframe Hnc Hn Hsf
    iexists none
    iframe HQ
    ileft
    iframe Hu
    ipureintro; exact ⟨rfl, Hat hsd⟩
  | some dc =>
    obtain ⟨d0, hM0, hle0⟩ := (walOptLe_some_iff _ _).1 HMd
    obtain ⟨ds, hsd, hle1⟩ : ∃ ds, s.wal !! dir = some ds ∧ walDurLe d0 ds := by
      have h1 := HMs dir
      rw [hM0] at h1
      exact (walOptLe_some_iff _ _).1 h1
    icases walInvBody_stepsAt C Mr R jr r s dir ds hsd $$ Hb with ⟨Hb, #Hst⟩
    imod walInvBody_pinAllC C Mr R jr r s dir ds hsd I cln ic $$ Hb Hu HI Hcln with
      ⟨Hb, HI, %lay, %X, %hj, %hp, Hp, Htorn, Hhard, Hpre, %hzc⟩
    rw [hic]
    imod Hcommit $$ [HM HI] with ⟨Hnc, HQ⟩
    · iexists M, I; iframe HM HI; ipureintro; exact ⟨HMd, hic⟩
    imod Hcl $$ [Hb] with -
    · iexists s; iexact Hb
    imodintro
    iframe Hnc Hn Hsf
    iexists (some dc)
    iframe HQ
    iright
    iexists ds, lay, X, hj
    iframe Hp Hst Htorn Hhard Hpre
    isplitr
    · ipureintro; exact ⟨walDurLe_trans hle0 hle1, hp⟩
    · ipureintro; intro hc; exact hzc hc hic.symm

/-- **`ValidSnapshotEntries`' update and pin** (see the file header): the update committed unchanged;
the WAL absent (the area holds nothing at `nm`, the token kept), or the pin of every segment of the WAL
`d`, the client's state below it, and `d`'s layout not torn or recorded torn at `ic` (W1 Type bytes):
`walInv_openAllC` with no clean token. -/
theorem walInv_openAll (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString)
    (dir nm : GoString) (N : NameSet) (dq : DFrac)
    (h : NamesH) (Wn : List GoString) (Q : Option WalDur → IProp GF) (ic : Nat)
    (hin : InArea r dir nm) (hN : N.Mem nm ∨ nm ∈ Wn) :
    ⊢ walInv (L := L) (W := W) C Mr R jr r -∗ osSharedInv (L := L) R -∗
      notCrashed (hC := L.goose_crashGS) -∗ walUnlockedTok (W := W) -∗
      (notCrashed (hC := L.goose_crashGS) -∗ AU <{ ∃∃ o : Option WalDur, walDirIsI (W := W) dir ic o }> @ walAuMask, ∅
        <{ walDirIsI (W := W) dir ic o, COMM notCrashed (hC := L.goose_crashGS) ∗ Q o }>) -∗
      osNames (L := L) jr N dq h -∗ walSplitFrag (W := W) Wn ={⊤}=∗
      notCrashed (hC := L.goose_crashGS) ∗ osNames (L := L) jr N dq h ∗ walSplitFrag (W := W) Wn ∗
      ∃ o : Option WalDur, Q o ∗
        ((⌜o = none ∧ N.Mem nm ∧ h.cur !! nm = none⌝ ∗ walUnlockedTok (W := W)) ∨
         (∃ (d : WalDur) (lay : WalLay) (X : List GoString) (hj : NamesH),
           ⌜walOptLe o (some d) ∧ VsePinOk C Mr jr d lay X hj⌝ ∗
           walPinAllRes (L := L) (W := W) dir lay X hj ∗ ⧖ d.H.length ∗
           (⌜¬ TailTorn C Mr d lay⌝ ∨ walTornI (W := W) dir ic) ∗
           (∃ H0, walPreH (W := W) dir H0 ∗ ⌜oldTgt lay ≠ [] → H0 = lay.pre⌝))) := by
  iintro #Hinv #Hsi Hnc Hu Hau Hn Hsf
  imod walInv_openAllC C Mr R jr r dir nm N dq h Wn Q ic hin hN false $$ Hinv Hsi Hnc Hu Hau Hn Hsf []
    with ⟨Hnc, Hn, Hsf, %o, HQ, Hcase⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]; iempintro
  imodintro
  iframe Hnc Hn Hsf
  iexists o
  iframe HQ
  icases Hcase with (Hl | ⟨%d, %lay, %X, %hj, Hp, Hpin, Hst, Htorn, -, Hpre, -⟩)
  · ileft; iexact Hl
  · iright
    iexists d, lay, X, hj
    iframe

/-- **The put-back of every pinned segment, unchanged** (`walInv_unpin` in read mode). -/
theorem walInv_unpinAll (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString)
    (dir : GoString) (lay : WalLay) (X : List GoString) (hj : NamesH)
    (hS : ∀ g ∈ lay.segs, g.om.size = g.bs.length) :
    ⊢ walInv (L := L) (W := W) C Mr R jr r -∗ notCrashed (hC := L.goose_crashGS) -∗
      walPinAllRes (L := L) (W := W) dir lay X hj ={⊤}=∗
      notCrashed (hC := L.goose_crashGS) ∗ walUnlockedTok (W := W) := by
  iintro #Hinv Hnc Hp
  unfold walPinAllRes
  icases Hp with ⟨%I, #Hk, Hl, Htf, Ho, HS, Hn⟩
  iapply walInv_unpin C Mr R jr r dir lay.j X hj lay.segs false hS I _ rfl $$ Hinv Hnc Hl Htf
    [Ho] HS Hn [] Hk
  · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Ho
  · simp only [Bool.false_eq_true, ↓reduceIte]; iempintro

end iris

end WalFs
end EtcdGrove
end Perennial
