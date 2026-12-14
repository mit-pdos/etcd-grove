/- Lean-first (no Rocq counterpart).

**The data directory at rest beside the WAL it will be recovered with: `RestDBw`** (I-F, I-B, I-S; ledger 2026-12-12
a2f99606a30 as corrected by e3d5bc7d338; coordinator 2026-12-12: option A, missing directories as values, the spine
depth a physical value). One representation for every member, born or not, at every WAL class:

* the spine `dd/member/snap` to the depth that exists, as one formula over its levels (`lvlRow`): each present level's
  claim (without the child's name when the child exists, which the durable link `osSpineDur` holds), its probe
  leftover `.touch`, its leftover names (only `.touch` and the child are ever written there, `fileutil.go:36-45`,
  `bootstrap.go:63-69`); a missing level is the value `none` of the level above's child (`orow`), not an arm;
* at the snapshot directory, when it exists: the name `db` (its claim settled), holding `d.db` (`dbRowW`: no file at `d.db = none`, else a
  settled bolt file with the image row `dbCertAt c.γ w d.prov`), and the raw snapshot directory (`snapDirRawM`) whose
  durably named files include `d.snaps` up to `eqD`, with the removal law `rmLawW w d` for an index saved whose file is
  gone; when it does not, the snapshot map's authority at `∅`, `d.db = none` and `d.snaps = ∅`;
* the data root's rights (`dataRootW`: the root's whole call permission before the snapshot directory exists, its
  durable spine after), and the request-id prefix's invariant (`idPfxInv`).

`RestDB` (the born store at rest: `DataURestD.lean`'s `RestDBR` at `rmLawW w d`, defined here) is this at a saved WAL
and full depth; M1's `RestDU` is NOT an instance (no image row: ledger e3d5bc7d338) and stays frozen with M1.

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURestD
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.Node
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirRawSaved
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataFloorDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend

/-! ## The removal law (ledger a2f99606a30 item 4, e3d5bc7d338) -/

section law
variable {P : Skel.Model.Params}

/-- (ledger e3d5bc7d338; I-W, I-S) **The WAL has a synced record**: made, with a sync mark `m` at least 1 and within
its history (`walSyncedPos` with the well-formedness `m ≤ |H|` carried, since `WalAbs` does not carry it). -/
def walSyncedIn (w : Skel.Model.WalAbsG P.Md (Skel.Model.RS P)) : Prop :=
  ∃ md H m, w = .made md H m ∧ 1 ≤ m ∧ m ≤ H.length

theorem walSyncedIn_pos {w : Skel.Model.WalAbsG P.Md (Skel.Model.RS P)} (h : walSyncedIn w) :
    Skel.Model.walSyncedPos w := by
  obtain ⟨md, H, m, rfl, h1, -⟩ := h; exact ⟨md, H, m, rfl, h1⟩

/-- A WAL with no record has no synced record. -/
theorem not_walSyncedIn_of_nil {w : Skel.Model.WalAbsG P.Md (Skel.Model.RS P)} (hH : Skel.Model.hist w = []) :
    ¬ walSyncedIn w := by
  rintro ⟨md, H, m, rfl, h1, h2⟩
  simp [Skel.Model.hist] at hH; subst hH; simp at h2; omega

/-- A crash keeps a synced record, and the surviving WAL is well formed (`walAbsCrashG`: the kept prefix's length is
the new mark). -/
theorem walSyncedIn_crash {w w' : Skel.Model.WalAbsG P.Md (Skel.Model.RS P)} (h : walSyncedIn w)
    (hw : Skel.Model.walAbsCrashG w w') : walSyncedIn w' := by
  obtain ⟨md, H, m, rfl, h1, h2⟩ := h
  obtain ⟨j, hmj, hj, rfl⟩ := hw
  exact ⟨md, _, j, rfl, by omega, by simp; omega⟩

/-- **The live form becomes the rest form at a crash**: a synced record (`walSyncedPos`, what the `WLb` wand gives)
before the crash is a well-formed synced record after it. -/
theorem walSyncedIn_of_pos_crash {w w' : Skel.Model.WalAbsG P.Md (Skel.Model.RS P)} (h : Skel.Model.walSyncedPos w)
    (hw : Skel.Model.walAbsCrashG w w') : walSyncedIn w' := by
  obtain ⟨md, H, m, rfl, h1⟩ := h
  obtain ⟨j, hmj, hj, rfl⟩ := hw
  exact ⟨md, _, j, rfl, by omega, by simp; omega⟩

/-- **A non-blank crashed WAL has a synced record**: any crash `walAbsCrashG w w'` leaving a non-blank history
(`¬ allBlank P (hist w')`, e.g. from `ImgR.Specs.nrBlank` on a torn WAL) necessarily kept a positive synced prefix
`j ≥ 1` with `j ≤ |H.take j|`. -/
theorem walSyncedIn_of_crash_not_allBlank {w w' : Skel.Model.WalAbsG P.Md (Skel.Model.RS P)}
    (hw : Skel.Model.walAbsCrashG w w') (hnb : ¬ Skel.Model.allBlank P (Skel.Model.hist w')) :
    walSyncedIn w' := by
  cases w with
  | none => cases hw; exact absurd Skel.Model.allBlank_nil hnb
  | made md H m =>
    obtain ⟨j, -, hj, rfl⟩ := hw
    cases j with
    | zero => exact absurd Skel.Model.allBlank_nil hnb
    | succ k => exact ⟨md, _, k + 1, rfl, by omega, by simp; omega⟩

end law

section rmlaw
variable [GooseExts] {GF : BundledGFunctors} [AllG GF]

/-- (I-S, I-W; data-r5 lead 6, ledger "the zero index") **The WAL index a removal at `k` is justified at**: `k`, and
`1` at `k = 0`. `ReleaseSnapDBs` removes `<k>.snap.db` only below a snapshot index `ai > k`, so `ai ≥ rmAt k`, after
`SaveSnap` synced the WAL at `ai` (`storage.go:75-81`): a removal's WAL bound is positive, which gives the synced record
a crash needs, while the floor half of the removal law stays at `k`. -/
def rmAt (k : w64) : Nat := max 1 (uint.nat k)

theorem rmAt_pos (k : w64) : 0 < rmAt k := by unfold rmAt; omega
theorem le_rmAt (k : w64) : uint.nat k ≤ rmAt k := by unfold rmAt; omega
theorem rmAt_of_pos {k : w64} (h : 0 < uint.nat k) : rmAt k = uint.nat k := by unfold rmAt; omega
/-- Below a positive bound: `k < n` gives `rmAt k ≤ n`. -/
theorem rmAt_le_of_lt {k : w64} {n : Nat} (h : uint.nat k < n) : rmAt k ≤ n := by unfold rmAt; omega

/-- (I-S, I-W; codex-1 #92 7680952183, shape 1) **The removal law at rest beside the WAL `w` with non-return
alternative `NR`**: a `.snap.db` index `k` saved whose file is gone has the WAL holding a well-formed synced record
(`walSyncedIn (walOf w)`, unconditional), the held `db` reaching `k` (unconditional), and either `w`'s durable commit
covers `rmAt k` or the WAL's non-return witness `NR w` holds (T3 torn restart above commit). -/
def rmLawWN (NR : Perennial.EtcdGrove.Robust.WalAbs → IProp GF)
    (w : Perennial.EtcdGrove.Robust.WalAbs) (d : DA) (k : w64) : IProp GF :=
  iprop(⌜∀ D : backend.Data, d.db = some D → uint.nat k ≤ uint.nat (metaIdx D)⌝ ∗
    (⌜walSyncedIn (walOf w) ∧ Skel.Model.walDurCommitGe (walOf w) (rmAt k)⌝ ∨ NR w))

instance rmLawWN_persistent (NR : Perennial.EtcdGrove.Robust.WalAbs → IProp GF)
    (w : Perennial.EtcdGrove.Robust.WalAbs) [Persistent (NR w)] (d : DA) (k : w64) :
    Persistent (rmLawWN (GF := GF) NR w d k) := by
  unfold rmLawWN; infer_instance

/-- The removal law with `NR` crosses the WAL's crash (the data's `db` unchanged). -/
theorem rmLawWN_crash (NR NR' : Perennial.EtcdGrove.Robust.WalAbs → IProp GF)
    {w w' : Perennial.EtcdGrove.Robust.WalAbs} (hc : Perennial.EtcdGrove.Robust.walAbsCrash w w')
    (hnr : NR w ⊢ NR' w') (d : DA) (k : w64) :
    rmLawWN (GF := GF) NR w d k ⊢ rmLawWN NR' w' d k := by
  have hc' := walOf_crash hc
  iintro H
  iunfold rmLawWN at H
  icases H with ⟨%hf, (⟨%hs, %hd⟩ | Hn)⟩
  · iunfold rmLawWN
    isplitr; · ipureintro; exact hf
    ileft; ipureintro; exact ⟨walSyncedIn_crash hs hc', Skel.Model.walDurCommitGe_crashK hd hc'⟩
  · iunfold rmLawWN
    isplitr; · ipureintro; exact hf
    iright; iapply hnr $$ Hn

/-- The removal law with `NR` at another data state whose `db` keeps the floor (the WAL unchanged). -/
theorem rmLawWN_mono (NR : Perennial.EtcdGrove.Robust.WalAbs → IProp GF)
    (w : Perennial.EtcdGrove.Robust.WalAbs) (d d' : DA)
    (hfl : ∀ k : Nat, (∀ D : backend.Data, d.db = some D → k ≤ uint.nat (metaIdx D)) →
      ∀ D : backend.Data, d'.db = some D → k ≤ uint.nat (metaIdx D)) (k : w64) :
    rmLawWN (GF := GF) NR w d k ⊢ rmLawWN NR w d' k := by
  iintro H
  iunfold rmLawWN at H
  icases H with ⟨%hf, Hc⟩
  iunfold rmLawWN
  isplitr; · ipureintro; exact hfl _ hf
  iexact Hc

/-- (ledger a2f99606a30 item 4, e3d5bc7d338; I-S, I-W) **The removal law at rest beside the WAL `w`** (clean specialization
of `rmLawWN` at `NR := False`). -/
abbrev rmLawW (w : Perennial.EtcdGrove.Robust.WalAbs) (d : DA) (k : w64) : IProp GF :=
  rmLawWN (fun _ => iprop(False)) w d k

instance rmLawW_persistent (w : Perennial.EtcdGrove.Robust.WalAbs) (d : DA) (k : w64) :
    Persistent (rmLawW (GF := GF) w d k) :=
  rmLawWN_persistent (fun _ => iprop(False)) w d k

/-- Beside a WAL with no record, nothing was removed (on the clean removal law). -/
theorem rmLawW_noRecord {w : Perennial.EtcdGrove.Robust.WalAbs} (hw : noRecord w) (d : DA) (k : w64) :
    rmLawW (GF := GF) w d k ⊢ False := by
  iintro H
  iunfold rmLawW at H; iunfold rmLawWN at H
  icases H with ⟨-, (⟨%hs, -⟩ | %hF)⟩
  · exact absurd hs (not_walSyncedIn_of_nil hw)
  · exact hF.elim

/-- The removal law crosses the WAL's crash (the data's `db` unchanged). -/
theorem rmLawW_crash {w w' : Perennial.EtcdGrove.Robust.WalAbs} (hc : Perennial.EtcdGrove.Robust.walAbsCrash w w')
    (d : DA) (k : w64) : rmLawW (GF := GF) w d k ⊢ rmLawW w' d k :=
  rmLawWN_crash (fun _ => iprop(False)) (fun _ => iprop(False)) hc .rfl d k

/-- (coordinator 2026-12-12, option (A); I-S, I-W; unified across all 4 arms of the born store) **The removal law's
live form, inside the born store**: for a `.snap.db` index `k` saved whose file is gone, the WAL's durable
commit is at least `rmAt k` (`k`, or `1` at `k = 0`) as the store receives it (`□ WLb (rmAt k)`, persistent, which the
WAL's crash turns into `walDurCommitGe` and, `rmAt k` positive, `walSyncedPos`), and the born store's monotone floor `γf` has reached `k`
(`monoNatLbOwn γf (uint.nat k)`). Independent of `d : DA`: made from `rmLawW` at the open (`rmLiveB_of_law`), turned
into `rmLiveF WLb f` against `monoNatAuthOwn γf 1 f`, and given back as `rmLawW` at the crash (`rmLawW_of_liveF`). -/
def rmLiveB (γf : GName) (WLb : Nat → IProp GF) (k : w64) : IProp GF :=
  iprop(□ WLb (rmAt k) ∗ monoNatLbOwn (GF := GF) γf (uint.nat k))

instance rmLiveB_persistent (γf : GName) (WLb : Nat → IProp GF) (k : w64) :
    Persistent (rmLiveB (GF := GF) γf WLb k) := by
  unfold rmLiveB; infer_instance

instance rmLiveB_timeless (γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (k : w64) :
    Timeless (rmLiveB (GF := GF) γf WLb k) := by
  unfold rmLiveB; infer_instance

/-- **The live form's pure-floor specialization at `f`** (used inside crashes after reading `monoNatAuthOwn γf 1 f`). -/
def rmLiveF (WLb : Nat → IProp GF) (f : Nat) (k : w64) : IProp GF :=
  iprop(□ WLb (rmAt k) ∗ ⌜uint.nat k ≤ f⌝)

instance rmLiveF_persistent (WLb : Nat → IProp GF) (f : Nat) (k : w64) :
    Persistent (rmLiveF (GF := GF) WLb f k) := by
  unfold rmLiveF; infer_instance

/-- **The live form's floor witness**: `rmLiveB γf WLb k` carries `monoNatLbOwn γf (uint.nat k)`. -/
theorem rmLiveB_lb (γf : GName) (WLb : Nat → IProp GF) (k : w64) :
    rmLiveB (GF := GF) γf WLb k ⊢ monoNatLbOwn (GF := GF) γf (uint.nat k) := by
  iintro H; iunfold rmLiveB at H; icases H with ⟨-, #Hlb⟩; iexact Hlb

/-- **The live form with `uint.nat k ≤ f` becomes `rmLiveF WLb f k`.** -/
theorem rmLiveB_to_liveF (γf : GName) (WLb : Nat → IProp GF) (f : Nat) (k : w64) :
    rmLiveB (GF := GF) γf WLb k ∗ ⌜uint.nat k ≤ f⌝ ⊢ rmLiveF (GF := GF) WLb f k := by
  iintro ⟨H, %hle⟩
  iunfold rmLiveB at H
  icases H with ⟨#Hk, -⟩
  iunfold rmLiveF
  iframe Hk; ipureintro; exact hle

/-- **The floor-bounded live form with `W* := WLb ∨ NRw` becomes the rest form `rmLawWN NR` at a crash**:
on the `WLb` arm `Hwlw` yields `walSyncedIn` and `walDurCommitGe`; on the `NRw` arm `Hnr` yields `NR w'` directly
(no standalone `NR ⊢ ¬ allBlank` needed). -/
theorem rmLawWN_of_liveF (WLb : Nat → IProp GF) (NRw : IProp GF)
    (NR : Perennial.EtcdGrove.Robust.WalAbs → IProp GF)
    {w w' : Perennial.EtcdGrove.Robust.WalAbs} [Persistent (NR w')]
    (hc : Skel.Model.walAbsCrashG (walOf w) (walOf w')) (f : Nat) (d' : DA)
    (hfl : ∀ D : backend.Data, d'.db = some D → f ≤ uint.nat (metaIdx D)) :
    ⊢ (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      □ (NRw -∗ NR w') -∗
      □ ∀ k, rmLiveF (GF := GF) (fun j => iprop(WLb j ∨ NRw)) f k -∗ rmLawWN NR w' d' k := by
  iintro #Hw #Hnr !> %k Hl
  iunfold rmLiveF at Hl
  icases Hl with ⟨#Hk, %hf⟩
  icases Hk with (Hwl | Hn)
  · ihave %hw := Hw $$ Hwl
    iunfold rmLawWN
    isplitr
    · ipureintro; exact fun D hD => Nat.le_trans hf (hfl D hD)
    · ileft; ipureintro; exact ⟨walSyncedIn_of_pos_crash (hw.2 (rmAt_pos k)) hc, Skel.Model.walDurCommitGe_crashK hw.1 hc⟩
  · ihave #Hn' := Hnr $$ Hn
    iunfold rmLawWN
    isplitr
    · ipureintro; exact fun D hD => Nat.le_trans hf (hfl D hD)
    · iright; iexact Hn'

/-- **Crash-time conversion bundle for the removal law** (`rmLiveF W` -> `rmLawWN NR`):
instantiated both for clean `WLb` (`rmCrashLaw_of_wlb`) and for `W* := WLb ∨ NRw` (`rmCrashLaw_of_NR`). -/
def rmCrashLaw (W : Nat → IProp GF) (NR : Perennial.EtcdGrove.Robust.WalAbs → IProp GF)
    (w' : Perennial.EtcdGrove.Robust.WalAbs) : IProp GF :=
  iprop(□ ∀ (f : Nat) (d' : DA), ⌜∀ D : backend.Data, d'.db = some D → f ≤ uint.nat (metaIdx D)⌝ →
          ∀ k, rmLiveF (GF := GF) W f k -∗ rmLawWN NR w' d' k)

instance rmCrashLaw_persistent (W : Nat → IProp GF) (NR : Perennial.EtcdGrove.Robust.WalAbs → IProp GF)
    (w' : Perennial.EtcdGrove.Robust.WalAbs) : Persistent (rmCrashLaw (GF := GF) W NR w') := by
  unfold rmCrashLaw; infer_instance

/-- Clean `WLb` instantiation of `rmCrashLaw` (at `NR := False`). -/
theorem rmCrashLaw_of_wlb (WLb : Nat → IProp GF) {w w' : Perennial.EtcdGrove.Robust.WalAbs}
    (hc : Skel.Model.walAbsCrashG (walOf w) (walOf w')) :
    (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) ⊢
      rmCrashLaw (GF := GF) WLb (fun _ => iprop(False)) w' := by
  iintro #Hw
  iunfold rmCrashLaw
  iintro !> %f %d' %hfl %k Hl
  iunfold rmLiveF at Hl
  icases Hl with ⟨#Hk, %hf⟩
  ihave %hw := Hw $$ Hk
  iunfold rmLawWN
  isplitr
  · ipureintro; exact fun D hD => Nat.le_trans hf (hfl D hD)
  · ileft; ipureintro; exact ⟨walSyncedIn_of_pos_crash (hw.2 (rmAt_pos k)) hc, Skel.Model.walDurCommitGe_crashK hw.1 hc⟩

/-- `W* := WLb ∨ NRw` instantiation of `rmCrashLaw` for arbitrary `NR` (no standalone `hnb`). -/
theorem rmCrashLaw_of_NR (WLb : Nat → IProp GF) (NRw : IProp GF)
    (NR : Perennial.EtcdGrove.Robust.WalAbs → IProp GF) {w w' : Perennial.EtcdGrove.Robust.WalAbs}
    [Persistent (NR w')]
    (hc : Skel.Model.walAbsCrashG (walOf w) (walOf w')) :
    ⊢ (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      □ (NRw -∗ NR w') -∗
      rmCrashLaw (GF := GF) (fun j => iprop(WLb j ∨ NRw)) NR w' := by
  iintro #Hw #Hnr
  iunfold rmCrashLaw
  iintro !> %f %d' %hfl
  iapply rmLawWN_of_liveF WLb NRw NR hc f d' hfl $$ Hw Hnr

/-- From `rmCrashLaw`, `rmLiveB` converts to `rmLawWN` whenever `d'.db = none` (vacuous floor). -/
theorem rmCrashLaw_db_none (γf : GName) (W : Nat → IProp GF)
    (NR : Perennial.EtcdGrove.Robust.WalAbs → IProp GF) (w' : Perennial.EtcdGrove.Robust.WalAbs)
    {d' : DA} (hdb : d'.db = none) :
    rmCrashLaw (GF := GF) W NR w' ⊢ □ ∀ k, rmLiveB (GF := GF) γf W k -∗ rmLawWN NR w' d' k := by
  iintro #Hrc !> %k Hl
  iunfold rmCrashLaw at Hrc
  iunfold rmLiveB at Hl
  icases Hl with ⟨#Hk, -⟩
  iapply Hrc $$ %(uint.nat k) %d' %(fun D hD => by rw [hdb] at hD; cases hD) %k []
  iunfold rmLiveF
  iframe Hk; ipureintro; exact Nat.le_refl _

/-- **The floor-bounded live form becomes the rest form at a crash**: the WAL crash's `WLb` wand (what
`walKeep_crash.spec` gives) and the crash of the WAL `w` to `w'` give the removal law beside `w'`, at any `d'` whose
`db` is at or above `f`. -/
theorem rmLawW_of_liveF (WLb : Nat → IProp GF) {w w' : Perennial.EtcdGrove.Robust.WalAbs}
    (hc : Skel.Model.walAbsCrashG (walOf w) (walOf w')) (f : Nat) (d' : DA)
    (hfl : ∀ D : backend.Data, d'.db = some D → f ≤ uint.nat (metaIdx D)) :
    (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) ⊢
      □ ∀ k, rmLiveF (GF := GF) WLb f k -∗ rmLawW w' d' k := by
  iintro #Hw !> %k Hl
  iunfold rmLiveF at Hl
  icases Hl with ⟨#Hk, %hf⟩
  ihave %hw := Hw $$ Hk
  iunfold rmLawW; iunfold rmLawWN
  isplitr
  · ipureintro; exact fun D hD => Nat.le_trans hf (hfl D hD)
  · ileft; ipureintro; exact ⟨walSyncedIn_of_pos_crash (hw.2 (rmAt_pos k)) hc, Skel.Model.walDurCommitGe_crashK hw.1 hc⟩

/-- **The live form becomes the rest form at a crash when `d'.db = none`** (no floor needed). -/
theorem rmLawW_of_live_none (γf : GName) (WLb : Nat → IProp GF) {w w' : Perennial.EtcdGrove.Robust.WalAbs}
    (hc : Skel.Model.walAbsCrashG (walOf w) (walOf w')) (d' : DA) (hdb : d'.db = none) :
    (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) ⊢
      □ ∀ k, rmLiveB (GF := GF) γf WLb k -∗ rmLawW w' d' k := by
  iintro #Hw !> %k Hl
  iunfold rmLiveB at Hl
  icases Hl with ⟨#Hk, -⟩
  ihave %hw := Hw $$ Hk
  iunfold rmLawW; iunfold rmLawWN
  isplitr
  · ipureintro; exact fun D hD => by simp [hdb] at hD
  · ileft; ipureintro; exact ⟨walSyncedIn_of_pos_crash (hw.2 (rmAt_pos k)) hc, Skel.Model.walDurCommitGe_crashK hw.1 hc⟩

/-- **The live form is refuted beside a crashed WAL with no record** (`walSyncedIn` contradicts `noRecord w'`). -/
theorem rmLawW_of_live_noRecord (γf : GName) (WLb : Nat → IProp GF) {w w' : Perennial.EtcdGrove.Robust.WalAbs}
    (hc : Skel.Model.walAbsCrashG (walOf w) (walOf w')) (hw' : noRecord w') (d' : DA) :
    (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) ⊢
      □ ∀ k, rmLiveB (GF := GF) γf WLb k -∗ rmLawW w' d' k := by
  iintro #Hw !> %k Hl
  iunfold rmLiveB at Hl
  icases Hl with ⟨#Hk, -⟩
  ihave %hw := Hw $$ Hk
  exact absurd (walSyncedIn_of_pos_crash (hw.2 (rmAt_pos k)) hc) (not_walSyncedIn_of_nil hw')

/-- **The rest form becomes the live form at the open**: the store's `WLb` at every index the at-rest WAL `w`'s
durable commit covers (the boot pin's, `provLb_of_boot`'s `hboot`) and the floor lower bound `monoNatLbOwn γf f0`
give the live form, given `d.db = none → noRecord w` (no removals before the WAL holds a record). -/
theorem rmLiveB_of_law (γf : GName) (WLb : Nat → IProp GF) (w : Perennial.EtcdGrove.Robust.WalAbs) (d : DA) (f0 : Nat)
    (hf0 : ∀ D, d.db = some D → f0 = uint.nat (metaIdx D)) (hdbw : d.db = none → noRecord w) :
    monoNatLbOwn (GF := GF) γf f0 ∗ (□ ∀ j, ⌜Skel.Model.walDurCommitGe (walOf w) j⌝ -∗ WLb j) ⊢
      □ ∀ k, rmLawW (GF := GF) w d k -∗ rmLiveB γf WLb k := by
  iintro ⟨#Hlb, #Hb⟩ !> %k Hl
  iunfold rmLawW at Hl; iunfold rmLawWN at Hl
  icases Hl with ⟨%hf, (⟨%hsy, %hd⟩ | %hF)⟩
  rotate_left
  · exact hF.elim
  cases hdb : d.db with
  | none => exact absurd hsy (not_walSyncedIn_of_nil (hdbw hdb))
  | some D =>
    ihave #Hk := Hb $$ %(rmAt k) %hd
    have hle : uint.nat k ≤ f0 := by rw [hf0 D hdb]; exact hf D hdb
    iunfold rmLiveB
    iframe Hk
    iapply monoNatLbOwn_le (uint.nat k) hle $$ Hlb

/-- The removal law at another data state whose `db` keeps the floor (the WAL unchanged). -/
theorem rmLawW_mono (w : Perennial.EtcdGrove.Robust.WalAbs) (d d' : DA)
    (hfl : ∀ k : Nat, (∀ D : backend.Data, d.db = some D → k ≤ uint.nat (metaIdx D)) →
      ∀ D : backend.Data, d'.db = some D → k ≤ uint.nat (metaIdx D)) (k : w64) :
    rmLawW (GF := GF) w d k ⊢ rmLawW w d' k :=
  rmLawWN_mono (fun _ => iprop(False)) w d d' hfl k

/-- **The live form's floor against `monoNatAuthOwn γf 1 f`**: an index whose file is gone is at most `f`. -/
theorem rmLiveB_floor (γf : GName) (WLb : Nat → IProp GF) (f : Nat) (k : w64) :
    monoNatAuthOwn (GF := GF) γf 1 f -∗ rmLiveB (GF := GF) γf WLb k -∗ ⌜uint.nat k ≤ f⌝ := by
  iintro Hauth Hl
  iunfold rmLiveB at Hl
  icases Hl with ⟨-, #Hlb⟩
  ihave %hv := monoNatLbOwn_valid γf 1 f (uint.nat k) $$ Hauth Hlb
  ipureintro; exact hv.2

end rmlaw

section restB
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (I-B, I-S, I-F, I-W; codex-1 #92 7680952183) **A born member's data directory at rest beside the WAL `w`
with non-return alternative `NR`**: `RestDBR` at `rmLawWN NR w d`. -/
def RestDBN (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (r : Option Nat)
    (NR : Perennial.EtcdGrove.Robust.WalAbs → IProp GF) (w : Perennial.EtcdGrove.Robust.WalAbs)
    (L : GooseLocalGS GF) (d : DA) : IProp GF :=
  RestDBR c img eqD r (rmLawWN NR w d) L d

/-- (I-B, I-S, I-F, I-W; coordinator 2026-12-12 option (A), ledger a2f99606a30 as corrected by e3d5bc7d338) **A born
member's data directory at rest beside the WAL `w`**: `RestDBN` at `NR := False`. -/
def RestDB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (r : Option Nat) (w : Perennial.EtcdGrove.Robust.WalAbs)
    (L : GooseLocalGS GF) (d : DA) : IProp GF :=
  RestDBR c img eqD r (rmLawW w d) L d

theorem RestDBN_false (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (r : Option Nat) (w : Perennial.EtcdGrove.Robust.WalAbs)
    (L : GooseLocalGS GF) (d : DA) :
    RestDBN (G := G) c img eqD r (fun _ => iprop(False)) w L d = RestDB c img eqD r w L d := rfl

/-- **Theorem A's `RestD`** (I-B, I-S, I-F): milestone 1's (not born) or a born member's beside the WAL `w`. -/
def RestDR (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (r : Option Nat) (w : Perennial.EtcdGrove.Robust.WalAbs)
    (L : GooseLocalGS GF) (d : DA) : IProp GF :=
  iprop(RestDU c img L d ∨ RestDB c img eqD r w L d)

/-- Milestone 1's `RestD` is the extended one's first arm. -/
theorem RestDR_of_U (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (r : Option Nat) (w : Perennial.EtcdGrove.Robust.WalAbs)
    (L : GooseLocalGS GF) (d : DA) : RestDU (G := G) c img L d ⊢ RestDR c img eqD r w L d := by
  iintro H; iunfold RestDR; ileft; iexact H

/-- **The extended transfer is the disjunction of milestone 1's and the born arm's** (the boot-only reduction):
whatever the crash's resources `X` (raftcrash's `CrD … ∗ crashed ∗ idIssueCrashStart …`), a transfer of `RestDU`
(milestone 1's, raftcrash's at boot-only) and one of `RestDB` give a transfer of `RestDR`. -/
theorem restTransferD_split (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (r : Option Nat) (w : Perennial.EtcdGrove.Robust.WalAbs)
    (L0 L' : GooseLocalGS GF) (d : DA) (X : IProp GF)
    (hU : ⊢ RestDU (G := G) c img L0 d -∗ X ={⊤}=∗ RestDU c img L' d)
    (hB : ⊢ RestDB (G := G) c img eqD r w L0 d -∗ X ={⊤}=∗ RestDR c img eqD r w L' d) :
    ⊢ RestDR (G := G) c img eqD r w L0 d -∗ X ={⊤}=∗ RestDR c img eqD r w L' d := by
  iintro H HX
  iunfold RestDR at H
  icases H with (H | H)
  · imod hU $$ H HX with H
    iapply RestDR_of_U; iexact H
  · iapply hB $$ H HX

end restB

/-! ## The representation -/

/-- **A row present or not, by a value** (`o = some x`: the row `p x`; `o = none`: the row `q`): what makes a missing
file or directory a value of the state, not an arm. -/
def orow {GF : BundledGFunctors} {α : Type} (o : Option α) (p : α → IProp GF) (q : IProp GF) : IProp GF :=
  match o with
  | some x => p x
  | none => q

@[simp] theorem orow_some {GF : BundledGFunctors} {α : Type} (x : α) (p : α → IProp GF) (q : IProp GF) :
    orow (some x) p q = p x := rfl
@[simp] theorem orow_none {GF : BundledGFunctors} {α : Type} (p : α → IProp GF) (q : IProp GF) :
    orow none p q = q := rfl

instance orow_persistent {GF : BundledGFunctors} {α : Type} (o : Option α) (p : α → IProp GF) (q : IProp GF)
    [∀ x, Persistent (p x)] [Persistent q] : Persistent (orow o p q) := by
  cases o <;> simp only [orow] <;> infer_instance

instance orow_timeless {GF : BundledGFunctors} {α : Type} (o : Option α) (p : α → IProp GF) (q : IProp GF)
    [∀ x, Timeless (p x)] [Timeless q] : Timeless (orow o p q) := by
  cases o <;> simp only [orow] <;> infer_instance

section probeRow
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- (Data/K1 lead 17) A new generation's claim (no entries) with its probe a file or nothing is settled but for it. -/
theorem probeSettled_namesOf (V' : Hist) (hV2 : V'.2 = []) (j : Ino) (N : NameSet)
    (ht : (namesOf V' j N).cur !! go!".touch" = none ∨ ∃ i, (namesOf V' j N).cur !! go!".touch" = some (.file i)) :
    probeSettled j (namesOf V' j N) :=
  probeSettled_of_settled (namesOf_nil_settled V' hV2 j N) ht

/-- The probe's kind, its row kept (Data/K1 lead 17). -/
theorem touchLeft_kindK (L : GooseLocalGS GF) (h : NamesH) :
    touchLeft (hG := ⟨G, Robust.atCtxD L⟩) h ⊢
      ⌜h.cur !! go!".touch" = none ∨ ∃ i, h.cur !! go!".touch" = some (.file i)⌝ ∗ touchLeft (hG := ⟨G, Robust.atCtxD L⟩) h := by
  iintro Ht
  iunfold touchLeft at Ht
  icases Ht with (%ht | ⟨%i, %ht, Hf⟩)
  · isplitr; · ipureintro; exact .inl ht
    iunfold touchLeft; ileft; ipureintro; exact ht
  · isplitr; · ipureintro; exact .inr ⟨i, ht⟩
    iunfold touchLeft; iright; iexists i; iframe Hf; ipureintro; exact ht

end probeRow

section rest
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (I-F; Data/K1 lead 19) The fraction of a spine level's claim the level holds: whole, or half while code probes it. -/
@[reducible] def lvlDq : Bool → DFrac
  | true => DFrac.own (1 : Qp).half
  | false => DFrac.own 1

/-- (I-F; Data/K1 lead 19) The probe leftover a spine level holds: its own, or none while code probes it. -/
@[reducible] def lvlTouch (L : GooseLocalGS GF) (h : NamesH) : Bool → IProp GF
  | true => iprop(emp)
  | false => touchLeft (hG := ⟨G, Robust.atCtxD L⟩) h

/-- (I-F; Data/K1 lead 24, ledger "the mkdir window") **The names a spine level's claim leaves off**: the child's
when the child exists or its link is being made (`pk`), none otherwise. -/
@[reducible] def lvlOff (child : GoString) (o : Option (Ino × NamesH)) : Bool → List GoString
  | false => o.toList.map fun _ => child
  | true => [child]

/-- (I-F; Data/K1 lead 24) **A pending link's facts**: the link claim `h1` on `child` names the child's directory or
nothing as `o` says, and every crash of it leaves that directory or nothing (`mkEnt`'s only entry). (Data/K1 lead
28, addendum 4 (c)) Its names are `child`'s only (`restrictN`), so the history the `mkdir`'s lender gives back
(`mkNames`) is the claim's own (`mkOutN`'s, restricted; `restrictN_insert_self`). (Data/K1 lead 31, ledger "the
pending link's facts hold at the crashes the level's own facts hold") The crashes are those of the guard `G`. -/
def linkPend (j : Ino) (child : GoString) (o : Option (Ino × NamesH)) (h1 : NamesH)
    (G : (Nat → Prop) → Prop := fun _ => True) : Prop :=
  h1.cur !! child = o.map (fun x => Node.dir x.1) ∧
    (∀ K : Nat → Prop, G K → h1.valAfter j K child = none ∨ h1.valAfter j K child = h1.cur !! child) ∧
    restrictN (.only [child]) h1.cur = h1.cur

/-- (I-F; Data/K1 lead 26, ledger "the mkdir window", addendum 4) **A spine level's crash facts at one crash `K`**:
every name but the probe's as it is now, the probe a file or nothing, and only the probe and the child ever named
(`lvlRow`'s facts, `probeSettled` and the names, at one `K`). -/
def lvlFactK (j : Ino) (h : NamesH) (child : GoString) (K : Nat → Prop) : Prop :=
  (∀ b, b ≠ go!".touch" → h.valAfter j K b = h.cur !! b) ∧ touchP (h.valAfter j K) ∧
    ∀ b, (h.valAfter j K b).isSome → b ∈ [go!".touch", child]

/-- `lvlRow`'s facts give the per-crash ones at every crash. -/
theorem lvlFactK_of {j : Ino} {h : NamesH} {child : GoString} (hs : probeSettled j h)
    (hn : ∀ (K : Nat → Prop) b, (h.valAfter j K b).isSome → b ∈ [go!".touch", child]) (K : Nat → Prop) :
    lvlFactK j h child K :=
  ⟨(hs K).1, (hs K).2, hn K⟩

/-- (I-F; Data/K1 lead 27, ledger "the mkdir window", addendum 4) **A level's own facts**: at the top level (`top`,
the data directory: no link above it) `lvlRow`'s facts at every crash; below a link, none (the link above holds them,
per crash, `linkFacts`). -/
@[reducible] def lvlOwnP (j : Ino) (h : NamesH) (child : GoString) : Bool → Prop
  | true => probeSettled j h ∧ ∀ (K : Nat → Prop) b, (h.valAfter j K b).isSome → b ∈ [go!".touch", child]
  | false => True

/-- (I-F; Data/K1 lead 27, addendum 4) **The facts a link claim `hl` holds of the child's level**: when the level
below has a child named `g` (`gc = some g`) and the child `o = some x` exists, at every crash leaving the link naming
`x.1`, the child level's facts at that crash. With `gc = none` (the level below is not an `lvlRow`) nothing. -/
def linkFacts (j : Ino) (child : GoString) (gc : Option GoString) (o : Option (Ino × NamesH)) (hl : NamesH)
    (G : (Nat → Prop) → Prop := fun _ => True) : Prop :=
  ∀ g x, gc = some g → o = some x → ∀ K : Nat → Prop, G K → hl.valAfter j K child = some (.dir x.1) →
    lvlFactK x.1 x.2 g K

theorem linkFacts_none (j : Ino) (child : GoString) (o : Option (Ino × NamesH)) (hl : NamesH)
    {G : (Nat → Prop) → Prop} : linkFacts j child none o hl G := fun _ _ h => by cases h

theorem linkFacts_onone (j : Ino) (child : GoString) (gc : Option GoString) (hl : NamesH)
    {G : (Nat → Prop) → Prop} : linkFacts j child gc none hl G := fun _ _ _ h => by cases h

/-- (Data/K1 lead 31) Facts at every crash are facts at the crashes of any guard. -/
theorem linkPend_guard {j : Ino} {child : GoString} {o : Option (Ino × NamesH)} {h1 : NamesH}
    (hp : linkPend j child o h1) (G : (Nat → Prop) → Prop) : linkPend j child o h1 G :=
  ⟨hp.1, fun K _ => hp.2.1 K trivial, hp.2.2⟩

/-- (Data/K1 lead 31) A guard that holds at every crash is no guard. -/
theorem linkPend_unguard {j : Ino} {child : GoString} {o : Option (Ino × NamesH)} {h1 : NamesH}
    {G : (Nat → Prop) → Prop} (hp : linkPend j child o h1 G) (hG : ∀ K, G K) : linkPend j child o h1 :=
  ⟨hp.1, fun K _ => hp.2.1 K (hG K), hp.2.2⟩

theorem linkFacts_unguard {j : Ino} {child : GoString} {gc : Option GoString} {o : Option (Ino × NamesH)}
    {hl : NamesH} {G : (Nat → Prop) → Prop} (hf : linkFacts j child gc o hl G) (hG : ∀ K, G K) :
    linkFacts j child gc o hl := fun g x e1 e2 K _ hK => hf g x e1 e2 K (hG K) hK

/-- (I-F; Data/K1 lead 31, ledger "the pending link's facts hold at the crashes the level's own facts hold") **The
history a level's claim is at**: the level's whole history `h`, or, while its child link is pending (`pk`), its
restriction off the child (the claim `.except [child]`; the link claim is the other part). -/
@[reducible] def lvlH (j : Ino) (h : NamesH) (child : GoString) : Bool → NamesH
  | false => h
  | true => h.restrict j (.except [child])

/-- (I-F; Data/K1 lead 27, addendum 4) **The durable link's copy holding the child level's facts** (persistent): a
discarded copy of the link's `.only [child]` claim with `linkFacts` (nothing when `gc = none`). -/
def linkCopy (L : GooseLocalGS GF) (j : Ino) (child : GoString) (gc : Option GoString) (x : Ino × NamesH) :
    IProp GF :=
  match gc with
  | none => iprop(emp)
  | some _ => iprop(∃ hl : NamesH, ⌜linkFacts j child gc (some x) hl⌝ ∗
      osNames (L := Robust.atCtxD L) j (.only [child]) DFrac.discard hl)

/-- A discarded claim at a generation's context is persistent (`osNames_discard_persistent` at `atCtxD L`). -/
instance osNames_atCtxD_discard_persistent (L : GooseLocalGS GF) (j : Ino) (N : NameSet) (h : NamesH) :
    Persistent (osNames (L := Robust.atCtxD L) j N DFrac.discard h) := by
  unfold osNames; split
  · infer_instance
  · unfold gElem; letI := (gooseOsGS (L := Robust.atCtxD L)).osAllG; infer_instance

instance linkCopy_persistent (L : GooseLocalGS GF) (j : Ino) (child : GoString) (gc : Option GoString)
    (x : Ino × NamesH) : Persistent (linkCopy L j child gc x) := by
  cases gc <;> simp only [linkCopy] <;> infer_instance

/-- (I-F; Data/K1 lead 30, ledger "the member path's fraction") **The own fraction a durable link keeps** (`kq = some
q`): the link claim `.only [child]` at `own q`, naming the child `x.1` (the half `osNames_fresh_dur` returns, or a
committed link claim's other half); nothing at `kq = none`. The store lends part of it to code as a path
(`osPathS_root`, `osPathS_child`). -/
def linkKeep (L : GooseLocalGS GF) (j : Ino) (child : GoString) (kq : Option Qp) (x : Ino × NamesH) : IProp GF :=
  orow kq (fun q => iprop(∃ hl : NamesH, ⌜hl.cur !! child = some (.dir x.1)⌝ ∗
      osNames (L := Robust.atCtxD L) j (.only [child]) (DFrac.own q) hl)) iprop(emp)

omit raftAsm in
/-- A kept fraction from a claim naming the child, at a fraction value `kq` that is `some q`. -/
theorem linkKeep_intro (L : GooseLocalGS GF) (j : Ino) (child : GoString) {kq : Option Qp} {q : Qp}
    (hq : kq = some q) (x : Ino × NamesH) (hl : NamesH) (hc : hl.cur !! child = some (.dir x.1)) :
    osNames (L := Robust.atCtxD L) j (.only [child]) (DFrac.own q) hl ⊢ linkKeep L j child kq x := by
  subst hq
  iintro H
  simp only [linkKeep, orow_some]
  iexists hl
  iframe H
  ipureintro; exact hc

omit raftAsm in
@[simp] theorem linkKeep_none (L : GooseLocalGS GF) (j : Ino) (child : GoString) (x : Ino × NamesH) :
    linkKeep L j child none x = iprop(emp) := rfl

/-- (I-F; Data/K1 lead 24, ledger "the mkdir window") **A spine level's link to its child**: durable when the child
exists (`osSpineDur`, `pk = false`), or, while `TouchDirAll` makes the child (`pk`, the mkdir window), half of
the level's `.only [child]` claim at some `h1` (code holds the other half, so agrees on `h1`), with `linkPend`
(Data/K1 lead 31: at the crashes where the level's own facts, at its whole history `h`, hold).
(Data/K1 lead 27, addendum 4) The link holds the child level's crash facts per crash (`linkFacts`): in the pending
claim `h1`, and at rest in a discarded copy of the durable claim (`linkCopy`). -/
def lvlLink (L : GooseLocalGS GF) (j : Ino) (h : NamesH) (child : GoString) (o : Option (Ino × NamesH))
    (gc : Option GoString) (kq : Option Qp := none) : Bool → IProp GF
  | false => letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; orow o (fun x =>
      iprop(osSpineDur (hG := ⟨G, Robust.atCtxD L⟩) j [child] x.1 ∗ linkCopy L j child gc x ∗
        linkKeep L j child kq x)) iprop(emp)
  | true => iprop(∃ h1 : NamesH, ⌜linkPend j child o h1 (lvlFactK j h child) ∧
        linkFacts j child gc o h1 (lvlFactK j h child)⌝ ∗
      osNames (L := Robust.atCtxD L) j (.only [child]) (DFrac.own (1 : Qp).half) h1)

/-- (I-F; coordinator 2026-12-12, option (ii)) **One level of the data directory's spine at rest**: the directory `j`
with its whole claim `h` but the child's name when the child `o` exists (the durable link to it, `osSpineDur j [child]`,
holds that name), settled but for its probe name (`probeSettled`, Data/K1 lead 17), its probe leftover, only `.touch` and `child` ever named in it, and the child absent when
`o = none`. The spine's depth is the value `o` (the child's directory and claim, or none): a level exists exactly when
the level above names it. (Data/K1 lead 19, ledger "the born store's probe window") While code probes the level
(`w`), the level holds half its claim at the claim `h` now and no probe leftover: code holds the other half and the
leftover (`tmpEnt`), and each probe step keeps the pure facts (`touchOk`, `probeSettled_step`). (Data/K1 lead 24,
ledger "the mkdir window") While `TouchDirAll` makes the child (`pk`), the claim is off the child's name and the link
is pending (`lvlLink`): half the `.only [child]` claim, the other half code's. (Data/K1 lead 27, addendum 4) The
settledness and names are the level's own only at the top (`top`); a level below a link has them per crash in the
link above (`linkFacts`), which holds them of the child (`gc`: the child level's own child name). (Data/K1 lead 30,
ledger "the member path's fraction") The durable link keeps an own fraction `kq` of its claim (`linkKeep`). (Data/K1
lead 31) While the link is pending, `h` is the level's whole history and the claim is at its restriction (`lvlH`). -/
def lvlRow (L : GooseLocalGS GF) (j : Ino) (h : NamesH) (child : GoString) (o : Option (Ino × NamesH))
    (w : Bool := false) (pk : Bool := false) (top : Bool := true) (gc : Option GoString := none)
    (kq : Option Qp := none) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(⌜lvlOwnP j h child top ∧ (o = none → h.cur !! child = none)⌝ ∗
    osNames (L := Robust.atCtxD L) j (.except (lvlOff child o pk)) (lvlDq w) (lvlH j h child pk) ∗
    lvlTouch L h w ∗
    lvlLink L j h child o gc kq pk)

/-- (I-F; Data/K1 step 4) **A claim's names settled below the commit bound `n`**: a crash keeping every entry below
`n` leaves each name as it is now (`namesSettled` at `n = 0`; M1's `settledBelowU`, restated here). The snapshot
directory's claim on `db` after a durable removal is settled only below the fsync's bound. -/
def settledLb (j : Ino) (h : NamesH) (n : Nat) : Prop :=
  ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ h.ents → y < n → K y) → ∀ b, h.valAfter j K b = h.cur !! b

theorem settledLb_of_settled {j : Ino} {h : NamesH} (hs : namesSettled j h) (n : Nat) : settledLb j h n :=
  fun K _ b => hs K b

theorem settledLb_zero {j : Ino} {h : NamesH} (hs : settledLb j h 0) : namesSettled j h :=
  fun K b => hs K (fun _ _ _ _ hy => absurd hy (Nat.not_lt_zero _)) b

/-- (I-F; Data/K1 step 4) **`removeBackendDurably`'s window on the claim of `db`**: the claim `hw` the unlink's outcome
left (M1's `rmOutHoU js i hs0 o`: `rmWinH_rmOut`) keeps the entries of the claim `hs0` before it, and every crash of it
finds `db` as a crash of `hs0` does, or gone. -/
def rmWinH (js : Ino) (hs0 hw : NamesH) : Prop :=
  (∀ xe ∈ hs0.ents, xe ∈ hw.ents) ∧
    ∀ K : Nat → Prop, hw.valAfter js K go!"db" = hs0.valAfter js K go!"db" ∨ hw.valAfter js K go!"db" = none

theorem rmWinH_refl (js : Ino) (hs0 : NamesH) : rmWinH js hs0 hs0 :=
  ⟨fun _ h => h, fun _ => .inl rfl⟩

/-- (I-F; Data/K1 step 4; the value, not an arm) **The claim on the snapshot directory's `db` in the rest arm, at the
window value `u`**: the whole claim at `hs0` (`u = none`), or, while `removeBackendDurably` runs (`u = some hw`), the
half the store kept, at the claim `hw` the unlink's outcome left (`rmWinH`; code holds the other half, lent at the call
and given back with the fsync's bound). -/
def rmWinRow (L : GooseLocalGS GF) (js : Ino) (hs0 : NamesH) (u : Option NamesH) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  orow u (fun hw => iprop(⌜rmWinH js hs0 hw⌝ ∗ osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hw))
    (osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own 1) hs0)

/-- (I-F; Data/K1 step 4) **The commit bound a settled-below claim is read at**: `0`, or a commit lower bound. -/
def commitLbOr (L : GooseLocalGS GF) (n : Nat) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(⌜n = 0⌝ ∨ osCommitLb (L := Robust.atCtxD L) n)

instance commitLbOr_persistent (L : GooseLocalGS GF) (n : Nat) : Persistent (commitLbOr L n) := by
  unfold commitLbOr; infer_instance

/-- (I-B, I-F; ledger a2f99606a30 item 3, 42423a0f48c) **The snapshot directory's `db` at the data's `db`, its image row
at the boot-window guard `o`**: no file at `d.db = none`, else a settled bolt file (what a crash leaves of a backend,
`fileHoldsMDurCI`) with the image row `dbCertP c.γ o d.prov` (`o` is `noRecord w` at rest beside the WAL `w`,
`dbRowW`; the data's bit open in the born store). -/
def dbRowP (c : DataNU) (o : Prop) (L : GooseLocalGS GF) (hs : NamesH) (d : DA) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  orow d.db (fun D => iprop(∃ i : Ino, ⌜hs.cur !! go!"db" = some (.file i)⌝ ∗ bbolt.fileHoldsMDurCI i D ∗
      dbCertP c.γ o d.prov D))
    iprop(⌜hs.cur !! go!"db" = none⌝)

/-- (I-B, I-F; ledger a2f99606a30 item 3) **The snapshot directory's `db` at rest beside the WAL `w`**: `dbRowP` at
`noRecord w` (the image row `dbCertAt c.γ w d.prov`). -/
def dbRowW (c : DataNU) (w : Perennial.EtcdGrove.Robust.WalAbs) (L : GooseLocalGS GF) (hs : NamesH) (d : DA) :
    IProp GF :=
  dbRowP c (noRecord w) L hs d

/-- (I-F; Data/K1 lead 19) **The data root's call permission before a snapshot directory exists**: whole, or (`some q`,
while code probes a level with the fraction `q` lent) the rest of it. (Data/K1 lead 20) The rest is nothing when the
whole is lent (`q = 1`: `TouchDirAll`'s `mkdir` of a missing member directory takes the whole permission). -/
@[reducible] def rootPermW (L : GooseLocalGS GF) (R : Roots) (dd : GoString) : Option Qp → IProp GF
  | none => osCallPerm (L := Robust.atCtxD L) (callKey R dd) 1
  | some q => iprop(⌜q = 1⌝ ∨ ∃ qs : Qp, ⌜qs + q = 1⌝ ∗ osCallPerm (L := Robust.atCtxD L) (callKey R dd) qs)

/-- (I-F) **The data root's rights at rest at the snapshot directory `os`**: `dataRootU`'s, the root's whole call
permission before the snapshot directory exists, its durable spine after. (Data/K1 lead 25, ledger "the mkdir window",
addendum 3) The root's path whole, or half while the member link is pending (`pk`: `TouchDirAll`'s `.absent` takes
the parent's path at an own fraction). -/
def dataRootW (c : DataNU) (L : GooseLocalGS GF) (R : Roots) (os : Option (Ino × NamesH)) (q : Option Qp := none)
    (pk : Bool := false) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(osInv (L := Robust.atCtxD L) ∗ osAboveInv (L := Robust.atCtxD L) ∗ osSharedInv (L := Robust.atCtxD L) R ∗
    ∃ jd : Ino, osPathS (L := Robust.atCtxD L) R c.dd (lvlDq pk) jd ∗
      orow os (fun s => osSpineDur jd [go!"member", go!"snap"] s.1) (rootPermW L R c.dd q))

/-- (I-F; Data/K1 step 4, lead 8) **No removal window**: the window guard of the directory at rest (`RestDBw`) -- the
claim on `db` whole (`u = none`) at every snapshot directory. -/
def noWin (s : Ino × NamesH) (u : Option NamesH) : Prop := u = none

/-- (I-F; Data/K1 lead 19) **A probe window's value**: the level probed (`false`: the data directory, `true`: the member
directory), its claim now, the call-permission fraction lent, the level's directory, and whether its child exists. -/
abbrev ProbeW : Type := Bool × NamesH × Qp × Ino × Bool

/-- (I-F; Data/K1 lead 19) **Whether code probes the level `m`** (`false`: the data directory, `true`: the member
directory) at the probe window `P` (`none`, or `some (m, h, q)`: the level `m`, its claim `h` now, the call-permission
fraction `q` lent). -/
@[reducible] def probeAt (P : Option ProbeW) (m : Bool) : Bool :=
  match P with
  | some x => x.1 == m
  | none => false

/-- (I-F; Data/K1 lead 24, ledger "the mkdir window") **A link window's value**: the level whose child's link
`TouchDirAll` is making (`false`: the data directory's `member`, `true`: the member directory's `snap`). The link
claim's history is not in it: code's half of the claim agrees with the level's. (Data/K1 lead 29, ledger "the snap
link window") With, at the snap level, the new directory and its claim now once the `mkdir` made it (the member
level's new directory is `om`). -/
abbrev LinkW : Type := Bool × Option (Ino × NamesH)

/-- (I-F; Data/K1 lead 24) Whether the level `m`'s child link is pending at the link window `Kw`. -/
@[reducible] def linkAt (Kw : Option LinkW) (m : Bool) : Bool :=
  match Kw with
  | some x => x.1 == m
  | none => false

/-- (I-F; Data/K1 lead 29, ledger "the snap link window") **The snapshot directory being made** at the link window
`Kw`: the new directory of a pending `snap` link, once made. -/
@[reducible] def linkNew (Kw : Option LinkW) : Option (Ino × NamesH) :=
  match Kw with
  | some (true, o) => o
  | _ => none

/-- (I-F; Data/K1 lead 29) **The member level's child value**: the snapshot directory being made, else the snapshot
row's `os`. -/
@[reducible] def snapOf (os : Option (Ino × NamesH)) (K : Option LinkW) : Option (Ino × NamesH) :=
  match linkNew K with
  | some x => some x
  | none => os

/-- (I-F; Data/K1 lead 29) **The member level's child level's own child name**: `db` while the `snap` link is pending
(the new directory's per-crash facts, `lvlFactK … db`, in the pending link), none otherwise. -/
@[reducible] def snapGc (Kw : Option LinkW) : Option GoString :=
  match Kw with
  | some (true, _) => some go!"db"
  | _ => none

@[simp] theorem linkNew_none : linkNew none = none := rfl
@[simp] theorem snapOf_none (os : Option (Ino × NamesH)) : snapOf os none = os := rfl
@[simp] theorem snapGc_none : snapGc none = none := rfl
@[simp] theorem linkAt_none (m : Bool) : linkAt none m = false := rfl
@[simp] theorem linkNew_false (o : Option (Ino × NamesH)) : linkNew (some (false, o)) = none := rfl
@[simp] theorem linkNew_true (o : Option (Ino × NamesH)) : linkNew (some (true, o)) = o := rfl
@[simp] theorem snapGc_true (o : Option (Ino × NamesH)) : snapGc (some (true, o)) = some go!"db" := rfl
@[simp] theorem snapOf_none_true (o : Option (Ino × NamesH)) : snapOf none (some (true, o)) = o := by
  cases o <;> rfl
@[simp] theorem snapOf_false (os o : Option (Ino × NamesH)) : snapOf os (some (false, o)) = os := rfl
@[simp] theorem snapGc_false (o : Option (Ino × NamesH)) : snapGc (some (false, o)) = none := rfl

theorem snapOf_of_linkAt {K : Option LinkW} (h : linkAt K true = false) (os : Option (Ino × NamesH)) :
    snapOf os K = os := by
  rcases K with _ | ⟨_ | _, o⟩
  · rfl
  · rfl
  · exact absurd h (by simp)

theorem snapGc_of_linkAt {K : Option LinkW} (h : linkAt K true = false) : snapGc K = none := by
  rcases K with _ | ⟨_ | _, o⟩
  · rfl
  · rfl
  · exact absurd h (by simp)

/-- (I-F; Data/K1 lead 19) **The probe window agrees with the spine**: the probed level (`x.1`) is the directory
`x.2.2.2.1` with the claim `x.2.1`, its child present exactly when `x.2.2.2.2` (so code knows the level's names), and a
probed member directory exists. (Data/K1 lead 25, ledger "the mkdir window", addendum 2) **The link window agrees with
the spine**: while the member link is pending (`linkAt K false`) there is no snapshot directory (a crash may take the
member directory away, which is sound only with no backend and no image below it, `hne`). (Data/K1 lead 30, ledger
"the snap link window" item 2) While the snapshot link is pending (`linkAt K true`) there is no snapshot row yet
(`os = none`: the new directory is the member level's child value `snapOf os K`), the member directory exists, and no
level is probed. -/
def probeAgree (P : Option ProbeW) (jd : Ino) (hd : NamesH) (om os : Option (Ino × NamesH))
    (K : Option LinkW := none) : Prop :=
  (∀ x, P = some x → (x.1 = false → hd = x.2.1 ∧ jd = x.2.2.2.1 ∧ om.isSome = x.2.2.2.2) ∧
    (x.1 = true → om = some (x.2.2.2.1, x.2.1) ∧ os.isSome = x.2.2.2.2)) ∧
  (linkAt K false = true → os = none) ∧ (linkAt K true = true → os = none ∧ om ≠ none ∧ P = none)

/-- (I-F; Data/K1 lead 19) The call-permission fraction the probe window `P` lent. -/
@[reducible] def probeQ (P : Option ProbeW) : Option Qp :=
  match P with
  | some x => some x.2.2.1
  | none => none

/-- (I-F; Data/K1 lead 24) The data root's call-permission fraction lent: whole in a link window (`TouchDirAll`'s
`mkdir` takes it), else the probe window's. -/
@[reducible] def winQ (P : Option ProbeW) (Kw : Option LinkW) : Option Qp :=
  match Kw with
  | some _ => some 1
  | none => probeQ P

/-- (I-F; Data/K1 lead 30, ledger "the member path's fraction") **The own fraction of the durable `member` link the
data level keeps**: none once the snapshot directory exists (its row's `dirR` path holds it); before, half, or a
quarter in the snap link window (the other quarter lent to code as the parent path of `snap`). -/
@[reducible] def memberKq (os : Option (Ino × NamesH)) (K : Option LinkW) : Option Qp :=
  match os with
  | some _ => none
  | none => some (if linkAt K true then (1 : Qp).half.half else (1 : Qp).half)

omit raftAsm in
@[simp] theorem memberKq_some (s : Ino × NamesH) (K : Option LinkW) : memberKq (some s) K = none := rfl
omit raftAsm in
@[simp] theorem memberKq_none_none : memberKq none none = some (1 : Qp).half := rfl

@[simp] theorem probeAt_none (m : Bool) : probeAt none m = false := rfl

theorem probeAgree_none (jd : Ino) (hd : NamesH) (om os : Option (Ino × NamesH)) : probeAgree none jd hd om os :=
  ⟨fun _ h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩

/-- (I-F, I-B, I-S; see the module docstring; ledger a2f99606a30 as corrected by e3d5bc7d338, 42423a0f48c) **The data
directory in generation `L`, at the image row's boot-window guard `o`, the removal window's guard `W` (on the snapshot
directory and the window value) and the removal row `Rm`** (`RestDBw`: at rest beside the WAL `w`, `o = noRecord w`,
no window (`W = noWin`), `Rm = rmLawW w d`; the
born store's `rest` arm: the data's stage in the window, the removal window only at the boot rest, the removal law's
live form). (Data/K1 step 4) The claim on `db` is settled below a commit bound (`settledLb`, `commitLbOr`: a durable
removal leaves its unlink logged and committed) and, while `removeBackendDurably` runs, half lent at the window value
`u` (`rmWinRow`). The spine's depth is the pair of values `om` (the member directory) and
`os` (the snapshot directory), with `os` only below an existing `om` and existing whenever `d` holds a backend or a
received image (I-F: every backend and image lives in `member/snap`). -/
def RestDBwP (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF)
    (L : GooseLocalGS GF) (d : DA) (P : Option ProbeW := none) (K : Option LinkW := none)
    (S : Option (Ino × NamesH) := none) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(⌜d.pend = .none ∧ d.ren = .none⌝ ∗
    (∃ (R : Roots) (jd : Ino) (hd : NamesH) (om os : Option (Ino × NamesH)) (M : GMap w64 backend.Data)
        (E : GMap w64 Unit),
      ⌜(c.dd, jd) ∈ R ∧ (om = none → os = none) ∧ ((d.db ≠ none ∨ d.snaps ≠ ∅) → os ≠ none) ∧
        (∀ (j : Nat) (D' : backend.Data), d.snaps !! j = some D' →
          ∃ (k : w64) (D'' : backend.Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D') ∧
        probeAgree P jd hd om os K⌝ ∗
      lvlRow L jd hd go!"member" om (probeAt P false) (linkAt K false) true (some go!"snap") (memberKq os K) ∗
      orow om (fun m => lvlRow L m.1 m.2 go!"snap" (snapOf os K) (probeAt P true) (linkAt K true) false (snapGc K))
        iprop(emp) ∗
      orow os (fun s => iprop(∃ (u : Option NamesH) (n : Nat), ⌜W s u ∧ settledLb s.1 s.2 n⌝ ∗
          commitLbOr L n ∗ osSpineDur jd [go!"member", go!"snap"] s.1 ∗
          Robust.dataSnapCall L (c.toN R) ∗
          rmWinRow L s.1 s.2 u ∗ dbRowP c o L s.2 d ∗
          snapCrash.rawRow S R (config.snapDirOf c.dd) c.γsd (img L) Rm M E))
        iprop(⌜M = ∅ ∧ E = ∅ ∧ ∀ s, W s none⌝ ∗ ghostMapAuth c.γsd 1 (∅ : GMap w64 Unit) ∗
          orow (linkNew K) (fun x => iprop(⌜x.2.cur !! go!"db" = none⌝ ∗
              osNames (L := Robust.atCtxD L) x.1 (.except []) (DFrac.own (1 : Qp).half) x.2))
            iprop(emp)) ∗
      dataRootW c L R os (winQ P K) (linkAt K false)) ∗
    idPfxInv (hG := ⟨G, Robust.atCtxD L⟩) c.gen c.pfx)

/-- (I-F, I-B, I-S; codex-1 #92 7680952183) **The data directory at rest in generation `L`, beside the WAL `w`
with non-return alternative `NR`**: `RestDBwP` at `noRecord w` and `rmLawWN NR w d`. -/
def RestDBwN (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (NR : Perennial.EtcdGrove.Robust.WalAbs → IProp GF)
    (w : Perennial.EtcdGrove.Robust.WalAbs) (L : GooseLocalGS GF) (d : DA) :
    IProp GF :=
  RestDBwP c img eqD (noRecord w) noWin (rmLawWN NR w d) L d

/-- (I-F, I-B, I-S; ledger a2f99606a30 as corrected by e3d5bc7d338) **The data directory at rest in generation `L`,
beside the WAL `w`**: `RestDBwN` at `NR := False`. -/
def RestDBw (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (w : Perennial.EtcdGrove.Robust.WalAbs) (L : GooseLocalGS GF) (d : DA) :
    IProp GF :=
  RestDBwP c img eqD (noRecord w) noWin (rmLawW w d) L d

/-- (I-S; WAL lead 60, ledger "The floor registry's carry") **The member's floor at rest beside the WAL `w`**: the floor
`γf0` retired at the crash that left `d` (or the first rest's zero floor), with the positive-WAL evidence of `w`, and the
member's registry (`c.γr`) at it. Global ghost state only: the same at every generation. -/
def floorRestW [hG : HeapGS HasLC.hasLC GF] (c : DataNU) (w : Perennial.EtcdGrove.Robust.WalAbs) (d : DA) :
    IProp GF :=
  iprop(∃ γf0 : GName, floorRet γf0 d (walSyncedIn (walOf w)) ∗ floorReg c.γr c.γsd γf0)

/-- (I-S; T3 `NR` floor carry) **The member's floor at rest beside `w` with non-return alternative `NR`**:
either the clean retired floor with `walSyncedIn (walOf w)`, or the retired floor at `True` backed by `NR w`
(which at restart already accompanies `¬ noRecord w`, and on fresh paths is refuted by linear `Hfa`). -/
def floorRestWN [hG : HeapGS HasLC.hasLC GF] (c : DataNU)
    (NR : Perennial.EtcdGrove.Robust.WalAbs → IProp GF)
    (w : Perennial.EtcdGrove.Robust.WalAbs) (d : DA) : IProp GF :=
  iprop(∃ γf0 : GName,
    (floorRet γf0 d (walSyncedIn (walOf w)) ∨ (floorRet γf0 d True ∗ NR w)) ∗
    floorReg c.γr c.γsd γf0)

/-- (I-F, I-B, I-S; WAL lead 60) **The data directory at rest with the member's floor**: `RestDBw` and `floorRestW`. -/
def RestDBwF (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (w : Perennial.EtcdGrove.Robust.WalAbs) (L : GooseLocalGS GF) (d : DA) :
    IProp GF :=
  iprop(RestDBw c img eqD w L d ∗ floorRestW (hG := ⟨G, Robust.atCtxD L⟩) c w d)

/-- (I-F, I-B, I-S; T3 `W*` + floor) **The data directory at rest with `NR` and the member's floor**:
`RestDBwN ... NR` and `floorRestWN ... NR`. The member's rest form (`RealRowsLinked`'s `RestD`). -/
def RestDBwFN (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (NR : Perennial.EtcdGrove.Robust.WalAbs → IProp GF)
    (w : Perennial.EtcdGrove.Robust.WalAbs) (L : GooseLocalGS GF) (d : DA) : IProp GF :=
  iprop(RestDBwN c img eqD NR w L d ∗ floorRestWN (hG := ⟨G, Robust.atCtxD L⟩) c NR w d)

/-- (I-S; WAL lead 60) **The crash results' packaging**: the data at rest in generation `L'`, the floor `γf` retired
beside the crashed WAL `w'` (at its positive-WAL evidence), and the registry the crash law took back at `γf` (both
global ghost state, stated at the crashed generation `L`) form `RestDBwF` at `L'`. -/
theorem restDBwF_pack (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (w' : Perennial.EtcdGrove.Robust.WalAbs) (L L' : GooseLocalGS GF)
    (d' : DA) (γf : GName) :
    RestDBw c img eqD w' L' d' ∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
        iprop(floorRet γf d' (walSyncedIn (walOf w')) ∗ floorReg c.γr c.γsd γf)) ⊢
      RestDBwF c img eqD w' L' d' := by
  iintro ⟨HR, Hret, Hreg⟩
  iunfold RestDBwF
  iframe HR
  iapply (show (letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; floorRestW c w' d') ⊢
    floorRestW (hG := ⟨G, Robust.atCtxD L'⟩) c w' d' from .rfl)
  iunfold floorRestW
  iexists γf
  iframe Hret Hreg

/-- **`restDBwF_pack` for `RestDBwFN`**: packages `RestDBwN` with either the synced retired floor or
`floorRet γf d' True ∗ NR w'` and the registry `floorReg`. -/
theorem restDBwFN_pack (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (NR : Perennial.EtcdGrove.Robust.WalAbs → IProp GF)
    (w' : Perennial.EtcdGrove.Robust.WalAbs) (L L' : GooseLocalGS GF)
    (d' : DA) (γf : GName) :
    RestDBwN c img eqD NR w' L' d' ∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
        iprop((floorRet γf d' (walSyncedIn (walOf w')) ∨ (floorRet γf d' True ∗ NR w')) ∗
          floorReg c.γr c.γsd γf)) ⊢
      RestDBwFN c img eqD NR w' L' d' := by
  iintro ⟨HR, Hret, Hreg⟩
  iunfold RestDBwFN
  iframe HR
  iapply (show (letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; floorRestWN c NR w' d') ⊢
    floorRestWN (hG := ⟨G, Robust.atCtxD L'⟩) c NR w' d' from .rfl)
  iunfold floorRestWN
  iexists γf
  iframe Hret Hreg

theorem RestDBwN_false (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (w : Perennial.EtcdGrove.Robust.WalAbs) (L : GooseLocalGS GF) (d : DA) :
    RestDBwN (G := G) c img eqD (fun _ => iprop(False)) w L d = RestDBw c img eqD w L d := rfl

/-- Lift clean `RestDBw` to `RestDBwN NR` for any `NR`. -/
theorem RestDBw_to_N (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (NR : Perennial.EtcdGrove.Robust.WalAbs → IProp GF)
    (w : Perennial.EtcdGrove.Robust.WalAbs) (L : GooseLocalGS GF) (d : DA) :
    RestDBw (G := G) c img eqD w L d ⊢ RestDBwN (G := G) c img eqD NR w L d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro H
  iunfold RestDBw at H; iunfold RestDBwN
  iunfold RestDBwP at H; iunfold RestDBwP
  icases H with ⟨%hpr, ⟨%R, %jd, %hd, %om, %os, %M, %E, %hf, Hl0, Hl1, Hos, Hroot⟩, #Hid⟩
  isplitr; · ipureintro; exact hpr
  iframe Hid
  iexists R, jd, hd, om, os, M, E
  isplitr; · ipureintro; exact hf
  iframe Hl0 Hl1 Hroot
  cases os with
  | none =>
    isimp only [orow_none] at Hos
    isimp only [orow_none]
    iexact Hos
  | some s =>
    isimp only [orow_some] at Hos
    isimp only [orow_some]
    icases Hos with ⟨%u, %n, %hW, Hcl, Hsp, Hsc, Hrm, Hdb, Hraw⟩
    iexists u, n
    isplitr; · ipureintro; exact hW
    iframe Hcl Hsp Hsc Hrm Hdb
    iapply snapCrash.rawRow_monoRm none R (config.snapDirOf c.dd) c.γsd (img L) (rmLawW w d) (rmLawWN NR w d) M E $$ [] Hraw
    iintro !> %k Hk
    iunfold rmLawW at Hk; iunfold rmLawWN at Hk; iunfold rmLawWN
    icases Hk with ⟨%h1, (%h2 | %hF)⟩
    · isplitr; · ipureintro; exact h1
      ileft; ipureintro; exact h2
    · exact hF.elim

/-- Lift clean `RestDBwF` to `RestDBwFN NR` for any `NR`. -/
theorem RestDBwF_to_N (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (NR : Perennial.EtcdGrove.Robust.WalAbs → IProp GF)
    (w : Perennial.EtcdGrove.Robust.WalAbs) (L : GooseLocalGS GF) (d : DA) :
    RestDBwF (G := G) c img eqD w L d ⊢ RestDBwFN (G := G) c img eqD NR w L d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro H
  iunfold RestDBwF at H; iunfold RestDBwFN
  icases H with ⟨Hr, Hfl⟩
  isplitl [Hr]
  · iapply RestDBw_to_N $$ Hr
  iunfold floorRestW at Hfl; iunfold floorRestWN
  icases Hfl with ⟨%γf0, Hret, Hreg⟩
  iexists γf0; iframe Hreg; ileft; iexact Hret

/-- Strip `NR` from `RestDBwFN` using any linear frame `P` that refutes `NR w` (e.g. `monoNatAuthOwn (c.tornF id) 1 0`
on fresh paths), returning `P` intact alongside clean `RestDBwF`. -/
theorem RestDBwFN_strip (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (NR : Perennial.EtcdGrove.Robust.WalAbs → IProp GF)
    (w : Perennial.EtcdGrove.Robust.WalAbs) (L : GooseLocalGS GF) (d : DA) (P : IProp GF)
    (hRef : P ∗ NR w ⊢ False) :
    P ∗ RestDBwFN (G := G) c img eqD NR w L d ⊢ P ∗ RestDBwF (G := G) c img eqD w L d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨HP, H⟩
  iunfold RestDBwFN at H
  icases H with ⟨Hr, Hfl⟩
  iunfold floorRestWN at Hfl
  icases Hfl with ⟨%γf0, (Hret | ⟨-, Hnr⟩), Hreg⟩
  rotate_left
  · iexfalso; iapply hRef $$ [$HP $Hnr]
  iunfold RestDBwN at Hr; iunfold RestDBwP at Hr
  icases Hr with ⟨%hpr, ⟨%R, %jd, %hd, %om, %os, %M, %E, %hf, Hl0, Hl1, Hos, Hroot⟩, #Hid⟩
  cases os with
  | none =>
    isimp only [orow_none] at Hos
    iframe HP
    iunfold RestDBwF
    isplitr [Hret Hreg]
    · iunfold RestDBw; iunfold RestDBwP
      isplitr; · ipureintro; exact hpr
      iframe Hid
      iexists R, jd, hd, om, none, M, E
      isplitr; · ipureintro; exact hf
      iframe Hl0 Hl1 Hroot
      isimp only [orow_none]
      iexact Hos
    · iunfold floorRestW
      iexists γf0; iframe Hret Hreg
  | some s =>
    isimp only [orow_some] at Hos
    icases Hos with ⟨%u, %n, %hW, Hcl, Hsp, Hsc, Hrm, Hdb, Hraw⟩
    icases snapCrash.snapDirRawM_monoRmF R (config.snapDirOf c.dd) c.γsd (img L)
        (rmLawWN NR w d) (rmLawW w d) M E P $$ [] HP Hraw with ⟨HP, Hraw⟩
    · iintro !> %k HP Hk
      iunfold rmLawWN at Hk
      icases Hk with ⟨%h1, (%h2 | Hnr)⟩
      · iframe HP
        iunfold rmLawW; iunfold rmLawWN
        isplitr; · ipureintro; exact h1
        ileft; ipureintro; exact h2
      · iexfalso; iapply hRef $$ [$HP $Hnr]
    iframe HP
    iunfold RestDBwF
    isplitr [Hret Hreg]
    · iunfold RestDBw; iunfold RestDBwP
      isplitr; · ipureintro; exact hpr
      iframe Hid
      iexists R, jd, hd, om, some s, M, E
      isplitr; · ipureintro; exact hf
      iframe Hl0 Hl1 Hroot
      isimp only [orow_some]
      iexists u, n
      isplitr; · ipureintro; exact hW
      iframe Hcl Hsp Hsc Hrm Hdb Hraw
    · iunfold floorRestW
      iexists γf0; iframe Hret Hreg

/-- (I-F) **Without a snapshot directory, the data holds no backend and no image.** -/
theorem RestDBw_noSnap (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (w : Perennial.EtcdGrove.Robust.WalAbs) (L : GooseLocalGS GF) (d : DA)
    (os : Option (Ino × NamesH)) (hos : os = none) (h : (d.db ≠ none ∨ d.snaps ≠ ∅) → os ≠ none) :
    d.db = none ∧ d.snaps = ∅ := by
  by_cases h1 : d.db = none
  · by_cases h2 : d.snaps = ∅
    · exact ⟨h1, h2⟩
    · exact absurd hos (h (.inr h2))
  · exact absurd hos (h (.inl h1))

end rest

end Skel
end etcd_dist
end EtcdGrove
end Perennial
