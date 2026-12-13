/- I-S, I-L. Consume the guarded sync result of the backend that supplied the snapshot. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentInstall
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SnapOwnSynced
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBorn

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend Fs go_etcd_io.etcd.server.v3.etcdserver
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-S. Read the result registered by writer_install_laws. The stop channels
and commit invariant name the same backend, inode and lock. Even a successful
sync on an old handle need only give the receipt for its retirement. -/
theorem writer_sync_cap (E : apply.AEnv GF) (ai : w64) (d : mvcc.KBReal)
    (hbk : E.BkTie = srvBkTie d) (i : Ino) (c : DataNU) (γc γb ρ : GName) (r : Option Nat)
    (Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF) (gic gout γt : GName)
    (Hk : Data → IProp GF) (F : CoPset) :
    let K := fun Dl Dn => iprop(srvRetired (GF := GF) ρ ∨ kbStageB c γc γb r Dl Dn)
    let Out := fun D => iprop(srvRetired (GF := GF) ρ ∨ monoNatLbOwn γc (uint.nat (metaIdx D)));
    srvKVSyncedAt E ai ∗ isStopChansM d.γB d.P (mvccW d.gx) Pk d.be (some i) Pr ∗
      cmtInvKcH d.γB d.P (mvccW d.gx) Pk Pkh Pr i K (kbStageIC c γb) Out gic gout γt Hk ⊢
      |={F}=> (srvRetired ρ ∨ monoNatLbOwn γc (uint.nat ai)) := by
  intro K Out
  iintro ⟨Hsync, Hch, #Hi⟩
  iunfold srvKVSyncedAt at Hsync
  icases Hsync with ⟨%b, %D, %k, %t, %hs, #HD⟩
  have he := srvBkTie_inj b d (hs.1.symm.trans hbk)
  subst b
  iunfold isStopChansM at Hch
  icases Hch with ⟨%sc, %dc, %γs, %γd, Hch⟩
  iunfold isStopChansAtM at Hch
  icases Hch with ⟨-, -, -, -, -, #Htag⟩
  iunfold cmtInvKcH at Hi
  icases Hi with ⟨-, -, -, -, #Hg, #Hsaved, -⟩
  haveI : Timeless (Out D) := by unfold Out; infer_instance
  imod bSynced_out d.γB i gout Out D F $$ [$Htag $Hg $Hsaved $HD] with Hout
  imodintro
  icases Hout with (#Hr | #Hlb)
  · ileft; iexact Hr
  iright
  iapply monoNatLbOwn_le (uint.nat ai) (by
    rw [metaIdx_of_metaIs hs.2.1]
    have := uint_nat_eq k
    have := uint_nat_eq ai
    omega) $$ Hlb

/-- I-S, I-W. The directory owner retains the live right while raising
the generation floor. Snapshot removal below ai additionally needs the
WAL bound. No right on a replacement cap is obtained by an old sync. -/
theorem writer_sync_floor (γf γc ρ : GName) (u a : Nat) (WLb : Nat → IProp GF)
    (hW : ∀ j k, j ≤ k → (WLb k ⊢ WLb j)) :
    srvLive ρ ∗ floorCeilB γf γc u ∗ (srvRetired ρ ∨ monoNatLbOwn γc a) ∗ □ (⌜0 < a⌝ → floorNz γf) ⊢ |==>
      (srvLive ρ ∗ floorCeilB γf γc (max u a) ∗ monoNatLbOwn γf a ∗
        □ (□ WLb a -∗ ∀ j : w64, ⌜uint.nat j < a⌝ -∗ rmTB γf WLb j)) := by
  iintro ⟨Hl, Hf, Hout, #Hnz⟩
  icases writer_current ρ (monoNatLbOwn γc a) $$ [$Hl $Hout] with ⟨Hl, #Hlb⟩
  ihave Hf := floorCeilB_mono γf γc u (max u a) (Nat.le_max_left u a) $$ Hf
  imod floorCeilB_raise γf γc (max u a) a (Nat.le_max_right u a) $$ Hf Hlb Hnz with ⟨Hf, #Ha⟩
  imodintro
  iframe Hl Hf Ha
  iintro !> #Hw %j %hj
  iunfold rmTB
  ileft
  iunfold rmLiveB
  isplitl
  · iintro !>
    iapply (hW (rmAt j) a (rmAt_le_of_lt hj)) $$ Hw
  · iapply monoNatLbOwn_le (uint.nat j) (Nat.le_of_lt hj) $$ Ha

end Perennial.EtcdGrove.etcd_dist.Skel
