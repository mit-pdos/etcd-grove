/- I-S, I-W, I-B. At durable rename the replacement file covers the
snapshot index. The first notify already covered it in the WAL. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornTake
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataSnapOps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentRetire

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend go_etcd_io.raft.v3
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- Install at the image's exact index. The committed snapshot supplies
the provenance case of the restart term check. -/
theorem bornInstall_certificate (c : DataNU) (j : w64) (D : Data)
    (hj : uint.nat j = uint.nat (metaIdx D)) :
    srvImageM (GF := GF) c.γ j D ∗
      (∃ m : Membership, confAt c.γ.cl (uint.nat j) m ∗ confRowW c.γ.cl j D m) ⊢
      dbCertS c.γ (some (uint.nat j)) D := by
  have he : j = metaIdx D := by word
  subst j
  unfold dbCertS srvImageM
  iintro ⟨Hi, Hconf⟩
  iframe Hi Hconf
  iunfold dsRt; iright; iright; ipureintro; rfl

/-- The new floor and the first notify cover the installed image itself
and all older entries. At key zero the WAL bound must still cover one. -/
theorem bornInstall_removals (γf : GName) (WLb : Nat → IProp GF)
    (hW : ∀ j k, j ≤ k → (WLb k ⊢ WLb j)) (j : w64) (hj : 0 < uint.nat j) :
    monoNatLbOwn (GF := GF) γf (uint.nat j) ∗ □ WLb (uint.nat j) ⊢
      □ (∀ k : w64, ⌜uint.nat k ≤ uint.nat j⌝ -∗ rmLiveB γf WLb k) := by
  iintro ⟨#Hfloor, #Hwal⟩ !> %k %hk
  iunfold rmLiveB
  isplitr
  · iintro !>
    iapply (hW (rmAt k) (uint.nat j) (by unfold rmAt; omega)) $$ Hwal
  · iapply monoNatLbOwn_le (uint.nat k) hk $$ Hfloor

/-- Discharge the exception for the take in flight. The persistent pin
for j may still be held by the snapshot directory. -/
theorem takeRowB_installed (g : DataGB) (γf : GName) (WLb : Nat → IProp GF) (j : w64) :
    takeRowB (GF := GF) g γf WLb (some j) ∗ rmLiveB γf WLb j ⊢ takeRowB g γf WLb none := by
  unfold takeRowB
  iintro ⟨⟨%T, Ha, #Hrow⟩, #Hj⟩
  iexists T
  iframe Ha
  iintro !> %k %hk
  iright
  icases Hrow $$ %k %hk with (%he | Hk)
  · cases he; iexact Hj
  · iexact Hk

/-- Update both maps at the actual `daRenDone` transition. The receipt
map retains its past pins even though the renamed file leaves snaps. -/
theorem bornInstall_rows (g : DataGB) (γf : GName) (WLb : Nat → IProp GF)
    (hW : ∀ j k, j ≤ k → (WLb k ⊢ WLb j)) (j : w64) (hj : 0 < uint.nat j) (D : Data) (d : DA) :
    takeRowB (GF := GF) g γf WLb (some j) ∗ recRowB g.γrc γf WLb d ∗
      monoNatLbOwn γf (uint.nat j) ∗ □ WLb (uint.nat j) ⊢
      takeRowB g γf WLb none ∗ recRowB g.γrc γf WLb (daRenDone (uint.nat j) D d) ∗
      optLb WLb (some (uint.nat j)) ∗ □ (∀ k : w64, ⌜uint.nat k ≤ uint.nat j⌝ -∗ rmTB γf WLb k) := by
  iintro ⟨Ht, Hr, #Hf, #Hw⟩
  ihave #Hrm := bornInstall_removals γf WLb hW j hj $$ [$Hf $Hw]
  isplitl [Ht]
  · iapply takeRowB_installed g γf WLb j $$ [$Ht]
    iapply Hrm $$ %j %(Nat.le_refl _)
  isplitl [Hr]
  · iapply recRowB_daRenDone g.γrc γf WLb (uint.nat j) D d $$ [$Hr]
    iintro !> %k %he
    iapply Hrm $$ %k %(Nat.le_of_eq he)
  isplitr
  · isimp only [optLb]; iexact Hw
  iintro !> %k %hk
  iunfold rmTB; ileft
  iapply Hrm $$ %k %hk

/-- At durability switch the live backend, clear the in-flight exception
and keep the WAL receipt at the new provenance. No floor moves before
the file is durable. -/
theorem bornInstall_durable (c : DataNU) (g : DataGB) (γf γc ρ ρ' γc' : GName)
    (WLb : Nat → IProp GF) (hW : ∀ j k, j ≤ k → (WLb k ⊢ WLb j))
    (d : DA) (Dl Dn D : Data) (u : Nat) (j : w64)
    (hu : u < uint.nat j) (hj : uint.nat (metaIdx D) = uint.nat j) :
    srvLive (GF := GF) ρ ∗ (srvRetired ρ ∨ kbStageB c γc g.γb d.prov Dl Dn) ∗
      floorCeilB γf γc u ∗ bootClosed g.γb ∗ srvImageM c.γ j D ∗
      (∃ m : Membership, confAt c.γ.cl (uint.nat j) m ∗ confRowW c.γ.cl j D m) ∗
      srvLive ρ' ∗ monoNatAuthOwn γc' 1 (uint.nat (metaIdx D)) ∗
      takeRowB g γf WLb (some j) ∗ recRowB g.γrc γf WLb d ∗ □ WLb (uint.nat j) ∗
      □ (⌜0 < uint.nat j⌝ → floorNz γf) ==∗
      srvRetired ρ ∗ ⌜ρ ≠ ρ'⌝ ∗ srvLive ρ' ∗
      kbStageB c γc' g.γb (some (uint.nat j)) D D ∗ floorCeilB γf γc' (uint.nat j) ∗
      monoNatLbOwn γf (uint.nat j) ∗ takeRowB g γf WLb none ∗
      recRowB g.γrc γf WLb (daRenDone (uint.nat j) D d) ∗
      optLb WLb (some (uint.nat j)) ∗ □ (∀ k : w64, ⌜uint.nat k ≤ uint.nat j⌝ -∗ rmTB γf WLb k) := by
  iintro ⟨Hl, HK, Hf, #Hcl, Hi, Hconf, Hl', Hc', Ht, Hr, #Hw, #Hnz⟩
  ihave #Hd := bornInstall_certificate c j D hj.symm $$ [$Hi $Hconf]
  imod writer_install_reserved c γf γc g.γb ρ ρ' γc' d.prov Dl Dn D u (uint.nat j) (Nat.le_of_lt hu) hj
    $$ [$Hl $HK $Hf $Hcl $Hd $Hl' $Hc' $Hnz] with ⟨#Hret, %hne, Hl', HK', Hf', #Hlb⟩
  imodintro
  iframe Hret Hl' HK' Hf' Hlb
  isplitr; · ipureintro; exact hne
  iapply bornInstall_rows g γf WLb hW j (by omega) D d $$ [$Ht $Hr $Hlb $Hw]

end Perennial.EtcdGrove.etcd_dist.Skel
