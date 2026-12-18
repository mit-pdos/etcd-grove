/- I-L, I-B. Replace the retired payload at directory sync under the actual commit invariant. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentRetire

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B. The directory sync callback has already opened the born store.
It still has the old backend's commit namespace. -/
theorem writer_install_mask : (↑cmtN : CoPset) ⊆ Fs.osAuMask ∖ ↑dataBN := by
  have h1 : (↑Fs.osN : CoPset) ## ↑cmtN := by
    unfold Fs.osN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h2 : (↑Fs.osShN : CoPset) ## ↑cmtN := by
    unfold Fs.osShN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h3 : (↑dataBN : CoPset) ## ↑cmtN := by
    unfold dataBN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨CoPset.mem_full, fun hn => h1 q ⟨hn, hq⟩⟩, fun hn => h2 q ⟨hn, hq⟩⟩, fun hn => h3 q ⟨hn, hq⟩⟩

/-- I-L. The store's token excludes the taken record. The payload is
accessible while running, stopping or closed. Only the payload needs to
be timeless. Leave the data pair, private Last and registrations intact. -/
theorem writer_payload_update (γB : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) [∀ Dl Dn, Timeless (KB Dl Dn)]
    (γt : GName) (Hk : Data → IProp GF) (E : CoPset) (he : (↑cmtN : CoPset) ⊆ E)
    (R Q : IProp GF) (hu : ∀ Dl Dn, KB Dl Dn ∗ R ⊢ |==> (KB Dl Dn ∗ Q)) :
    cmtInvLastR γB P W Pk Pkh Pr KB γt Hk ∗ token γt ∗ notCrashed ∗ R ⊢
      |={E}=> token γt ∗ notCrashed ∗ Q := by
  iintro ⟨#Hi, Ht, Hnc, HR⟩
  iunfold cmtInvLastR at Hi
  icases Hi with ⟨%Last, -, -, #Hinv⟩
  imod inv_acc he $$ Hinv with ⟨Hb, Hclose⟩
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%Dn, %Dl, %io, Hq, Hdb, >HK, Hlast, Hfk, Hregs, Hct⟩ | Hsw | ⟨Hst, Hds, Hb⟩)
  · imod hu Dl Dn $$ [$HK $HR] with ⟨HK, HQ⟩
    imod Hclose $$ [Hq Hdb HK Hlast Hfk Hregs Hct] with -
    · inext; ileft; iunfold cmtBodyLast; ileft
      iexists Dn, Dl, io
      iframe Hq Hdb HK Hlast Hfk Hregs Hct
    imodintro; iframe Ht Hnc HQ
  · -- (#92 landing 2b-3 stage 2) the swapping case
    ihave Hsw := later_mono (cmtSwapL_kb γB P W Pk KB Last) $$ Hsw
    icases Hsw with ⟨%Dl, %Dn, >HK, Hback⟩
    imod hu Dl Dn $$ [$HK $HR] with ⟨HK, HQ⟩
    imod Hclose $$ [Hback HK] with -
    · inext; ileft; iunfold cmtBodyLast; iright; ileft
      iapply Hback $$ %KB HK
    imodintro; iframe Ht Hnc HQ
  icases Hb with (⟨%Dl, %Dn, %io, Hq, Hdb, >HK, Hct⟩ | ⟨%Dn, Hra, Hb⟩)
  · imod hu Dl Dn $$ [$HK $HR] with ⟨HK, HQ⟩
    imod Hclose $$ [Hst Hds Hq Hdb HK Hct] with -
    · inext; ileft; iunfold cmtBodyLast; iright; iright; iframe Hst Hds
      ileft; iexists Dl, Dn, io; iframe Hq Hdb HK Hct
    imodintro; iframe Ht Hnc HQ
  icases Hb with (⟨%Dl, %io, Hq, Hfd, >HK⟩ | >Htaken)
  · imod hu Dl Dn $$ [$HK $HR] with ⟨HK, HQ⟩
    imod Hclose $$ [Hst Hds Hra Hq Hfd HK] with -
    · inext; ileft; iunfold cmtBodyLast; iright; iright; iframe Hst Hds
      iright; iexists Dn; iframe Hra
      ileft; iexists Dl, io; iframe Hq Hfd HK
    imodintro; iframe Ht Hnc HQ
  · iexfalso; iapply token_exclusive γt $$ Ht Htaken

/-- I-B, I-L. At the durable directory update, use the persistent
commit handle from the old ticket. The directory owner supplies its
linear token and live right, together with the replacement image. The
old record keeps only its own retirement receipt in the payload slot.
No bOpen, registry lookup, held reader or later credit is required. -/
theorem writer_install_sync (c : DataNU) (γf γc γb ρ : GName) (r : Option Nat)
    (γB : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (i0 : Fs.Ino)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout γt : GName) (Hk : Data → IProp GF)
    (D : Data) (u j : Nat) (hu : u ≤ j) (hj : uint.nat (metaIdx D) = j) :
    let K := fun Dl Dn => iprop(srvRetired ρ ∨ kbStageB c γc γb r Dl Dn)
    cmtInvKcH γB P W Pk Pkh Pr K IC Out gic gout γt Hk ∗ token γt ∗ notCrashed ∗
      srvLive ρ ∗ floorCeilB γf γc u ∗ bootClosed γb ∗ dbCertS c.γ (some j) D ∗ □ (⌜0 < j⌝ → floorNz γf) ⊢
      |={Fs.osAuMask ∖ ↑dataBN}=> token γt ∗ notCrashed ∗ srvRetired ρ ∗
        ∃ ρ' γc' : GName, ⌜ρ ≠ ρ'⌝ ∗ srvLive ρ' ∗ kbStageB c γc' γb (some j) D D ∗
          floorCeilB γf γc' j ∗ monoNatLbOwn γf j := by
  intro K
  let R : IProp GF := iprop(srvLive ρ ∗ floorCeilB γf γc u ∗ bootClosed γb ∗ dbCertS c.γ (some j) D ∗ □ (⌜0 < j⌝ → floorNz γf))
  let Q : IProp GF := iprop(srvRetired ρ ∗ ∃ ρ' γc' : GName, ⌜ρ ≠ ρ'⌝ ∗ srvLive ρ' ∗
    kbStageB c γc' γb (some j) D D ∗ floorCeilB γf γc' j ∗ monoNatLbOwn γf j)
  haveI : ∀ Dl Dn, Timeless (K Dl Dn) := fun _ _ => by unfold K; infer_instance
  have hu' : ∀ Dl Dn, K Dl Dn ∗ R ⊢ |==> (K Dl Dn ∗ Q) := by
    intro Dl Dn
    unfold K R Q
    iintro ⟨HK, Hl, Hfloor, #Hcl, #Hd, #Hnz⟩
    imod writer_install c γf γc γb ρ r Dl Dn D u j hu hj $$ [$Hl $HK $Hfloor $Hcl $Hd $Hnz]
      with ⟨#Hret, Hnew⟩
    imodintro
    isplitr
    · ileft; iexact Hret
    · iframe Hret Hnew
  iintro ⟨#Hi, Ht, Hnc, HR⟩
  iunfold cmtInvKcH at Hi
  icases Hi with ⟨-, -, -, -, -, -, #Hi⟩
  iapply writer_payload_update γB P W Pk Pkh Pr i0 K γt Hk _ writer_install_mask R Q hu'
  iframe Hi Ht Hnc HR

/-- I-S, I-L. The two payload laws needed by cmtInvKcH at the old
ticket. The step keeps the ordinary image certificate. A sync uses
the cap of this exact open or returns its retirement receipt. -/
theorem writer_install_laws (c : DataNU) (γc γb ρ : GName) (r : Option Nat) :
    let K := fun Dl Dn => iprop(srvRetired (GF := GF) ρ ∨ kbStageB c γc γb r Dl Dn);
    ⊢ kbStepI K (kbStageIC c γb) ∗
      kbSyncI K (fun D => iprop(srvRetired ρ ∨ monoNatLbOwn γc (uint.nat (metaIdx D)))) := by
  intro K
  isplitr
  · ihave #Hstep := kbStageB_stepI (GF := GF) c γc γb r
    iunfold kbStepI at Hstep
    iunfold kbStepI
    iintro !> %Dl %Dn %S HK #Hic
    unfold K
    icases HK with (#Hr | HK)
    · imodintro; ileft; iexact Hr
    imod Hstep $$ %Dl %Dn %S HK [] with HK
    · iintro !>; iexact Hic
    imodintro; iright; iexact HK
  · iapply writer_sync_lift ρ (kbStageB c γc γb r) (fun D => monoNatLbOwn γc (uint.nat (metaIdx D)))
    ihave #Hsync := kbStageB_sync (GF := GF) c γc γb r
    iunfold kbSyncI at Hsync
    iunfold kbSyncI
    iintro !> %Dl %Dn HK
    imod Hsync $$ %Dl %Dn HK with ⟨HK, -⟩
    iunfold kbStageB at HK
    icases HK with ⟨%n, Ha, Hd, %hp, Hc⟩
    ihave #Hlb := monoNatLbOwn_get γc 1 (uint.nat (metaIdx Dn)) $$ Hc
    imodintro
    isplitl
    · iunfold kbStageB; iexists n; iframe Ha Hd Hc; ipureintro; exact hp
    · iintro !>; iexact Hlb

end Perennial.EtcdGrove.etcd_dist.Skel
