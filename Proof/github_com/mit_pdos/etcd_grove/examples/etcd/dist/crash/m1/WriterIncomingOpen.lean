/- I-B, I-L. Seed a received snapshot before its backend has a name.
Keep the link's last-write share out of the opener. Give the lock the
second half of the prefix counter and the commit invariant the lower
bound obtained from this same generation's lock counter. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncoming
public import Proof.go_etcd_io.etcd.server.v3.storage.GuardedSnapshotSpecs

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

abbrev incomingPk (γ : ApplyNames) (π : ApplyPhys) (P : BParams) (TM : TMFam GF) (γB : BNames) : IProp GF :=
  batchLockInv (γ.withPh (futPhys π γB)) (TM (futPhys π γB) γB P iprop(True) (fun _ => iprop(True)))

/-- Use the snapshot's actual prefix, also when the receiver was a fresh
server. The commit law applies to the held row Pkh. Only the idle row
is deposited at open. The installed mode matches memberPinned_install. -/
theorem incomingOpenPre (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface)
    (γr : ReadNames) (k0 : Nat) (lw : GName) (γ : ApplyNames) (π : ApplyPhys)
    (d : mvcc.KBReal) (D : Data) (hm : metaIs D π.m0) (W : IProp GF) (Lk : TLink GF)
    (IrB : BNames → IProp GF) (QB : BNames → w64 → IProp GF) (TM : TMFam GF)
    (G Hk : BNames → Data → IProp GF) (Pkh : BNames → IProp GF)
    (c : DataNU) (γc γb ρ gic gout γt : GName)
    (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (hok : dbOpensOk ∧ openMmapOk cfg ∧ d.P.WfAt D ∧ d.P.limit = openLimit cfg ∧ cfg.DataDir'.length < 2 ^ 60)
    (hv : EtcdVerifyOff (GF := GF)) :
    let cl := γr.raft.raft.cl
    let Pr := srvPrI (GF := GF) γr k0 π.ls
    let Pk := incomingPk γ π d.P TM
    let K := snapOpenKR_TM TM γ π d.P D (fun _ => iprop(True)) (fun _ _ => iprop(True)) (fun _ => Pr)
    let tag := some (uint.nat π.m0.1)
    let md := pendingMd (GF := GF) c γc γb ρ tag γ π (1 : Qp).half.half gic gout γt
    incomingCreate cl lw γ π d.P D W Lk IrB QB Pr TM ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver -∗
      (⌜π.m0.1 = W64 0⌝ ∨ □ srvCIPair cl π.m0.1 π.m0.2) -∗
      inv applyN (consInv γ TRow.triv Lk) -∗ token π.pend -∗ ghostVar π.mt (1 : Qp).half π.m0.1 -∗
      dghostVar π.ck (DFrac.own 1) (claimOfP d.P D) -∗ W -∗
      (∀ γB : BNames, IrB γB) -∗ (∀ γB : BNames, QB γB π.m0.1) -∗
      incomingWrites lw π.q π.m0.1 -∗
      srvImageM γr.raft.raft π.m0.1 D -∗ srvRaftLogInv γr.raft -∗ kvInv γr.raft γr.kv -∗
      monoNatAuthOwn π.ls (1 : Qp).half (uint.nat π.m0.1) -∗
      zapLoggerOk cfg.Logger' -∗ (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') -∗
      hooksOkGH G d.P (fun _ => W) Pk Pkh h (fun _ => Pr) Hk -∗
      (∀ γB : BNames, G γB D) -∗
      (□ ∀ (γB : BNames) (path : GoString), ⌜γB.db.ns = dbNs path⌝ -∗
        cmtLastLawRLC γB d.P W (Pkh γB) Pr (pendingKB c γc γb ρ tag γ π (1 : Qp).half.half)
          (Hk γB) (savedLast π.q (uint.nat (metaIdx D)))) -∗
      lastWriteHalf π.q π.m0.1 ∗ openPreRGH G cfg h d.P D (fun _ => W) Pk Pkh K md (fun _ => Pr) Hk := by
  intro cl Pr Pk K tag md
  iintro Hcreate #Hpkg #Hpair #Hinv Hpd Hmt Hck HW HIr HQ Hin #Himg #Hlog #Hkv Hls Hlg Hfg #Hhooks HG #Hlaw
  ihave Hpr := srvPrI_recv γr k0 d D π.m0.1 π.ls (by rw [hc]) (by rw [hc])
    hpin.1 hpin.2.1 hpin.2.2.1 $$ [$Himg $Hlog $Hkv $Hls]
  iunfold incomingWrites at Hin
  icases Hin with ⟨Hq,Hbatch,Hlast⟩
  ihave ⟨Hq,#Hfloor⟩ := srvFloor_open π.q D π.m0 hm $$ Hq
  ihave ⟨Hin,Hcb⟩ := Hcreate $$ Hpkg Hpair Hinv Hpd Hmt Hck HW HIr HQ [Hq Hbatch Hlast]
  · iunfold incomingWrites; iframe Hq Hbatch Hlast
  iframe Hin
  iunfold openPreRGH
  iframe Hlg Hfg Hhooks
  isplitr; · ipureintro; exact hok
  isplitl
  · iintro %i %γB Hfresh
    imod Hcb $$ %γB Hfresh with ⟨HW, HPk, HK, Hhc⟩
    imodintro
    ispecialize HG $$ %γB
    iframe HW HPk HK Hpr HG Hhc
    isimp only [kbIcMRH, md, pendingMd, BModeF.at, kbIcMR]
    iexists savedLast π.q (uint.nat (metaIdx D))
    isplitr; · ipureintro; intro; infer_instance
    isplitr; · iunfold savedLast; iframe Hfloor; ipureintro; exact Nat.le_refl _
    iintro !> ⟨%path,%hns⟩
    iapply Hlaw $$ %γB %path %hns
  ipureintro; exact hv

/-- A paid hook on an announced backend resolves its registration before
running the pre-commit code. Keep this fact with the hook's certificate,
even when the timer runs without the apply thread. -/
theorem incomingHook_registered (γ : ApplyNames) (π : ApplyPhys) (Lk : TLink GF)
    (γB : BNames) (P : BParams) (G Pr Hk : Data → IProp GF)
    (TM : MetaCI → IProp GF) (Pkh Sv : IProp GF) (b t bh : Loc) :
    let α := γ.withPh (futPhys π γB)
    let Pk := batchLockInv α TM
    inv applyN (consInv γ TRow.triv Lk) ∗ hooksSpecHG G γB P Pk Pkh Sv b t (hooksIface bh) Pr Hk ⊢
      hooksSpecHG G γB P Pk Pkh Sv b t (hooksIface bh) Pr (fun S => iprop(Hk S ∗ applyRegd α)) := by
  intro α Pk
  unfold hooksSpecHG
  iintro ⟨#Hi, (⟨%h,-⟩ | ⟨%ho,%he,#Hrun⟩)⟩
  · cases h
  iright; iexists ho
  isplitr; · ipureintro; exact he
  ihave #Hinv : inv applyN (consInv α TRow.triv Lk) $$ []
  · iExactEq Hi; rfl
  ihave #Hrl : regdOrLink α γB $$ []
  · iunfold regdOrLink; iright; ipureintro; exact ⟨rfl,rfl⟩
  iintro !> %st %stop %m %u %Φ !> ⟨HG,Hl,HPk,HPr,%hpre,Hpay⟩ HΦ
  imod batchLockInv_resolve (Lk := Lk) α TM γB P b st stop m u
    $$ [$Hinv $Hrl] HPk Hl Hpay with ⟨#Hreg, HPk, Hl, Hpay⟩
  iapply Hrun $$ %st %stop %m %u %Φ [HG Hl HPk HPr Hpay]
  · iframe HG Hl HPk HPr Hpay; ipureintro; exact hpre
  iintro !> ⟨%st',HG,Hl,Hheld,HSv,HPr,#Hk,Hpay,%hs⟩
  iapply HΦ
  iexists st'
  iframe HG Hl Hheld HSv HPr Hpay
  isplitr
  · imodintro
    isplitr; · iexact Hk
    iexact Hreg
  ipureintro; exact hs

/-- The initialized snapshot image and the saved-write bound come from
the same locked log prefix. This specializes the save rule to srvPrI
without admitting a first-start window at index zero. -/
theorem incomingSaveCert (γ : ApplyNames) (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName)
    (base : TLink GF) (hB : base.B = (srvLink γr.raft.raft lw).B) :
    let L := writeLink base
    srvRaftLogInv γr.raft ⊢
      lkCertHeld γ (writerLink L γr k0 γil) (srvPrI γr k0 γ.ph.ls) (ilCertI γr k0 (uint.nat γ.ph.m0.1))
        (batchWrites lw γ.ph.q γ.ph.m0.1) (savedWrites lw γ.ph.q γ.ph.m0.1) := by
  intro L
  iintro #Hlog
  iapply lkCertHeld_of_writer γ γr lw k0 γil base hB
  iapply lkCertW_writerI γ L γr k0 γil $$ Hlog

end Perennial.EtcdGrove.etcd_dist.Skel
