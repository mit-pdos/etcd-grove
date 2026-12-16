/- I-S, I-L. The part of applySnapshot between successful OpenSnapshotBackend
and the return from SetBackend. The timer withdraws at the former and the
new backend is selected at the latter. Restore needs the old backend share
and the old link's part of the compaction revision. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinnedInstallLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterTimerReturnLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterSwapRight
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyWalk

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.raft.v3.Assumptions] [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- Use the opening receipt twice. First extract its persistent retirement
fact to recover the loan, then consume the receipt at the swap. The next
ticket gets one half of the updated pin and publication gets the other. -/
theorem wp_ci_swapOpened [HasExt reflectExt] (hSBNC : consistentIndex.SetBackend.specNC (GF := GF) (hG := hG))
    (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (CP : w64 → w64 → w64 → IProp GF)
    (γ : ApplyNames) (ci : Loc) (s s' : ApplyState) (π' : ApplyPhys) (j : Nat) (γc : GName)
    (b be : GoInterface) (rt : w64)
    (hk' : s'.k = W64 0) (hps' : s'.pending = false) (hok : stOk (γ.withPh π') s')
    (hle : uint.Z (ciEff γ s.k) ≤ uint.Z π'.m0.1)
    (srv : Loc) (E : apply.AEnv GF) (d : mvcc.KBReal) (htie : E.BkTie = srvBkTie d)
    (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName) (A : List EntryModel)
    (h0 : γr.raft.ai0 = W64 0) (he : s'.eff = s'.p) (hp : s'.p = π'.m0.1)
    (hA : uint.Z s'.p = uint.Z γr.raft.ai0 + A.length)
    (p ρ0 ρ : GName) (Tk R : IProp GF)
    (path : GoString) (γB : BNames) (P : BParams) (W Pk Pkh : BNames → IProp GF)
    (Qo : Option (Nat × Nat × Ino) × Ino → IProp GF) (i : Ino) (bm : BModeF .hasLC GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (hbm : (bm.at i).tagOf = some i) (hret : ∀ y, Qo y ⊢ srvRetired ρ0) :
    let M := ((⊤ ∖ ↑ciN) ∖ ↑dataBN) ∖ ↑cmtN
    let Lk := crLink γr lw k0 γil
    let opened := openOutMH path γB P W Pk Pkh false Qo i bm Pr Hk;
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        isCI ci γ.ci CP ∗ inv applyN (consInv γ TRow.triv Lk) ∗ bootEnded γ ∗
        ciOwner ci b ∗ ciRaftTerm γ.ci rt ∗
        ghostVar π'.mt (1 : Qp).half π'.m0.1 ∗ lsOwn π' ∗ token γc ∗
        monoListIdxOwn γ.fut j (π', γc) ∗
        srvLatePub lw γr E ∗ lastWriteHalf π'.q π'.m0.1 ∗ srvRLogLb γr.raft A ∗
        (SnapshotRow.guarded p hSnap).be srv E lw ∗ ghostVar p (1 : Qp).half ρ0 ∗
        opened ∗ applyThreadQ γ (1 : Qp).half.half s ∗
        (opened -∗ applyThreadQ γ (1 : Qp).half.half s -∗
          |NC={⊤ ∖ ↑ciN, M}=> srvRetired ρ0 ∗ applyThread γ s ∗ dghostVar π'.wr (DFrac.own 1) false ∗
            (ghostVar γ.cur (1 : Qp).half.half π' ={M, ⊤ ∖ ↑ciN}=∗
              ((applyRegd (γ.withPh π') ∗ ghostVar p (1 : Qp).half ρ) -∗ Tk) ∗ R))) -∗
      (applyThreadQ (γ.withPh π') (1 : Qp).half.half s' ∗ applyRegd (γ.withPh π') ∗ futStash π' ∗
        ciOwner ci be ∗ ciRaftTerm γ.ci rt ∗ Tk ∗ R ∗ ghostVar p (1 : Qp).half ρ ∗
        inv shareN (srvShare E.γ d E.γl) ∗ srvShareQ E.γ d ∗
        (lendHalf lw false -∗ unbumpWit lw -∗ srvBeOwnLentFull srv E lw) ∗
        crSwapOut γr lw E γ.ph s -∗ Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty @!! go!"SetBackend"))
        (Val #be)) {{ Φ }} := by
  intro M Lk opened
  iintro %Φ ⟨#Hpkg, #Hci, #Hi, #Hend, Hown, Hrt, Hmt, Hls, Htc, #Hidx,
    #Hpub, Hin, #HA, Hbo, Hp, Ho, Hst, Hinstall⟩ HΦ
  imod SnapshotRow.retireOpened p ρ0 ρ hSnap srv E lw d htie path γB P W Pk Pkh Qo i bm Pr Hk hbm hret
    $$ [$Hbo $Hp $Ho] with ⟨Hbo, #Hsh, Hq, Hpin, Hnext, Ho⟩
  icases srvBeOwnLent_lend srv E lw $$ Hbo with ⟨Hlh, Hub, Hback⟩
  iapply wp_ci_swapPinned hSBNC CP γ ci s s' π' j γc b be rt hk' hps' hok hle Lk
    (crSwapOut γr lw E γ.ph s) p ρ0 ρ Tk R
    $$ [Hown Hrt Hmt Hls Htc Hpin Ho Hst Hinstall Hlh Hub Hin] [Hnext Hq Hback HΦ]
  · iframe Hpkg Hci Hi Hend Hown Hrt Hmt Hls Htc Hidx Hpin
    isplitl [Hlh Hub Hin]
    · iintro Hls HL
      iapply crSwapRight γ γr lw k0 γil E π' s s' A h0 hps' he hp hA
        $$ [$Hpub $Hlh $Hub $Hls $Hin $HA $HL]
    iapply Hinstall $$ Ho Hst
  iintro ⟨Hst, #Hreg, Hfs, HX, Hown, Hrt, Htk, HR⟩
  iapply HΦ
  iframe Hst Hreg Hfs Hown Hrt Htk HR Hnext Hsh Hq Hback HX

end Perennial.EtcdGrove.etcd_dist.Skel
