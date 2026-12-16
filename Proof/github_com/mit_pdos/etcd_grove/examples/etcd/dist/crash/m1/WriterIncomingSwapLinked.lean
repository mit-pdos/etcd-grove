/- Lean-first. I-S, I-B. During SetBackend the incoming backend lends the
metadata half for the swap, then receives the new apply state. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinnedInstallLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingPhaseLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2200000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
section swapPinned
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-S, I-L. Hold the caller's update open across the live swap. Return one
current-backend quarter to the caller and the other to the install ticket. -/
theorem wp_ci_swapPinnedParked (hSBNC : consistentIndex.SetBackend.specNC (GF := GF) (hG := hG))
    (CP : w64 → w64 → w64 → IProp GF)
    (γ : ApplyNames) (ci : Loc) (s s' : ApplyState) (π' : ApplyPhys) (j : Nat) (γc : GName)
    (b be : GoInterface) (rt : w64)
    (hk' : s'.k = W64 0) (hps' : s'.pending = false) (hok : stOk (γ.withPh π') s')
    (hle : uint.Z (ciEff γ s.k) ≤ uint.Z π'.m0.1) (Lk : TLink GF) (X : IProp GF)
    (p ρ0 ρ : GName) (Tk R : IProp GF)
    (F : CoPset) (hFE : F ⊆ (((⊤ ∖ ↑ciN) ∖ ↑dataBN) ∖ ↑cmtN))
    (hF : (↑applyN : CoPset) ⊆ F) (Post : IProp GF) :
    let E := ((⊤ ∖ ↑ciN) ∖ ↑dataBN) ∖ ↑cmtN;
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        isCI ci γ.ci CP ∗ inv applyN (consInv γ TRow.triv Lk) ∗ bootEnded γ ∗
        ciOwner ci b ∗ ciRaftTerm γ.ci rt ∗
        (|={E, F}=> ghostVar π'.mt (1 : Qp).half π'.m0.1 ∗
          (ghostVar γ.st (1 : Qp).half s' ={F, E}=∗ Post)) ∗
        lsOwn π' ∗ token γc ∗
        monoListIdxOwn γ.fut j (π', γc) ∗
        (lsOwn π' -∗ consLk γ Lk s ==∗ consLk (γ.withPh π') Lk s' ∗ X) ∗
        ghostVar p (1 : Qp).half ρ ∗
        (|NC={⊤ ∖ ↑ciN, E}=> srvRetired ρ0 ∗ applyThread γ s ∗ dghostVar π'.wr (DFrac.own 1) false ∗
          (ghostVar γ.cur (1 : Qp).half.half π' ={E, ⊤ ∖ ↑ciN}=∗
            ((applyRegd (γ.withPh π') ∗ ghostVar p (1 : Qp).half ρ) -∗ Tk) ∗ R))) -∗
      (ghostVar γ.cur (1 : Qp).half.half π' ∗ Post ∗
        applyRegd (γ.withPh π') ∗ futStash π' ∗
        X ∗ ciOwner ci be ∗ ciRaftTerm γ.ci rt ∗ Tk ∗ R -∗ Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty @!! go!"SetBackend"))
        (Val #be)) {{ Φ }} := by
  intro E
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, #Hend, Hown, Hrt, Hpark, Hls, Htc, #Hidx, Hlink, Hp, Hswap⟩ HΦ
  iapply (hSBNC ci γ.ci CP b be rt) $$ [Hown Hrt] [HΦ Hlink Hpark Hls Htc Hp Hswap]
  · iframe Hpkg Hci Hown Hrt
  iintro Hnc
  imod Hswap $$ Hnc with ⟨Hnc, -, Hst, Hwr', Hclose⟩
  imod Hpark with ⟨Hmt, Hpost⟩
  imod (ci_swap_auG_E F hF false γ s s' π' j γc
      iprop(|={F, ⊤ \ ↑ciN}=> ciOwner ci be -∗ ciRaftTerm γ.ci rt -∗ Φ #())
      hk' hps' hok hle (fun h => absurd h (by decide)) Lk X)
    $$ Hinv [] Hst Hmt Hwr' Hls Htc Hidx [] [Hlink] [HΦ Hclose Hp Hpost] with ⟨%k0, Hk, Hkback⟩
  · iintro !>; itrivial
  · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hend
  · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hlink
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro Hst' #Hreg' Hfs' HX
    icases (applyThread_splitQ (γ.withPh π') s').1 $$ Hst' with ⟨HstQ, HcurQ⟩
    iunfold applyThreadQ at HstQ
    icases HstQ with ⟨Hst, Hquarter⟩
    imod Hpost $$ Hst with Hparked
    imod Hclose $$ HcurQ with ⟨Htk, HR⟩
    imodintro
    iintro Hown Hrt
    iapply HΦ
    iframe Hparked Hreg' Hfs' HX Hown Hrt HR
    isplitl [Hquarter]; · iExactEq Hquarter; rfl
    iapply Htk $$ [$Hreg' $Hp]
  imodintro
  iframe Hnc
  iexists k0
  iframe Hk
  iintro Hk0
  imod Hkback $$ Hk0 with Hres
  imod Hres with Hres
  imodintro; iexact Hres

end swapPinned
end Perennial.EtcdGrove.etcd_dist.Skel

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- Deposit the new apply state and image shares as SetBackend returns
the metadata half to the apply invariant. The timer can only observe the
complete unopened or installed phase. -/
theorem incomingSwapPark [HasExt reflectExt] (N : Namespace) (E : CoPset) (hN : ↑N ⊆ E)
    (g : GName) (γ : ApplyNames) (π : ApplyPhys) (d : mvcc.KBReal) (D : Data)
    (γs : KVSNames) (γr : ReadNames) (A : List EntryModel) (lw : GName)
    (t : ApplyState) (γm : MvccName) (ρ : GName) :
    let q := (1 : Qp).half.half
    let π' := futPhys π d.γB
    incomingState N g (incomingShares γ π d D γs γr A lw t) (incomingPermission γm d ρ) ∗
      ghostVar g (1 : Qp).half IncomingPhase.unopened ∗
      dghostVar π.ck (DFrac.own q.half) (claimOfP d.P D) ∗
      ghostVar d.γB.view q (sData d.P D) ∗ ghostVar d.γB.dls q (∅ : VData) ∗
      ghostVar d.γB.fkd q (fkVals D)
      ={E, E ∖ ↑N}=∗ ghostVar π'.mt (1 : Qp).half π'.m0.1 ∗
        (ghostVar γ.st (1 : Qp).half t ={E ∖ ↑N, E}=∗
          ghostVar g (1 : Qp).half IncomingPhase.installed) := by
  intro q π'
  iintro ⟨Hi,Hg,Hck,Hview,Hdls,Hfkd⟩
  imod incomingState_exchange N E hN g (incomingShares γ π d D γs γr A lw t)
    (incomingPermission γm d ρ) .unopened .installed $$ [$Hi $Hg] with ⟨Hmt,Hback⟩
  imodintro
  isplitl [Hmt]; · iExactEq Hmt; rfl
  iintro Hst
  iapply Hback
  isplitl [Hst Hck Hview Hdls Hfkd]
  · simp only [incomingShares]; isimp only [q] at Hck Hview Hdls Hfkd
    iframe Hst Hck Hview Hdls Hfkd
  · simp only [incomingPermission]; itrivial

end Perennial.EtcdGrove.etcd_dist.Skel
