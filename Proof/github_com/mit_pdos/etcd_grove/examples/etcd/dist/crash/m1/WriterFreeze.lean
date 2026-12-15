/- I-L. Installation of the actual writer in the snapshot commit path. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.FreezeLink
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHooks

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
namespace EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage backend storage
open go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open etcd_dist.Skel

/-- I-L. The released writer, at the certificate chosen by the opener. -/
theorem srvHookLock_of_writer (γA : ApplyNames) (π0 : ApplyPhys) (γB : BNames) (P : BParams)
    (γr : ReadNames) (k0 : Nat) (γl : GName) (L : TLink GF) (Hk : Data → IProp GF)
    (W Pk : IProp GF) (b : Loc) :
    let γ := γA.withPh (futPhys π0 γB)
    inv applyN (consInv γ TRow.triv (writerLink L γr k0 γl)) ∗ srvRaftLogInv γr.raft ∗
      isBackendS γB P W Pk Pk iprop(True) b (openSeedPr γr k0 π0 γB) Hk ∗
      □ (∀ (S : Data) (mm : MetaCI), ⌜metaIs S mm⌝ -∗
        □ ilCert γr k0 (uint.nat π0.m0.1) (rbData P S) mm.1 -∗ □ Hk S) ∗
      □ (∀ (st1 st' : BSess), ⌜hookLastStep st1 st'⌝ -∗ □ Hk st1.S -∗ □ Hk st'.S) ⊢
      srvHookLock γ γB P W Pk b (srvPr γr k0 γ.ph.ls) := by
  intro γ
  iintro ⟨#Hinv, #Hlog, #HB, #Hsave, #Hlast⟩
  iunfold srvHookLock
  iexists Hk
  isplitr
  · iExactEq HB; rfl
  isplitr
  · iapply srvFreezeCert_of (Rw := TRow.triv) γ (writerLink L γr k0 γl) P _
      (ilCert γr k0 (uint.nat π0.m0.1)) _
    iframe Hinv
    isplitr
    · iapply lkCertW_writer γ L γr k0 γl $$ Hlog
    iframe Hsave Hlast
  iapply srvHeldConv_refl

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- I-L. Installation with the original seed certificate. -/
theorem srvHookLock_writer (γA : ApplyNames) (π0 : ApplyPhys) (γB : BNames) (P : BParams)
    (γr : ReadNames) (k0 : Nat) (γl : GName) (L : TLink GF) (hH : hooksParams P)
    (W Pk : IProp GF) (b : Loc) :
    let γ := γA.withPh (futPhys π0 γB)
    inv applyN (consInv γ TRow.triv (writerLink L γr k0 γl)) ∗ srvRaftLogInv γr.raft ∗
      isBackendS γB P W Pk Pk iprop(True) b (openSeedPr γr k0 π0 γB) (openSeedHk γr k0 γA π0 P γB) ⊢
      srvHookLock γ γB P W Pk b (srvPr γr k0 γ.ph.ls) := by
  intro γ
  iintro ⟨#Hinv, #Hlog, #HB⟩
  iapply srvHookLock_of_writer γA π0 γB P γr k0 γl L (openSeedHk γr k0 γA π0 P γB) W Pk b
  iframe Hinv Hlog HB
  isplitr
  · iintro !> %S %mm %hm #HC
    iapply openSeed_hHs γr k0 γA π0 P γB S mm hm
    imodintro; ileft; iexact HC
  iintro !> %st1 %st' %hstep #Hc
  iapply openSeed_hHk γr k0 γA π0 P hH γB st1 st' hstep $$ Hc

end proof
end EtcdGrove
end Perennial
