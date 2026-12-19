module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartLawGuardedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.ThmARealLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04

/-- Changing the constructor result leaves the disk and protocol rows intact. -/
private theorem specs_withBuilt (R : ImgR etcdDistGF)
    (B : GooseLocalGS etcdDistGF → Loc → ReqNames → apply.AEnv etcdDistGF → Loc →
      NetNames etcdDistGF → w64 → lease.Mode → GName → IProp etcdDistGF)
    (h : R.Specs) : ImgR.Specs { R with BuiltR := B } :=
  ⟨h.nrPers, h.nrBlank, h.nrCrash, h.restTransfer, h.crashW, h.crashI, h.restTransferD,
    h.protoCrash, h.protoRest, h.dataOpen, h.walOpen⟩

private theorem fresh_withBuilt (R : ImgR etcdDistGF)
    (B : GooseLocalGS etcdDistGF → Loc → ReqNames → apply.AEnv etcdDistGF → Loc →
      NetNames etcdDistGF → w64 → lease.Mode → GName → IProp etcdDistGF)
    [π : NetProtoGS] (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    {lm : lease.Mode} (h : FreshSpecs R c d bl i lm) : FreshSpecs { R with BuiltR := B } c d bl i lm :=
  ⟨h.rowsP, h.relFresh, h.nrBlank, h.clEq, h.idEq, h.whEq, h.first, h.ifFirst, h.protoOut,
    h.protoIn, h.alloc, h.preT, h.preRT, h.crashU, h.crashR, h.crashRS, h.ifCrashU,
    h.ifCrashR, h.runAlloc⟩

/-- The guarded member uses the existing recovery and early crash proofs.
The constructor at a fresh disk supplies the remaining case of NewServer. -/
theorem hypsGuarded_lx [π : NetProtoGS] (c : ClusterNames) (d : Deployment) (bl : List LogEntry)
    (i : Nat) (a : Inputs) (Hd : d.WellFormed)
    (hcret : c.γk.cret = cretOf d)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (he : EtcdEnv d)
    {lm : lease.Mode} (hlx : leaseModeOk d lm)
    (hprefix : c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps)
    (hs : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm)
    -- (#99 walx, 2026-12-19) the corruption checks' laws (`newServer_law_imageGuarded_lx`'s)
    (hCC : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptChecks.law (GF := etcdDistGF))
    (hPeers : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ U : w64 → Option (List GoString), (∀ k us, U k = some us → us = dirD d k) →
        ⊢ hkvPeersOk U (CorruptionCheck.hkvMemberAns (GF := etcdDistGF) ⟨c.γ, [], W64 0⟩ c.γk))
    (hStore : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ (E : apply.AEnv etcdDistGF) (γr : ReadNames), v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk γr →
        ⊢ ∀ h : GoInterface, mvcc.api.hashStoreOk (GF := etcdDistGF) E.γ h -∗
          CorruptionCheck.storageHashOk ⟨c.γ, [], W64 0⟩ c.γk γr (mvcc.api.mvccReaders E.γ 1) h)
    (hCHC : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      corruptionChecker.CompactHashCheck.spec (GF := etcdDistGF))
    (hf : newServerFresh.law (ImgR.IB (memberGuarded c d bl i π a)) c d bl i lm d.cfg.auth) :
    ImgR.Hyps (memberGuarded c d bl i π a) c d bl i d.cfg.auth lm := by
  have hname := memberNameD_len d i Hd
  let R := member c d bl i (pinInputs a)
  let B := builtPinned c d bl i π a
  have h : StoreLaws R :=
    ⟨restTransfer c d bl i (pinInputs a) hname,
     restTransferD c d bl i (pinInputs a) hname,
     dataOpen c d bl i (pinInputs a) hname (bornStoreFloor_holds (memberDataNU c d bl i))
       (fun _ _ _ => rfl) crashCoreF_law_holds,
     walOpen c d bl i a,
     alloc c d bl i (pinInputs a) Hd⟩
  exact {
    specs := specs_withBuilt R B (specs c d bl i (pinInputs a) h)
    cmp := skelK_Clb_cmp (memberClD c d bl).γ.cl
    rel := fun x m hm => ⟨rsOf x.σ, dataOf x.D, hm⟩
    fr := fresh_withBuilt R B c d bl i
      (freshCfg c d bl i (pinInputs a) Hd hb h crashCoreUF_law_holds crashCoreRF_law_holds lm)
    newServer := newServer_law_imageGuarded_lx c d bl i a Hd hcret hb he hlx hprefix hs hCC hPeers hStore hf
    start := start_guarded c d bl i a lm hCHC }

/-- `hypsGuarded_lx` at the deployment's own lease mode. -/
theorem hypsGuarded [π : NetProtoGS] (c : ClusterNames) (d : Deployment) (bl : List LogEntry)
    (i : Nat) (a : Inputs) (Hd : d.WellFormed)
    (hcret : c.γk.cret = cretOf d)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (he : EtcdEnv d)
    {lm : lease.Mode} (hlm : lmOf d = lm)
    (hprefix : c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps)
    (hs : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm)
    -- (#99 walx, 2026-12-19) the corruption checks' laws (`newServer_law_imageGuarded_lx`'s)
    (hCC : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptChecks.law (GF := etcdDistGF))
    (hPeers : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ U : w64 → Option (List GoString), (∀ k us, U k = some us → us = dirD d k) →
        ⊢ hkvPeersOk U (CorruptionCheck.hkvMemberAns (GF := etcdDistGF) ⟨c.γ, [], W64 0⟩ c.γk))
    (hStore : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ (E : apply.AEnv etcdDistGF) (γr : ReadNames), v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk γr →
        ⊢ ∀ h : GoInterface, mvcc.api.hashStoreOk (GF := etcdDistGF) E.γ h -∗
          CorruptionCheck.storageHashOk ⟨c.γ, [], W64 0⟩ c.γk γr (mvcc.api.mvccReaders E.γ 1) h)
    (hCHC : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      corruptionChecker.CompactHashCheck.spec (GF := etcdDistGF))
    (hf : newServerFresh.law (ImgR.IB (memberGuarded c d bl i π a)) c d bl i lm d.cfg.auth) :
    ImgR.Hyps (memberGuarded c d bl i π a) c d bl i d.cfg.auth lm :=
  hypsGuarded_lx c d bl i a Hd hcret hb he (Or.inr hlm) hprefix hs hCC hPeers hStore hCHC hf

end X04

namespace Stage1

def realRGuarded (d : Deployment) (π : NetProtoGS) (bl : List LogEntry) (c : ClusterNames)
    (i : Nat) : ImgR etcdDistGF :=
  X04.memberGuarded c d bl i π (inputs seamsX π bl c d i)

end Stage1
end member

end Perennial.EtcdGrove.etcd_dist.Skel

end
