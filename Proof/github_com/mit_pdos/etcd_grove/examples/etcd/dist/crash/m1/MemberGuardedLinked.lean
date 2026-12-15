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
    (h : FreshSpecs R c d bl i) : FreshSpecs { R with BuiltR := B } c d bl i :=
  ⟨h.rowsP, h.relFresh, h.nrBlank, h.clEq, h.idEq, h.whEq, h.first, h.ifFirst, h.protoOut,
    h.protoIn, h.alloc, h.preT, h.preRT, h.crashU, h.crashR, h.crashRS, h.ifCrashU,
    h.ifCrashR, h.runAlloc⟩

/-- The guarded member uses the existing recovery and early crash proofs.
The constructor at a fresh disk supplies the remaining case of NewServer. -/
theorem hypsGuarded [π : NetProtoGS] (c : ClusterNames) (d : Deployment) (bl : List LogEntry)
    (i : Nat) (a : Inputs) (Hd : d.WellFormed)
    (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (he : EtcdEnv d)
    (hs : Robust.MemberDiskI.StartOk c d bl)
    (hf : newServerFresh.law (ImgR.IB (memberGuarded c d bl i π a)) c d bl i) :
    ImgR.Hyps (memberGuarded c d bl i π a) c d bl i := by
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
      (fresh c d bl i (pinInputs a) Hd Hcls.1 hb h crashCoreUF_law_holds crashCoreRF_law_holds)
    newServer := newServer_law_imageGuarded c d bl i a Hd Hcls hb he hs hf
    start := start_guarded c d bl i a }

end X04

namespace Stage1

def realRGuarded (d : Deployment) (π : NetProtoGS) (bl : List LogEntry) (c : ClusterNames)
    (i : Nat) : ImgR etcdDistGF :=
  X04.memberGuarded c d bl i π (inputs seamsX π bl c d i)

/-- The remaining fresh constructor law at this deployment's actual member. -/
abbrev FreshGuarded (d : Deployment) : Prop :=
  ∀ [π : NetProtoGS] (bl : List LogEntry) (c : ClusterNames) (i : Nat), Ctx bl c d →
    newServerFresh.law (ImgR.IB (realRGuarded d π bl c i)) c d bl i

theorem realR_hypsGuarded (d : Deployment) (H : FreshGuarded d) (Hd : d.WellFormed)
    (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (he : EtcdEnv d)
    (hfips : crypto.fips140.GodebugFips140Off)
    [π : NetProtoGS] (bl : List LogEntry) (c : ClusterNames) (i : Nat)
    (hs : Robust.MemberDiskI.StartOk c d bl) : ImgR.Hyps (realRGuarded d π bl c i) c d bl i :=
  X04.hypsGuarded c d bl i (inputs seamsX π bl c d i) Hd Hcls hb he hs
    (H bl c i ⟨Hd, Hcls, hb, he, hs, hfips⟩)

end Stage1
end member

/-- Stage 1 at the guarded member, conditional on its fresh constructor. -/
theorem etcdBootCOff_guardedOf [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (H : ∀ [G : GooseGlobalGS .hasLC etcdDistGF], Stage1.FreshGuarded d)
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (σs σc σn : List state) (Hp : BootPremises d σs σc σn) (Hfips : crypto.fips140.GodebugFips140Off)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") :
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF], receiptBound etcdDistGF ≤ etcdSteps →
      ⊢ ([∗list] a ∈ d.addrs, Net.addrUnset a) ={⊤}=∗
        ∃ (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF) (Ps : Nat → IProp etcdDistGF),
          ⌜∀ (i : Nat) (m : Expr × state), (servers d σs)[i]? = some m →
            Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
              m.1 (extLocal Fs.fsExt m.2.world).env (Pc i)⌝ ∗
          ⌜∀ (j : Nat) (m : Expr × state), (clients d σc ++ nodeMachines d σn)[j]? = some m →
            Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (Ps j)⌝ ∗
          ([∗list] i ↦ m ∈ servers d σs, ∀ L : GooseLocalGS etcdDistGF,
            ⌜L.goose_go_local_context = lctx⌝ -∗
            ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
            Net.fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
            ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ∗
          [∗list] j ↦ _m ∈ clients d σc ++ nodeMachines d σn, Ps j := by
  intro G hb
  have he : EtcdEnv d := by
    obtain ⟨_, _, h, _⟩ := Hp
    exact h
  exact etcdBootCOff_img d Hd Hcls σs σc σn Hp Hfips Hmux hb (Stage1.realRGuarded (G := G) d)
    (Stage1.realR_hypsGuarded d (H (G := G)) Hd Hcls hb he Hfips) (fun L => Stage1.hServe L)

end Perennial.EtcdGrove.etcd_dist.Skel

end
