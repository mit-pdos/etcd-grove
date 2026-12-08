/-
paxos's links (notes/paxos-plain-plan.md; the driver's top-level `Link`, namespace `EtcdGrove.paxosnet`):
the driver's functions' proofs (`DriverProof`, `ModelProof`, the deployment's `WellFormed`, `AddrOk`,
`decimal`, `PaxosAddrs`, `Deployment__Addrs`) applied to their callees' results (the paxos package's
`Link.lean`, remote's `Link.lean`).
-/
module

public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.DriverProof
public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.ModelProof
public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.WellFormed
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.scw.Link
public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.PaxosAddrs
public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.Deployment__Addrs
public import Paxos.Proof.github_com.xiang90.paxos.Link
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

-- (in `EtcdGrove.`, as every `Link.lean`: `etc/proof_roots.py`'s `namespace()` is their common prefix)
namespace EtcdGrove.paxosnet

open github_com.xiang90.paxos.examples.paxosnet github_com.mit_pdos.etcd_grove.examples.lib.remote

section link
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.xiang90.paxos.examples.paxosnet.Assumptions]

-- the deployment
theorem wp_PaxosAddrs : PaxosAddrs.spec (GF := GF) (hG := hG) := PaxosAddrs.wp_proof
theorem wp_Addrs : Deployment.Addrs.spec (GF := GF) (hG := hG) :=
  Deployment.Addrs.wp_proof wp_PaxosAddrs
theorem wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG) :=
  WellFormed.wp_proof wp_Addrs EtcdGrove.scw.wp_AddrOk
-- the driver's helpers
theorem wp_attempt : attempt.spec (GF := GF) (hG := hG) := attempt.wp_proof
theorem wp_digit : digit.spec (GF := GF) (hG := hG) := digit.wp_proof
theorem wp_digits : digits.spec (GF := GF) (hG := hG) := digits.wp_proof wp_digit
theorem wp_serveAddrs : serveAddrs.spec (GF := GF) (hG := hG) := serveAddrs.wp_proof
-- the entry points on a malformed deployment
theorem wp_OrchBad : Orch.specBad (GF := GF) (hG := hG) := Orch.wp_proofBad wp_WellFormed
theorem wp_ClientBad : Client.specBad (GF := GF) (hG := hG) := Client.wp_proofBad wp_WellFormed
theorem wp_AcceptorBad : Acceptor.specBad (GF := GF) (hG := hG) :=
  Acceptor.wp_proofBad wp_WellFormed
theorem wp_LearnerBad : Learner.specBad (GF := GF) (hG := hG) := Learner.wp_proofBad wp_WellFormed

section good
variable [NaInvG GF]
variable [π : NetProtoGS] [ρ : RemoteGS]
variable [PxCfg]

theorem wp_Model : Model.spec (GF := GF) (hG := hG) := Model.wp_proof
theorem wp_Codec : Codec.spec (GF := GF) (hG := hG) := Codec.wp_proof
theorem wp_Gen : Gen.spec (GF := GF) (hG := hG) := Gen.wp_proof wp_digits
theorem wp_Orch [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : Orch.spec (GF := GF) (hG := hG) :=
  Orch.wp_proof wp_WellFormed wp_Model wp_serveAddrs wp_Codec wp_Gen wp_attempt
    EtcdGrove.remote.wp_Check
theorem wp_runClient [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : runClient.spec (GF := GF) (hG := hG) :=
  runClient.wp_proof wp_PaxosAddrs EtcdGrove.dsvpaxos.wp_NewNetCluster EtcdGrove.dsvpaxos.wp_Propose
    wp_Codec wp_attempt EtcdGrove.remote.wp_ServeClient
theorem wp_Client [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : Client.spec (GF := GF) (hG := hG) := Client.wp_proof wp_WellFormed wp_runClient
theorem wp_Acceptor [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : Acceptor.spec (GF := GF) (hG := hG) :=
  Acceptor.wp_proof wp_WellFormed wp_PaxosAddrs EtcdGrove.dsvpaxos.wp_RunServer
theorem wp_Learner [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : Learner.spec (GF := GF) (hG := hG) :=
  Learner.wp_proof wp_WellFormed wp_PaxosAddrs EtcdGrove.dsvpaxos.wp_RunServer

end good

end link

end EtcdGrove.paxosnet
end Perennial
