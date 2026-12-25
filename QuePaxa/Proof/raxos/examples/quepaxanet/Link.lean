/- Lean-first (no Rocq counterpart).

**quepaxa's link** (the driver's top-level `Link`, in `EtcdGrove.quepaxa`; rabia's form): the three
entry points' specs (`Orch.spec`, `Client.spec`, `Server.spec`, `ClientSpec.lean`) from their proofs
(`OrchProof.lean`, `ClientProof.lean`, `ServerProof.lean`) and their callees' linked results (the
driver's model and codec, remote's `Link.lean`, `net`'s, `IoReadFull`'s, the replica's
`Replica/Results`); the deployment's check (`WellFormed`, over `Deployment.Addrs`, `host`, `portAlone`
and `scw.AddrOk`'s linked result) and the entry points' `specBad`s from it (`EntryBad.lean`).
Hand-written (the callees' arguments are proofs applied to proofs). The library hypotheses
(`hyp.*`, `PbSpecs`, `GrpcSpecs`, `MapSpecs`) stay instance arguments; the top level supplies them.
-/
module

public import QuePaxa.Proof.raxos.examples.quepaxanet.ServerProof
public import QuePaxa.Proof.raxos.examples.quepaxanet.OrchProof
public import QuePaxa.Proof.raxos.examples.quepaxanet.ClientProof
public import QuePaxa.Proof.raxos.examples.quepaxanet.EntryBad
public import QuePaxa.Proof.raxos.examples.quepaxanet.proxyEnvSet
public import Proof.os.GetenvLinked
public import QuePaxa.Proof.raxos.examples.quepaxanet.WellFormed
public import QuePaxa.Proof.raxos.examples.quepaxanet.Deployment__Addrs
public import QuePaxa.Proof.raxos.examples.quepaxanet.host
public import QuePaxa.Proof.raxos.examples.quepaxanet.port
public import QuePaxa.Proof.raxos.examples.quepaxanet.portAlone
public import QuePaxa.Proof.raxos.examples.quepaxanet.ModelProof
public import QuePaxa.Proof.raxos.Replica.Results
public import Perennial.Proof.time.Link
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Link
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.scw.Link
public import Net.Proof.net.Dial
public import Net.Proof.net.Conn__Write
public import Perennial.Proof.strings.Link

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

-- (in `EtcdGrove.`, as every `Link.lean`: `etc/proof_roots.py`'s `namespace()` is their common prefix)
namespace EtcdGrove.quepaxa

open Perennial.raxos Perennial.raxos.examples.quepaxanet
open github_com.mit_pdos.etcd_grove.examples.lib.remote

section wellformed
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : Perennial.raxos.examples.quepaxanet.Assumptions]

/-- **The deployment's check** (`WellFormed(d)`; no deployment fixed: also the malformed ones). -/
theorem wp_WellFormed : Perennial.raxos.examples.quepaxanet.WellFormed.spec (GF := GF) (hG := hG) :=
  WellFormed.wp_proof Deployment.Addrs.wp_proof EtcdGrove.scw.wp_AddrOk host.wp_proof
    (portAlone.wp_proof port.wp_proof)

theorem wp_Orch_bad : Orch.specBad (GF := GF) (hG := hG) := Orch.wp_proofBad wp_WellFormed

theorem wp_Client_bad : Client.specBad (GF := GF) (hG := hG) := Client.wp_proofBad wp_WellFormed

/-- **The proxy check** (`proxyEnvSet()`; #102, 2026-12-25). -/
theorem wp_proxyEnvSet : proxyEnvSet.spec (GF := GF) (hG := hG) :=
  proxyEnvSet.wp_proof EtcdGrove.os.Getenv.wp_linked

theorem wp_Server_bad [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] :
    Server.specBad (GF := GF) (hG := hG) := Server.wp_proofBad wp_proxyEnvSet wp_WellFormed

end wellformed

section linked
variable [Perennial.raxos.QpCfg]
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : raxos.examples.quepaxanet.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]
variable [net.Assumptions] [go.BasicIntoValInj]
variable [_root_.Perennial.io.Assumptions] [log.Assumptions] [strings.Assumptions]
variable [NaInvG GF]

attribute [local instance] qpBufioDeps_holds qpNetDeps_holds qpFormatIntDeps_holds
  qpPrintfDeps_holds

theorem wp_Codec : Codec.spec (GF := GF) (hG := hG) := Codec.wp_proof

theorem wp_Orch [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : Orch.spec (GF := GF) (hG := hG) :=
  Orch.wp_proof wp_WellFormed Model.wp_proof EtcdGrove.remote.wp_Check net.Conn.Read.wp_proof
    net.Conn.Write.wp_proof net.Conn.Close.wp_proof
    (raxos.ioLt.ReadFull.wp_proof raxos.ioLt.ReadAtLeast.wp_proof) net.Dial.wp_proof

theorem wp_Server [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [ThreadBoundLe GF (2 ^ 30)] [hyp.MapSpecs GF] [hyp.GrpcSpecs GF]
    [hyp.RandHyp GF] [hyp.UtcHyp GF] [hyp.PrintlnHyp GF] [hyp.PbSpecs GF] [hyp.SortHyp GF]
    [raxos.replica.src.Assumptions] [raxos.proto.client.Assumptions]
    [strconv.Assumptions] [time.Assumptions] [fmt.Assumptions]
    [_root_.Perennial.bufio.Assumptions] [errors.Assumptions] :
    Server.spec (GF := GF) (hG := hG) :=
  Server.wp_proof wp_proxyEnvSet wp_WellFormed raxos.New.wp_proof raxos.Server.NetworkInit.wp_proof
    raxos.Server.StartProposers.wp_proof raxos.Server.Run.wp_proof net.Listen.wp_proof
    net.Listener.Accept.wp_proof net.Conn.Read.wp_proof net.Conn.Write.wp_proof
    net.Conn.Close.wp_proof (raxos.ioLt.ReadFull.wp_proof raxos.ioLt.ReadAtLeast.wp_proof)

theorem wp_Client [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [hyp.PbSpecs GF] [raxos.replica.src.Assumptions] [raxos.proto.client.Assumptions]
    [time.Assumptions] [_root_.Perennial.bufio.Assumptions] [errors.Assumptions]
    [github_com.mit_pdos.etcd_grove.examples.lib.remote.Assumptions]
    [github_com.mit_pdos.etcd_grove.examples.lib.lintest.Assumptions]
    [github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.Assumptions] :
    Client.spec (GF := GF) (hG := hG) :=
  Client.wp_proof wp_WellFormed EtcdGrove.remote.wp_ServeClient wp_Codec net.Listen.wp_proof
    net.Listener.Accept.wp_proof net.Conn.Read.wp_proof net.Conn.Write.wp_proof
    net.Conn.Close.wp_proof (raxos.ioLt.ReadFull.wp_proof raxos.ioLt.ReadAtLeast.wp_proof)
    net.Dial.wp_proof
    (EtcdGrove.bufio.NewReader.wp_proofOk
      (EtcdGrove.bufio.NewReader.wp_proofE EtcdGrove.bufio.NewReaderSize.wp_proofE))
    time.wp_After

end linked

end EtcdGrove.quepaxa
end Perennial

#print axioms Perennial.EtcdGrove.quepaxa.wp_WellFormed
#print axioms Perennial.EtcdGrove.quepaxa.wp_Orch
#print axioms Perennial.EtcdGrove.quepaxa.wp_Server
#print axioms Perennial.EtcdGrove.quepaxa.wp_Client
