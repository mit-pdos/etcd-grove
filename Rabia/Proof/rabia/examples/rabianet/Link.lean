/- Lean-first (no Rocq counterpart).

**rabia's link** (notes/rabia-plain-plan.md §8, "B3c"; the driver's top-level `Link`, in
`EtcdGrove.rabia`): the three entry points' specs (`Orch.spec`, `Client.spec`, `Server.spec`) from
their proofs (`OrchProof.lean`, `ClientProof.lean`, `ServerProof.lean`) and their callees' linked
results: the configuration protocol (`ConfProof.lean`, over `net`'s proofs: `confNetDeps`), the
server's (`roles/server/Link.lean`, `EtcdGrove.dsvrabia`), remote's (`Check`, `ServeClient`), the
model's and the codec's; the deployment's check (`WellFormed`, over `Deployment.Addrs` and `scw.AddrOk`'s
linked result, `EtcdGrove.scw.wp_AddrOk`) and the entry points' `specBad`s from it. Hand-written, as vr's and swiftpaxos's (no
`etc/gen-link.py` mode: the callees' arguments are proofs applied to proofs). The library hypotheses
(`zerolog.Hyps`, `os.signal.NoSignals`, `math.rand.Hyps`) stay instance arguments; the top level
supplies them.
-/
module

public import Rabia.Proof.rabia.examples.rabianet.ClientProof
public import Rabia.Proof.rabia.examples.rabianet.ServerProof
public import Rabia.Proof.rabia.examples.rabianet.OrchProof
public import Rabia.Proof.rabia.examples.rabianet.ConfProof
public import Rabia.Proof.rabia.examples.rabianet.CodecProof
public import Rabia.Proof.rabia.examples.rabianet.ModelProof
public import Rabia.Proof.rabia.examples.rabianet.EntryBad
public import Rabia.Proof.rabia.examples.rabianet.WellFormed
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.scw.Link
public import Rabia.Proof.rabia.examples.rabianet.Deployment__Addrs
public import Rabia.Proof.rabia.examples.rabianet.attempt
public import Rabia.Proof.rabia.internal.config.CalcConstants
public import Rabia.Proof.rabia.roles.server.Link
public import Net.Proof.log.Println
public import Net.Proof.net.ConnReadFull
public import Net.Proof.net.Listen
public import Net.Proof.net.Dial
public import Net.Proof.net.Listener__Accept
public import Net.Proof.net.Conn__Read
public import Net.Proof.net.Conn__Write
public import Net.Proof.net.Conn__Close
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net

-- (in `EtcdGrove.`, as every `Link.lean`: `etc/proof_roots.py`'s `namespace()` is their common prefix)
namespace EtcdGrove.rabia

open Perennial.rabia Perennial.rabia.examples.rabianet
open github_com.mit_pdos.etcd_grove.examples.lib.remote

section wellformed
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : Perennial.rabia.examples.rabianet.Assumptions]

/-- **The deployment's check** (`WellFormed(d)`; no deployment fixed: also the malformed
deployments' machines). -/
theorem wp_WellFormed : Perennial.rabia.examples.rabianet.WellFormed.spec (GF := GF) (hG := hG) :=
  WellFormed.wp_proof Deployment.Addrs.wp_proof EtcdGrove.scw.wp_AddrOk

/-- The orchestrator on a malformed deployment, linked. -/
theorem wp_Orch_bad : Orch.specBad (GF := GF) (hG := hG) :=
  Orch.wp_proofBad wp_WellFormed

/-- A client machine on a malformed deployment (or at an index that is no client's), linked. -/
theorem wp_Client_bad : Client.specBad (GF := GF) (hG := hG) :=
  Client.wp_proofBad wp_WellFormed

/-- A server machine on a malformed deployment (or at an index that is no server's), linked. -/
theorem wp_Server_bad : Server.specBad (GF := GF) (hG := hG) :=
  Server.wp_proofBad wp_WellFormed

end wellformed

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : Perennial.rabia.examples.rabianet.Assumptions]
variable [math.rand.Hyps GF] [NaInvG GF]
variable [RbCfg]

/-- The configuration protocol's network callees and `Config.CalcConstants`, from their proofs. -/
theorem confNetDeps : ConfNetDeps (GF := GF) where
  dial := net.Dial.wp_proof
  listen := net.Listen.wp_proof
  accept := net.Listener.Accept.wp_proof
  read := net.Conn.Read.wp_proof
  write := net.Conn.Write.wp_proof
  close := net.Conn.Close.wp_proof
  readFullLt := net.io.ReadFull.wp_proofLt
  calcConstants := Perennial.rabia.internal.config.Config.CalcConstants.wp_proof
  println := log.Println.wp_proof

theorem wp_configure : configure.spec (GF := GF) := configure.wp_proof confNetDeps
theorem wp_waitConf : waitConf.spec (GF := GF) := waitConf.wp_proof confNetDeps
theorem wp_Configure : Configure.spec (GF := GF) := Configure.wp_proof confNetDeps

theorem wp_mkClient [ρ : RemoteGS] : mkClient.spec (GF := GF) :=
  mkClient.wp_proof netAddrs.wp_proof wp_configure EtcdGrove.dsvrabia.wp_ClientTcpInit
    EtcdGrove.dsvrabia.wp_ClientTCP_Connect

/-- **The orchestrator** (`Orch(d)`), linked. -/
theorem wp_Orch [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ρ : RemoteGS] : Orch.spec (GF := GF) (hG := hG) :=
  Orch.wp_proof wp_WellFormed choose.wp_proof wp_Configure Model.wp_proof serveAddrs.wp_proof
    Codec.wp_proof gens.wp_proof EtcdGrove.remote.wp_Check attempt.wp_proof

/-- **Client machine `c`** (`Client(d, c)`), linked. -/
theorem wp_Client [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ρ : RemoteGS] : Client.spec (GF := GF) (hG := hG) :=
  Client.wp_proof wp_WellFormed Codec.wp_proof EtcdGrove.remote.wp_ServeClient wp_waitConf
    wp_mkClient Op.wp_proof attempt.wp_proof

/-- **Server machine `i`** (`Server(d, i)`), linked. -/
theorem wp_Server [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [github_com.rs.zerolog.Hyps GF] [os.signal.NoSignals os.signal.quietSigs GF] :
    Server.spec (GF := GF) (hG := hG) :=
  Server.wp_proof wp_WellFormed EtcdGrove.dsvrabia.wp_ServerInit EtcdGrove.dsvrabia.wp_Prologue
    EtcdGrove.dsvrabia.wp_ServerMain wp_configure netAddrs.wp_proof wp_waitConf

end linked

end EtcdGrove.rabia

end Perennial
