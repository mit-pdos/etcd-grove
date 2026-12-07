/-
Lean-first (no Rocq counterpart).

# `leasetiming`'s linked results (`notes/lease-timing-scw-proof.md`, "Phase 5")

The proofs of the workload's two entry points, their callees' proofs linked:
- `wp_NodeSvc : ∀ [π ρ], Node.specSvc`: a client machine (`NodeMain`'s kind-11 arm), from `Node.wp_proofSvc` with
  `CacheOp.wp_proof` and `WriterOp.wp_proof` (both `sorry`: they wait on the KV half, #90);
- `wp_RunLeaseTimingSvc : RunLeaseTiming.specSvc`: the orchestrator (`MainReady`'s kind-11 arm), from
  `RunLeaseTiming.wp_proofSvc` over `Run`, `Tally` and `Counts.String`, all proved;
- **`ltDo_law_holds : ltDoFixed.law`** (`StartDefs.lean`): `ltDo.law` at the fixed service, which `MainReady`'s
  kind-11 arm takes as a law. **`sorry`**: its proof is the orchestrator's side of the pending-writes invariant
  (`notes/lease-timing-scw-proof.md`, "The service"; the lost-write case commits the unknown output and hands the far
  side `ltLostWrite ∗ ∀ o, Φ o`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.NodeSvc
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.StartDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.CacheOp
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.WriterOp
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Codec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Attempt
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Rotate
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.clampTTL
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.uniform
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Gen
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.partition
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.lookup
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.setReg
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.without
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.step
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.regEqual
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Model
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.RunSized
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.RunPrefix
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Run
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Tally
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Counts__String
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunLeaseTimingSvc
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.Link
public import Proof.github_com.anishathalye.porcupine.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Link
public import Proof.go_uber_org.zap.NewNop
public import Proof.strconv.Itoa

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Net client etcd_dist
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section links
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [rem_sem : github_com.mit_pdos.etcd_grove.examples.lib.remote.Assumptions]
variable [etcdstart_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [NaInvG GF]

/-- **The orchestrator's missing step, at the fixed service** (see the file header): **`sorry`**. -/
theorem ltDo_law_holds : ltDoFixed.law (GF := GF) (hG := hG) := by
  sorry

theorem wp_clampTTL : clampTTL.spec (GF := GF) (hG := hG) := clampTTL.wp_proof

theorem wp_Attempt : Attempt.spec (GF := GF) (hG := hG) := Attempt.wp_proof wp_clampTTL

theorem wp_Codec [π : NetProtoGS] [ρ : RemoteGS] : Codec.spec (GF := GF) (hG := hG) :=
  Codec.wp_proof enc.Enc.wp_Int enc.Enc.wp_Str enc.Enc.wp_I64 enc.Enc.wp_Bool enc.wp_NewDec enc.Dec.wp_Int
    enc.Dec.wp_Str enc.Dec.wp_I64 enc.Dec.wp_Bool enc.Dec.wp_Done

theorem wp_Gen : Gen.spec (GF := GF) (hG := hG) :=
  Gen.wp_proof uniform.wp_proof wp_clampTTL strconv.Itoa.wp_proof

theorem wp_Model : Model.spec (GF := GF) (hG := hG) :=
  Model.wp_proof partition.wp_proof (step.wp_proof lookup.wp_proof setReg.wp_proof without.wp_proof)
    regEqual.wp_proof

theorem wp_Run [HasExt clockExt] [HasExt reflectExt] [π : NetProtoGS] [ρ : RemoteGS] : Run.spec (GF := GF) (hG := hG) :=
  Run.wp_proof (RunPrefix.wp_proof wp_clampTTL
    (RunSized.wp_proof wp_Codec wp_Attempt wp_Gen wp_Model perclient.wp_History lintest.wp_CounterClock
      porcupine.wp_CheckOperationsVerboseP))

/-- **The orchestrator** (see the file header). -/
theorem wp_RunLeaseTimingSvc [HasExt clockExt] [HasExt reflectExt] :
    etcd_dist_client.RunLeaseTiming.specSvc (GF := GF) (hG := hG) :=
  etcd_dist_client.RunLeaseTiming.wp_proofSvc (fun {π ρ} => wp_Run (π := π) (ρ := ρ)) Tally.wp_proof
    (Counts.String.wp_proof strconv.Itoa.wp_proof)

/-- **A client machine** (see the file header). -/
theorem wp_NodeSvc [HasExt clockExt] [HasExt reflectExt] [π : NetProtoGS] [ρ : RemoteGS] :
    Node.specSvc (GF := GF) (hG := hG) :=
  Node.wp_proofSvc zap.NewNop.wp_proof etcdstart.wp_NewClients Rotate.wp_proof wp_Codec wp_Attempt remote.wp_ServeClient
    CacheOp.wp_proof WriterOp.wp_proof

end links

end leasetiming
end EtcdGrove
end Perennial
