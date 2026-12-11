/-
`examples/etcd/dist/leasetiming`'s linked results, the orchestrator's side (lease-timing, etcd-grove#90): `Run`
over its callees' proofs (`RunPrefix`, `clampTTL`, `RunSized` with `Codec` over `enc`'s linked codec, `Attempt`,
`Gen` over `strconv.Itoa`, `Model`), perclient's `History`, lintest's `CounterClock` and porcupine's
`CheckOperationsVerbose`), `Tally` and `Counts.String`; remote's `Do.spec_svc` at the workload's `Input`/`Output`
(`wp_Do_svc`, `RunLeaseTiming.specSvc`'s `ltDo.law` is proved from it, `ltDo_law`). Hand-written, as `enc`'s and `kvremote`'s (`etc/gen-link.py`
has no mode for the dist workloads). The client machines' `Node` is not linked here: its proof is `sorry`
(`notes/lease-timing-scw-proof.md`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Run
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.RunPrefix
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.RunSized
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.clampTTL
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Codec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Attempt
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Gen
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.uniform
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Model
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.partition
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.step
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.lookup
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.setReg
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.without
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.regEqual
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Tally
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Counts__String
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Link
public import Proof.strconv.Itoa
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.Link
public import Proof.github_com.anishathalye.porcupine.Link
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Link
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Do

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Net
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
open EtcdGrove.enc

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [NaInvG GF]

theorem wp_clampTTL : clampTTL.spec (GF := GF) (hG := hG) := clampTTL.wp_proof
theorem wp_Attempt : Attempt.spec (GF := GF) (hG := hG) := Attempt.wp_proof wp_clampTTL
theorem wp_Gen : Gen.spec (GF := GF) (hG := hG) :=
  Gen.wp_proof uniform.wp_proof wp_clampTTL EtcdGrove.strconv.Itoa.wp_proof
theorem wp_step : step.spec (GF := GF) (hG := hG) :=
  step.wp_proof lookup.wp_proof setReg.wp_proof without.wp_proof
theorem wp_Model : Model.spec (GF := GF) (hG := hG) :=
  Model.wp_proof partition.wp_proof wp_step regEqual.wp_proof
theorem wp_Tally : Tally.spec (GF := GF) (hG := hG) := Tally.wp_proof
theorem Counts.wp_String : Counts.String.spec (GF := GF) (hG := hG) :=
  Counts.String.wp_proof EtcdGrove.strconv.Itoa.wp_proof

end linked

section linkedNet
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [NaInvG GF]

theorem wp_Codec [ρ : github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS] :
    github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Codec.spec (GF := GF) (hG := hG) :=
  github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Codec.wp_proof Enc.wp_Int Enc.wp_Str
    Enc.wp_I64 Enc.wp_Bool wp_NewDec Dec.wp_Int Dec.wp_Str Dec.wp_I64 Dec.wp_Bool Dec.wp_Done

/-- **The orchestrator's `Run`, linked.** -/
theorem wp_Run [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [π : NetProtoGS] [ρ : github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS] :
    Run.spec (GF := GF) (hG := hG) :=
  Run.wp_proof (RunPrefix.wp_proof wp_clampTTL
    (RunSized.wp_proof wp_Codec wp_Attempt wp_Gen wp_Model EtcdGrove.perclient.wp_History
      EtcdGrove.lintest.wp_CounterClock EtcdGrove.porcupine.wp_CheckOperationsVerboseP))

/-- **remote's `Do` with a service's slot update**, at the workload's `Input`/`Output`, linked. -/
theorem wp_Do_svc [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [π : NetProtoGS] [ρ : github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS] :
    github_com.mit_pdos.etcd_grove.examples.lib.remote.Do.spec_svc (GF := GF) (hG := hG) (I := Input) (O := Output) :=
  github_com.mit_pdos.etcd_grove.examples.lib.remote.Do.wp_proof_svc EtcdGrove.remote.wp_attempt
    EtcdGrove.remote.wp_hang github_com.goose_lang.primitive.wp_NewProph
    github_com.goose_lang.primitive.ProphId.wp_ResolveU64

end linkedNet

end leasetiming
end EtcdGrove
end Perennial
