/-
The package fact of QuePaxa's replica, `srcState` (the lab's `PkgState.lean`): its
`Consensus_ServiceDesc` variable holds, for good, the generated descriptor of service `Consensus`
(its three methods with their generated handlers, no streams: its `Streams` an empty slice, read-only),
for the recorder's
`grpc.RegisterService` (`descOk`); and that grpc's `EnableTracing` is `false` for good (`EtcdGrove.tracingOff`; #102, 2026-12-25). Proved by the generated `Init.lean` (`etc/dsv/quepaxa.py`).
-/
module

public import QuePaxa.GeneratedProof.raxos.replica.src
public import Net.Proof.net.Base
public import Proof.github_com.go_redis.redis.v8.Base
public import Proof.google_golang_org.grpc.Init
public import Proof.google_golang_org.grpc.codes.Init
public import Proof.google_golang_org.grpc.status.Init
public import QuePaxa.Proof.raxos.common.Base
public import QuePaxa.Proof.raxos.configuration.Base
public import QuePaxa.Proof.raxos.proto.Base
public import QuePaxa.Proof.raxos.proto.client.Base
public import Perennial.Proof.context.Base
public import Perennial.Proof.encoding.binary.Base
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.io.Base
public import Perennial.Proof.log.Base
public import Perennial.Proof.reflect.Base
public import Perennial.Proof.sort.Base
public import Perennial.Proof.strconv.Base
public import Perennial.Proof.strings.Base
public import Perennial.Proof.sync.Base
public import Perennial.Proof.time.Base
public import Proof.bufio.PkgInit
public import Proof.google_golang_org.protobuf.PkgInit
public import Proof.math.rand.Base
public import Proof.os.PkgInit

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode

namespace raxos.replica.src

section def_
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `raxos/replica/src`'s package-level state: `Consensus_ServiceDesc` (persistent): the
descriptor of service `Consensus`, its three methods with their generated handlers, no streams,
its `HandlerType` the typed nil `(*ConsensusServer)(nil)`. -/
def srcState : IProp GF :=
  iprop(∃ sd : google_golang_org.grpc.ServiceDesc,
    globalAddr raxos.replica.src.Consensus_ServiceDesc ↦□ sd ∗
    ⌜sd.ServiceName' = go!"Consensus" ∧ sd.Streams'.len = W64 0 ∧
      sd.HandlerType' = interface.mkOk (go.GoType.PointerType raxos.replica.src.ConsensusServer.ty)
        #(null : Loc)⌝ ∗
    sd.Methods' ↦*□ ([⟨go!"ESP", functions raxos.replica.src._Consensus_ESP_Handler []⟩,
      ⟨go!"FetchBatches", functions raxos.replica.src._Consensus_FetchBatches_Handler []⟩,
      ⟨go!"InformDecision", functions raxos.replica.src._Consensus_InformDecision_Handler []⟩] :
      List google_golang_org.grpc.MethodDesc) ∗
    sd.Streams' ↦*□ ([] : List google_golang_org.grpc.StreamDesc))

instance srcState_persistent : Persistent (srcState (GF := GF)) := by
  unfold srcState; infer_instance

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.raxos.replica.src :=
  define_is_pkg_init iprop(srcState ∗ EtcdGrove.tracingOff)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.raxos.replica.src :=
  build_get_is_pkg_init_wf

/-- grpc's `EnableTracing` is `false` for good, from the package's fact. -/
theorem tracingOff_of_init :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ⊢ EtcdGrove.tracingOff := by
  iintro #H
  ihave Hi : iprop(srcState ∗ EtcdGrove.tracingOff : IProp GF) $$ []
  · iapply isPkgInit_access $$ H
  icases Hi with ⟨-, Hi⟩
  iexact Hi

end def_

end raxos.replica.src
end Perennial
