/-
Package `replica`: the replicas' names (`decStr_small`; the recorders' addresses and their validity are
the deployment's, `examples/quepaxanet/Addrs.lean`) and the package fact `srcState` (the `Consensus` descriptor). The serve loop over the main tree's gRPC is
`ServeGrpc.lean` (quepaxa-plain plan §8 step 5; the old byte-level one, over the gRPC hypotheses,
went with the switch).
-/
module

public import QuePaxa.Proof.raxos.Replica.Fetch
public import QuePaxa.Proof.raxos.Proto
public import QuePaxa.Proof.raxos.LibDeps
public import Perennial.Proof.time.Link
public import GooseLang.Ext.Net.Decide

@[expose] public section

variable [Perennial.raxos.QpCfg]

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Perennial.raxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open Perennial.raxos.pure Perennial.raxos.msg
open raxos.replica.src
open hyp.strconv (smallDigits decVal)

/-! ## Names -/

/-- A replica's name (`peersCfg`'s `Name`, `1..255`) is a small decimal (`Atoi`'s hypothesis). -/
theorem decStr_small (k : Nat) (hk : 1 ≤ k ∧ k ≤ 255) :
    smallDigits (decStr k) ∧ decVal (decStr k) = k :=
  let h := decimal_atoi k (by omega); ⟨h.2.1, h.2.2⟩

/-! ## The descriptor -/

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS]
variable [raxos.replica.src.Assumptions] [raxos.proto.client.Assumptions]
  [raxos.examples.quepaxanet.Assumptions]

attribute [local instance] hyp.qpCodec

set_option goose.wp.extras true

/-- The package fact: the descriptor. -/
theorem src_state :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ⊢ srcState := by
  iintro #H
  ihave Hi : iprop(srcState ∗ EtcdGrove.tracingOff : IProp GF) $$ []
  · iapply isPkgInit_access $$ H
  icases Hi with ⟨Hi, -⟩
  iexact Hi

end proof


end Perennial.raxos
