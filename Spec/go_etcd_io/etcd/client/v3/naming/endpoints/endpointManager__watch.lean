/-
**`endpointManager.watch`** (`endpoints_impl.go`; #102 item 7, 2026-12-22): the goroutine behind `NewWatchChannel`'s
channel `upch`. It watches the service's keys from the revision after `σ₀`'s, sends each response's events as the
channel's next value (`epStep`; the producer's place `(n, σ₀.rev)`), skips responses without events, and closes the
channel when the context is done, the watch closes, or a response is an error. `epWatchAU`: the caller's read of the
KV, whose state is one of the past; `epLaw`: at such a state every put decodes, so no event is dropped.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.naming.EpDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace naming

open Iris Iris.BI client go_etcd_io.etcd.client.v3.naming

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.endpoints.Assumptions]

/-- See the file header. -/
abbrev endpointManager.watch.spec : Prop :=
  ∀ (m cl w : Loc) (target : GoString) (γ : KVNames) (ci : GoInterfaceOk) (cd : _root_.Perennial.context.ContextDesc (IProp GF))
    (rev : w64) (upch : Loc) (γn : EpChanNames) (σ₀ : KVState) (n : Nat),
  epWatchSizeOk target → sint.Z rev = (σ₀.rev : Int) + 1 → (n = 0 → epKvs target σ₀.kvs = []) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.naming.endpoints ∗ isEM m cl target ∗
      epWatchCli cl w γ ∗ EtcdGrove.context.watchCtx ci cd ∗ epWatchAU γ ∗ epLaw γ target ∗
      isEpChan upch γ target γn σ₀ ∗ epProducer γn n σ₀.rev }}
    (App (App (App (Val (m @!! go.GoType.PointerType endpoints.endpointManager.ty @!! go!"watch"))
      (Val #(GoInterface.ok ci))) (Val #rev)) (Val #upch))
  {{ RET #(); True }}

end spec

end naming
end EtcdGrove
end Perennial
