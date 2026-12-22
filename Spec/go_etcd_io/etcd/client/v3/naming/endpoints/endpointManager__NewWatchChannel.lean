/-
**`endpointManager.NewWatchChannel(ctx)`** (`endpoints_impl.go`; #102 item 7, 2026-12-22): with no error, a channel of
the service's updates (`isEpChan`) and its reader, opened at a state `σ₀` the KV `γ` has been in: the first value is
the endpoints registered at `σ₀`, if any, and the values after it are the service's events since, in order
(`epStep`). The get is serializable, so `σ₀` need not be the latest state. An error is the get's (`kvErr`).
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
abbrev endpointManager.NewWatchChannel.spec : Prop :=
  ∀ (m cl api w : Loc) (target : GoString) (γ : KVNames) (dup : Bool) (ci : GoInterfaceOk)
    (cd cdw : _root_.Perennial.context.ContextDesc (IProp GF)),
  epSizeOk target → epWatchSizeOk target →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.naming.endpoints ∗ levelTok 0 ∗ isEM m cl target ∗
      namingCli cl api γ dup ∗ epWatchCli cl w γ ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗
      EtcdGrove.context.watchCtx ci cdw ∗ epWatchAU γ ∗ epLaw γ target }}
    (App (Val (m @!! go.GoType.PointerType endpoints.endpointManager.ty @!! go!"NewWatchChannel"))
      (Val #(GoInterface.ok ci)))
  {{ (ch : Loc) (err : GoInterface), RET (PairV #ch #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (γn : EpChanNames) (σ₀ : KVState), kvPast γ σ₀ ∗
          ⌜kvLogOk σ₀ ∧ epPast target σ₀⌝ ∗ isEpChan ch γ target γn σ₀ ∗ epConsumer γn 0 σ₀.rev) ∨
        ⌜err ≠ GoInterface.nil ∧ ch = null⌝ ∗ kvErr err) }}

end spec

end naming
end EtcdGrove
end Perennial
