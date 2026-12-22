/-
**`resolver.watch()`** (`resolver.go`; #102 item 7, 2026-12-22), the resolver's goroutine: it receives from the watch
channel `ch` until that closes or the resolver's context is done, and reports the service's addresses after each value
(`connOk`); it then gives the caller's resource to `Close`.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.naming.resolver.ResDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace naming

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.client.v3.naming go_etcd_io.etcd.api.v3
  go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.resolver.Assumptions]

/-- See the file header. -/
abbrev resolver.watch.spec : Prop :=
  ∀ (r ch : Loc) (ci ctx : GoInterfaceOk) (cd : _root_.Perennial.context.ContextDesc (IProp GF)) (γ : KVNames)
    (target : GoString) (γn : EpChanNames) (σ₀ : KVState) (R : Nat → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.naming.resolver ∗
      structFieldRef resolver.resolver go!"wch" r ↦□ ch ∗ structFieldRef resolver.resolver go!"cc" r ↦□ GoInterface.ok ci ∗
      structFieldRef resolver.resolver go!"ctx" r ↦□ GoInterface.ok ctx ∗ EtcdGrove.context.watchCtx ctx cd ∗
      connOk ci γ target R ∗ kvPast γ σ₀ ∗ ⌜kvLogOk σ₀ ∧ epPast target σ₀⌝ ∗ isEpChan ch γ target γn σ₀ ∗
      epConsumer γn 0 σ₀.rev ∗ R 0 ∗
      sync.join.ownDone (structFieldRef resolver.resolver go!"wg" r) iprop(∃ c : Nat, R c) }}
    (App (Val (r @!! go.GoType.PointerType resolver.resolver.ty @!! go!"watch")) (Val #()))
  {{ RET #(); True }}

end spec

end naming
end EtcdGrove
end Perennial
