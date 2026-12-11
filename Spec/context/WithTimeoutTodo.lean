/-
`context.WithTimeout(context.TODO(), d)`, in the form `config.ServerConfig.advertiseMatchesCluster` uses (it passes the
context to `netutil.URLStringsEqual`, whose equal-lists path never looks at it): a context of some descriptor and its
`cancel`. Proved by `Proof/context/WithTimeoutTodo.lean`, Perennial's `wp_WithTimeout_Background` with `TODO()` for
`Background()` (Perennial has the `TODO()` case of `WithCancel` only: `notes/perennial-changes.md`, 2026-12-11).
Lean-first (m1-adv, 2026-12-11; no Rocq counterpart).
-/
module

public import Perennial.Proof.context

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- `context.WithTimeout(context.TODO(), d)`: a context (`isContext`, of some descriptor: a `*timerCtx` whose parent is
`TODO()`) and its `cancel` function, callable from anywhere; the context's values are `TODO()`'s (none). -/
abbrev context.WithTimeoutTodo.spec : Prop :=
  ∀ (d : _root_.Perennial.time.Duration),
  {{ isPkgInit (PROP := IProp GF) pkg_id.context }}
    (App (App (Val (@! _root_.Perennial.context.WithTimeout))
      (Val #(interface.ok context.todoCtxVal))) (Val #d))
  {{ (ctx' : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (cancel : GoFunc),
      RET (PairV #(interface.ok ctx') #cancel);
      □ (∀ Φ : val → IProp GF, True -∗ ▷ (True -∗ Φ #()) -∗
        WP (App (Val #cancel) (Val #())) {{ Φ }}) ∗
      context.isContext ctx' cd ∗ _root_.Perennial.context.ctxValueFrom context.todoCtxVal ctx' }}

end spec

end EtcdGrove
end Perennial
