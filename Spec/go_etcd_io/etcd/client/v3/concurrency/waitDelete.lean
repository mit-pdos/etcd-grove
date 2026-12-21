/-
`concurrency.waitDelete(ctx, client, key, rev)` (`client/v3/concurrency/key.go`). Lean-first (no Rocq counterpart); see
`InvMutex.lean`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvMutex

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI go_etcd_io.etcd.client.v3.concurrency go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

/-- What the loop reads from a watch. A caller that will re-read the prefix
can take P to be True. A caller relying on the deletion gets P at that event. -/
def waitEvent (P : IProp GF) (v : go_etcd_io.etcd.client.v3.WatchResponse) : IProp GF :=
  iprop(∃ es : List EvModel, eventsAt v.Events' es ∗
    go_etcd_io.etcd.cache.v3.statusErrOk v.closeErr' ∗
    □ ∀ (i : Nat) (e : EvModel), ⌜es[i]? = some e⌝ -∗ ⌜e.typ = W32 1⌝ -∗ P)

def waitWatch (wt : GoInterfaceOk) (key : GoString) (rev : w64) (P : IProp GF) : IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (sl : GoSlice),
    {{ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ optsAt sl [withRevM rev] }}
      (App (App (App (Val #(methods wt.ty go!"Watch" wt.v)) (Val #(GoInterface.ok ctx)))
        (Val #key)) (Val #sl))
    {{ (ch : Loc) (γ : EtcdWatchNames), RET #ch;
      ∃ elem : Int → go_etcd_io.etcd.client.v3.WatchResponse → IProp GF,
        isSpsc γ.spsc ch elem (fun _ => iprop(True)) ∗
        spscConsumer γ.spsc ([] : List go_etcd_io.etcd.client.v3.WatchResponse) ∗
        □ ∀ i v, elem i v -∗ waitEvent P v }})

instance waitWatch_persistent (wt : GoInterfaceOk) (key : GoString) (rev : w64) (P : IProp GF) :
    Persistent (waitWatch wt key rev P) := by
  unfold waitWatch; infer_instance

abbrev waitDelete.onWatch : Prop :=
  ∀ (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (client : Loc) (wt : GoInterfaceOk)
    (key : GoString) (rev : w64) (P : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency ∗
      clientWatcherAddr client ↦□ GoInterface.ok wt ∗ waitWatch wt key rev P ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ context.isCancelCtxCtx ctx cs }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.client.v3.concurrency.waitDelete))
      (Val #(GoInterface.ok ctx))) (Val #client)) (Val #key)) (Val #rev))
  {{ (err : GoInterface), RET #err; ⌜err ≠ GoInterface.nil⌝ ∨ (⌜err = GoInterface.nil⌝ ∗ P) }}

/-- **`waitDelete(ctx, client, key, rev)`**, for a key under the client's prefix (at most
`2 ^ 30` bytes: its watch request must fit) and a cancelable context (`WithCancel`): `nil` only after a delete event of `key` at a revision `r ≥ rev`, so `key`
is absent from etcd's state at `r` (`isEtcdRangeWatcher`); otherwise an error (the watch's, the
context's, or "lost watcher" when the channel closes). -/
abbrev waitDelete.spec : Prop :=
  ∀ (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (client : Loc) (pfx key : GoString)
    (rev : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency ∗ isEtcdMutexClient client pfx ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗
      context.isCancelCtxCtx ctx cs ∗ ⌜pfx <+: key ∧ 0 ≤ sint.Z rev ∧ key.length ≤ 2 ^ 30⌝ }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.client.v3.concurrency.waitDelete))
      (Val #(GoInterface.ok ctx))) (Val #client)) (Val #key)) (Val #rev))
  {{ (err : GoInterface), RET #err;
      ⌜err ≠ GoInterface.nil⌝ ∨
      (⌜err = GoInterface.nil⌝ ∗ ∃ r : w64, etcdReached r ∗ etcdAbsent pfx key r ∗
        ⌜sint.Z rev ≤ sint.Z r⌝) }}

end spec

end concurrency
end EtcdGrove
end Perennial
