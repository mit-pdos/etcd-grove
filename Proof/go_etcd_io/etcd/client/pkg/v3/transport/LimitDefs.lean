/-
The limiting listener's semaphore (`client/pkg/transport/limit_listen.go`): a channel of `struct{}` of capacity `n`,
a token sent per connection accepted and received back when it is closed. The contract (`Proof/net/ListenerOk.lean`) says
nothing of how many connections are open, so the tokens carry nothing.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.ListenerBase
public import Perennial.Golang.Theory.Chan.Idioms.Bag
public import Perennial.Proof.sync

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.client.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- The semaphore of a `limitListener`. -/
def transport.limitSem (sem : Loc) : IProp GF :=
  iprop(∃ γ : ChanNames, isChanBag γ sem (fun _ : Unit => iprop(True)))

instance transport.limitSem_persistent (sem : Loc) : Persistent (transport.limitSem (GF := GF) sem) := by
  unfold transport.limitSem; infer_instance

/-- `ln` is a `*limitListener` that wraps `ii`. -/
def transport.isLimitListener (ln : Loc) (ii : GoInterfaceOk) : IProp GF :=
  iprop(∃ sem : Loc, ln.[transport.limitListener, go!"Listener"] ↦□ GoInterface.ok ii ∗
    ln.[transport.limitListener, go!"sem"] ↦□ sem ∗
    transport.limitSem sem)

instance transport.isLimitListener_persistent (ln : Loc) (ii : GoInterfaceOk) :
    Persistent (transport.isLimitListener (GF := GF) ln ii) := by
  unfold transport.isLimitListener; infer_instance

/-- `lc` is a `*limitListenerConn` that wraps `ii`: its `release` runs once, from `releaseOnce`. -/
def transport.isLimitConn (lc : Loc) (ii : GoInterfaceOk) : IProp GF :=
  iprop(∃ rel : GoFunc, lc.[transport.limitListenerConn, go!"Conn"] ↦□ GoInterface.ok ii ∗
    lc.[transport.limitListenerConn, go!"release"] ↦□ rel ∗
    sync.isOnce (structFieldRef transport.limitListenerConn go!"releaseOnce" lc) iprop(True) iprop(True) ∗
    {{ (True : IProp GF) }} (App (Val #rel) (Val #())) {{ RET #(); True }})

instance transport.isLimitConn_persistent (lc : Loc) (ii : GoInterfaceOk) :
    Persistent (transport.isLimitConn (GF := GF) lc ii) := by
  unfold transport.isLimitConn; infer_instance

end spec

end EtcdGrove
end Perennial
