/- Lean-first (no Rocq counterpart).

`checkNoEvent(wch)` (`examples/etcd/dist/client/watch.go`; #101 item 11): reads the watch channel `wch`
until it closes and panics if a response has an event (`RunWatch`'s second watch, `WithFilterPut`, of a
prefix that gets no delete).

**The triple:** from the package's `isPkgInit`, a client watch channel whose responses say the caller's
`Ok` (`isRespChan`; the consumer at its position `c0`), and the caller's persistent resources `A`, from
which every response's `Ok` gives that it has no event (`Hno`, an update: the caller's facts may sit in
invariants), `checkNoEvent` returns.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.RespChan

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver etcdstart

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- See the file header. -/
abbrev checkNoEvent.spec : Prop :=
  ∀ (Ok : RespOk GF) (A : IProp GF) (wch : Loc) (γ : EtcdWatchNames) (c0 : w64),
  (∀ (c c' : w64) (v : go_etcd_io.etcd.client.v3.WatchResponse) (r : RespModel),
    Persistent (Ok c c' v r)) →
  (∀ (c c' : w64) (v : go_etcd_io.etcd.client.v3.WatchResponse) (r : RespModel),
    ⊢ □ A -∗ Ok c c' v r ={⊤}=∗ ⌜r.events = []⌝) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      isRespChan wch γ Ok ∗ etcdWatchConsumer γ 0 c0 ∗ □ A }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.checkNoEvent)) (Val #wch))
  {{ RET #(); True }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
