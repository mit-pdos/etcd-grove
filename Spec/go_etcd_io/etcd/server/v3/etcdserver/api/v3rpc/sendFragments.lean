/-
`v3rpc.sendFragments(wr, maxRequestBytes, sendFunc)` (`watch.go:611`): a watch response sent whole or cut into
fragments. Lean-first; SpecPlan's statement (`SpecPlan/Spec/.../v3rpc/sendFragments.lean`) over the real tree's
vocabulary (`v3rpc/WatchFrag.lean`): the response a literal (`watchRespLit`: the send loop builds it, and
`proto.Size` sizes the owned struct, `proto.SizeWatchRespOwned`), each message sent the reply model's
(`pbWatchResponseU.send`), the caller's failure predicate `F` (grpc's `Send` fails with its token at the old or the
new list). **User**: `serverWatchStream.sendLoop`'s `sendWatch` for a watch created with `Fragment`, with
`sws.gRPCStream.Send` as `sendFunc` (`S ms` the stream's sender token after the fragments `ms`).

**Margin.** Which cut (the sizes are not modelled: `proto.Size`'s result is any `int`): any `fragmentsOf`. The fast
path (`Size(wr) < maxRequestBytes` or fewer than two events) sends `wr` itself.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchFrag

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`sendFragments(wr, maxRequestBytes, sendFunc)`** of a literal `wr` holding `m`, for a `sendFunc` that sends
each message it is given (the reply model's, `pbWatchResponseU.send`, a prefix of a cut of `m`) in a state `S`
indexed by the messages sent so far, or fails (`F err`): sends `m` whole or as fragments (`fragmentsOf`), in order,
stopping at the first error, which it returns. -/
abbrev v3rpc.sendFragments.spec : Prop :=
  ∀ (wr : Loc) (m : v3rpc.WatchRespM) (mrb : w64) (send : GoFunc)
    (S : List v3rpc.WatchRespM → IProp GF) (F : GoInterface → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.watchRespLit wr m ∗ S [] ∗
      □ (∀ (ms : List v3rpc.WatchRespM) (p : Loc) (m' : v3rpc.WatchRespM),
        {{ S ms ∗ (v3rpc.pbWatchResponseU (GF := GF)).send p m' ∗ ⌜v3rpc.fragPrefix m (ms ++ [m'])⌝ }}
          (App (Val #send) (Val #p))
        {{ (err : GoInterface), RET #err;
            (⌜err = GoInterface.nil⌝ ∗ S (ms ++ [m'])) ∨ (⌜err ≠ GoInterface.nil⌝ ∗ F err) }}) }}
    (App (App (App (Val (@! v3rpc.sendFragments)) (Val #wr)) (Val #mrb)) (Val #send))
  {{ (err : GoInterface), RET #err;
      (⌜err = GoInterface.nil⌝ ∗ ∃ ms, ⌜v3rpc.fragmentsOf m ms⌝ ∗ S ms) ∨
      (⌜err ≠ GoInterface.nil⌝ ∗ F err) }}

end spec

end EtcdGrove
end Perennial
