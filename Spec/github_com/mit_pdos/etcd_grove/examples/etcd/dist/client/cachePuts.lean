/- Lean-first (no Rocq counterpart).

`cachePuts(ops, w)` (`examples/etcd/dist/client/watch.go`): the Puts of the history `ops` of the cache workload
with `w` writers (the operations of clients below `w`): every one tried (`tried`, its key and value), and those
that returned no error with their replies' revisions (`oks`). Every writer's operation has a boxed txnwork input and
output (the type assertions); the caller's fact `Ok` of each successful Put (its revision, key and value) is
`oks`'s. `tried` holds exactly the writers' inputs' keys and values.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Defs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.WatchBase
public import Proof.github_com.anishathalye.porcupine.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI github_com.anishathalye.porcupine EtcdGrove.etcd_txnlin etcdstart
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- See the file header. -/
abbrev cachePuts.spec : Prop :=
  ∀ (osl : GoSlice) (hs : List Operation) (dq : DFrac) (w : w64) (Ok : wrec → IProp GF),
  (∀ o ∈ hs, sint.Z o.ClientId' < sint.Z w → ∃ (x : Input) (y : Output), o.Input' = boxIn x ∧ o.Output' = boxOut y) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      osl ↦*{dq} hs ∗
      □ ([∗list] o ∈ hs, ∀ (x : Input) (y : Output), ⌜sint.Z o.ClientId' < sint.Z w ∧ o.Input' = boxIn x ∧
        o.Output' = boxOut y ∧ y.Err' = false⌝ -∗ Ok { Rev' := y.Rev', Key' := x.Key', Val' := x.Val' }) }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.cachePuts)) (Val #osl)) (Val #w))
  {{ (tsl okSl : GoSlice) (tried : List wkv) (oks : List wrec), RET (PairV #tsl #okSl);
      osl ↦*{dq} hs ∗ tsl ↦* tried ∗ ownSliceCap wkv tsl (DFrac.own 1) ∗
      okSl ↦* oks ∗ ownSliceCap wrec okSl (DFrac.own 1) ∗ □ ([∗list] p ∈ oks, Ok p) ∗
      ⌜(∀ o ∈ hs, sint.Z o.ClientId' < sint.Z w → ∀ x : Input, o.Input' = boxIn x →
          (x.Key', x.Val') ∈ tried.map pairOf) ∧
        ∀ p ∈ tried, ∃ o ∈ hs, sint.Z o.ClientId' < sint.Z w ∧ ∃ x : Input, o.Input' = boxIn x ∧
          p.Key' = x.Key' ∧ p.Val' = x.Val'⌝ }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
