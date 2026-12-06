/- Lean-first (no Rocq counterpart).

`cacheGen(w)` (`examples/etcd/dist/client/watch.go`): the cache workload's generator of `w` writers, a closure
told the client's index: lintest's `genSpecId` at `cacheInOk w` (`CacheHistDefs.lean`): a writer's
(`id < w`) input a Put of txnwork's key space with a value `etcdstart.Gen` picks, a reader's a get of a key of it,
each boxed and one txnwork's `Gen` may return (`GenIn`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CacheHistDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- See the file header. -/
abbrev cacheGen.spec : Prop :=
  ∀ (w : w64), 0 ≤ sint.Z w →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.cacheGen)) (Val #w))
  {{ (f : GoFunc), RET #f; perclient.genSpecId f (cacheInOk (GF := GF) (sint.nat w)) }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
