/- Lean-first (no Rocq counterpart).

`cacheKey(n)` (`examples/etcd/dist/client/watch.go`): the key of txnwork's key space (`txnwork.Keys()`, `wksL`)
the number `n` picks: one of `wksL`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI EtcdGrove.etcd_txnlin

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- See the file header. -/
abbrev cacheKey.spec : Prop :=
  ∀ (n : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.cacheKey)) (Val #n))
  {{ (k : GoString), RET #k; ⌜k ∈ wksL⌝ }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
