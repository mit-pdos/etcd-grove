/- Lean-first (no Rocq counterpart).

`cacheNote(ops, w)` (`examples/etcd/dist/client/watch.go`): the counts of the cache workload's history `ops`
(`w` writers) for the test's note: no panic when every operation's output is a boxed txnwork output (the type
assertions); the string itself is not checked.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Defs
public import Proof.github_com.anishathalye.porcupine.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI github_com.anishathalye.porcupine EtcdGrove.etcd_txnlin
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- See the file header. -/
abbrev cacheNote.spec : Prop :=
  ∀ (osl : GoSlice) (hs : List Operation) (dq : DFrac) (w : w64),
  (∀ o ∈ hs, ∃ y : Output, o.Output' = boxOut y) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      osl ↦*{dq} hs }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.cacheNote)) (Val #osl)) (Val #w))
  {{ (s : GoString), RET #s; osl ↦*{dq} hs }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
