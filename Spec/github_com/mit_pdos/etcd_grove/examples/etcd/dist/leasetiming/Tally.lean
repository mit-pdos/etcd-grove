/- Lean-first (no Rocq counterpart).

`Tally(h, caches)` (`examples/etcd/dist/leasetiming`): the counts of a history, for the logs. It checks nothing, so its
spec says only that it returns (no panic) and keeps the history: given every operation's input and output are boxed
`Input`/`Output` (`opsIoOk (ltS ks)`: its type assertions) and fewer than `2^60` operations (`make`'s size
`2 len(h) + 2`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ModelSpec

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]

/-- See the file header. -/
abbrev Tally.spec : Prop :=
  ∀ (ks : List GoString) (sl : GoSlice) (ops : List Operation) (dq : DFrac) (caches : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      sl ↦*{dq} ops ∗ opsIoOk (ltS (GF := GF) ks) ops ∗ ⌜(ops.length : Int) < 2 ^ 60⌝ }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Tally)) (Val #sl)) (Val #caches))
  {{ (n : Counts), RET #n; sl ↦*{dq} ops }}

end spec

end leasetiming
end EtcdGrove
end Perennial
