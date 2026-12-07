/- Lean-first (no Rocq counterpart).

`partition(h)` (`examples/etcd/dist/leasetiming`), as `partSpec (ltS ks)` asks of a `Partition`
(`PartDefs.lean`), with porcupine's package initialized: on a history of operations of keys in `ks`
(`ks.length < 2^32`, `ModelSpec.lean`'s header) it returns fresh slices, one per key, each the
history's operations of that key, in order; and the parts are linearizable when the history is
(`ltM_restrict`).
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
abbrev partition.spec : Prop :=
  ∀ (ks : List GoString), ks.length < 2 ^ 32 →
  ∀ (sl : GoSlice) (ops : List Operation) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      sl ↦*{dq} ops ∗ opsIoOk (ltS ks) ops ∗ ⌜HistOk ops⌝ }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.partition)) (Val #sl))
  {{ (r : GoSlice), RET #r; ∃ (psls : List GoSlice) (parts : List (List Operation)),
      r ↦* psls ∗ sl ↦*{dq} ops ∗
      ⌜psls.length = parts.length ∧ (∀ p ∈ parts, HistOk p) ∧
        (Linearizable (ltS (GF := GF) ks).M (histOf ops) →
          ∀ p ∈ parts, Linearizable (ltS (GF := GF) ks).M (histOf p)) ∧
        (parts.length : Int) < 2 ^ 32⌝ ∗
      [∗list] i ↦ psl ∈ psls, ∃ p, ⌜parts[i]? = some p⌝ ∗ psl ↦* p ∗ opsIoOk (ltS ks) p }}

end spec

end leasetiming
end EtcdGrove
end Perennial
