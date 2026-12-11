/- Lean-first (no Rocq counterpart).

`Model()` (`examples/etcd/dist/leasetiming`): the registers as a porcupine model with a `Partition`,
`isModelP (ltS ks)` (`ModelSpec.lean`) for any keys `ks` fewer than `2^32` (its header: what bounds
`partition`'s parts): `Partition` splits by key, `Init` is the empty slice (every register at
`Reg.init`), `Step` (not `StepContext`) steps as `ltM`, `Equal` returns `true` only on equal registers
(so on one state), `Hash` is `nil`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ModelSpec

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]

/-- See the file header. -/
abbrev Model.spec : Prop :=
  ∀ (ks : List GoString), ks.length < 2 ^ 32 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Model)) (Val #()))
  {{ (m : github_com.anishathalye.porcupine.Model), RET #m;
      github_com.anishathalye.porcupine.isModelP (ltS ks) m }}

end spec

end leasetiming
end EtcdGrove
end Perennial
