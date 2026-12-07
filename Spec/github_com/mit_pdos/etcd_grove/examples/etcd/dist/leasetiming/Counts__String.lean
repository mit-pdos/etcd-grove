/- Lean-first (no Rocq counterpart).

`Counts.String` (`examples/etcd/dist/leasetiming`): the counts as a line for the logs. It returns (no panic); what it
says is not specified (nothing checks it).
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
abbrev Counts.String.spec : Prop :=
  ∀ (n : Counts),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming }}
    (App (Val (n @!! Counts.ty @!! go!"String")) (Val #()))
  {{ (s : GoString), RET #s; True }}

end spec

end leasetiming
end EtcdGrove
end Perennial
