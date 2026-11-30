/- Lean-first (no Rocq counterpart).

`AcceptAll()` (`export.go`, K8-8): a porcupine model that accepts every history (its `Init` returns `0`, its `Step`
answers `true` and `0`, its `Equal` `true`): the model `acceptS`, of one state and every operation allowed, with
nothing asked of an operation or a state value. The distributed driver's `RunLin2` runs it, so that porcupine only
orders the history, which the driver checks itself (`CheckShared`, `Seeded.RealCheck`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.SharedModelDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.k8s.etcd3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- The sequential model that allows every operation, from its one state. -/
def acceptM : github_com.anishathalye.porcupine.Theory.SeqModel Unit github_com.anishathalye.porcupine.OpV where
  init := ()
  step _ _ := some ()

/-- `AcceptAll`'s model: `acceptM`, any value a value of its state, every operation's input and output allowed. -/
def acceptS : github_com.anishathalye.porcupine.ModelSpec GF Unit where
  M := acceptM
  rep _ _ _ := iprop(True)
  ioOk _ _ := iprop(True)
  ioOk_pers _ _ := by infer_instance

/-- See the file header. -/
abbrev AcceptAll.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.AcceptAll)) (Val #()))
  {{ (m : github_com.anishathalye.porcupine.Model), RET #m;
      ⌜m.Partition' = func.nil⌝ ∗ github_com.anishathalye.porcupine.initSpec acceptS m.Init' ∗
      ⌜m.StepContext' = func.nil ∧ m.Step' ≠ func.nil⌝ ∗
      github_com.anishathalye.porcupine.stepSpec acceptS m.Step' ∗
      github_com.anishathalye.porcupine.isEqHash acceptS m }}

end spec

end k8s_etcd3
end EtcdGrove
end Perennial
