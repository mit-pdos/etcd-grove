/- Lean-first (no Rocq counterpart).

`Model()` (txnwork.go): etcd's KV as a porcupine model, one model for every decoding table `L`, chosen
after the call (lintest's `LinFam`: the table is fixed once the run is over) (`Defs.lean`:
an operation's values hold slices, so the model decodes them through `L`, and `ioOk` ties a decoded
operation to the memory its values point to): `Init` returns a state of the initial store; `Step`
steps as `tM (decL L)` (a call that returned no error took effect and answered an output `outEqual`
accepts against the model's, a refusal included; a failed write may take effect later, at most
once, or never; a failed read constrains nothing); `Equal` returns `true` only on equal states.
Changed: the model (`linkvtxnS L`, over the Go model's own pure form, `Steps.lean`'s `tSeq`, instead
of `linkv`'s robustness model `pM TS decOp`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.lib.txnwork


section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- See the file header. -/
abbrev Model.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Model)) (Val #()))
  {{ (m : github_com.anishathalye.porcupine.Model), RET #m;
      ⌜m.Partition' = func.nil ∧ m.StepContext' = func.nil ∧ m.Step' ≠ func.nil⌝ ∗
      □ ∀ L : List (github_com.anishathalye.porcupine.OpV × (InM × OutM)),
        github_com.anishathalye.porcupine.initSpec (linkvtxnS L) m.Init' ∗
        github_com.anishathalye.porcupine.stepSpec (linkvtxnS L) m.Step' ∗
        github_com.anishathalye.porcupine.isEqHash (linkvtxnS L) m }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
