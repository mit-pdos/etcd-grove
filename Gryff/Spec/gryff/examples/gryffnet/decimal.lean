/- Lean-first (no Rocq counterpart).

`gryffnet.decimal`'s spec: `s` as a canonical decimal numeral at most `mx` (etcd/dist's `decimalM`).
-/
module

public import Gryff.Proof.gryff.examples.gryffnet.DeployRepr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Addrs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : gryff.examples.gryffnet.Assumptions]

open gryff.examples.gryffnet gryff_dist

/-- See the file header. -/
abbrev gryff.examples.gryffnet.decimal.spec : Prop :=
  ∀ (s : GoString) (mx : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.gryff.examples.gryffnet }}
    (App (App (Val (@! gryff.examples.gryffnet.decimal)) (Val #s)) (Val #mx))
  {{ (n : w64) (ok : Bool), RET (PairV #n #ok);
      ⌜(if ok then some (uint.nat n) else none) = EtcdGrove.etcd_dist.decimalM s (uint.nat mx)⌝ }}

end spec

end Perennial
