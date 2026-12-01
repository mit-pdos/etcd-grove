/- Lean-first (no Rocq counterpart).

`craqnet.decimal`'s spec: `s` as a canonical decimal numeral at most `mx` (etcd/dist's `decimalM`).
-/
module

public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.DeployRepr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Addrs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.despreston.go_craq.examples.craqnet.Assumptions]

open github_com.despreston.go_craq.examples.craqnet craq_dist

/-- See the file header. -/
abbrev github_com.despreston.go_craq.examples.craqnet.decimal.spec : Prop :=
  ∀ (s : GoString) (mx : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.despreston.go_craq.examples.craqnet }}
    (App (App (Val (@! github_com.despreston.go_craq.examples.craqnet.decimal)) (Val #s)) (Val #mx))
  {{ (n : w64) (ok : Bool), RET (PairV #n #ok);
      ⌜(if ok then some (uint.nat n) else none) = EtcdGrove.etcd_dist.decimalM s (uint.nat mx)⌝ }}

end spec

end Perennial
