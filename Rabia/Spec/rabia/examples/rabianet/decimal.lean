/- Lean-first (no Rocq counterpart).

`rabianet.decimal`'s spec: `s` as a canonical decimal numeral at most `mx` (etcd/dist's `decimalM`).
-/
module

public import Rabia.Proof.rabia.examples.rabianet.DeployRepr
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
variable [package_sem : rabia.examples.rabianet.Assumptions]

open rabia.examples.rabianet rabia_dist

/-- See the file header. -/
abbrev rabia.examples.rabianet.decimal.spec : Prop :=
  ∀ (s : GoString) (mx : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.rabia.examples.rabianet }}
    (App (App (Val (@! rabia.examples.rabianet.decimal)) (Val #s)) (Val #mx))
  {{ (n : w64) (ok : Bool), RET (PairV #n #ok);
      ⌜(if ok then some (uint.nat n) else none) = EtcdGrove.etcd_dist.decimalM s (uint.nat mx)⌝ }}

end spec

end Perennial
