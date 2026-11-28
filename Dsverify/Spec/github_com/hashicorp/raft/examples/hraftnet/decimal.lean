/- Lean-first (no Rocq counterpart).

`hraftnet.decimal(s, max)`'s spec (the hraft kit's deployment check, notes/dsv-hraft.md, "The
deployment"): etcd/dist's `deployment.decimal` (copied verbatim, so its spec is the same):
`(n, true)` for the value `n` of `s` as a canonical decimal numeral of at most five digits, at most
`max` (`decimalM`); otherwise `false`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.Base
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
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.Assumptions]

open github_com.hashicorp.raft.examples.hraftnet

/-- See the file header. -/
abbrev github_com.hashicorp.raft.examples.hraftnet.decimal.spec : Prop :=
  ∀ (s : GoString) (mx : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.decimal)) (Val #s)) (Val #mx))
  {{ (n : w64) (ok : Bool), RET (PairV #n #ok);
      ⌜(if ok then some (uint.nat n) else none) = EtcdGrove.etcd_dist.decimalM s (uint.nat mx)⌝ }}

end spec

end Perennial
