/-
`aaNames(got, always, extra, more)` (`examples/etcd/dist/client/authadmin.go`): whether `got` is `[always]`, or, if
`more`, `always` and `extra` in either order; `got` is only read. Exact: `false` on every other list, the empty one
included. Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- See the file header. -/
abbrev aaNames.spec : Prop :=
  ∀ (sl : GoSlice) (got : List GoString) (always extra : GoString) (more : Bool) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      sl ↦*{dq} got }}
    (App (App (App (App (Val (@! client.aaNames)) (Val #sl)) (Val #always)) (Val #extra)) (Val #more))
  {{ (ok : Bool), RET #ok; sl ↦*{dq} got ∗
      ⌜ok = true ↔ if more then got = [always, extra] ∨ got = [extra, always] else got = [always]⌝ }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
