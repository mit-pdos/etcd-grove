/-
`keepAliveResult(once, stream)`: a checked leaseExpiry's result, with a note of which renewals answered
(`examples/etcd/dist/client/lease.go`; #101 item 2, 2026-12-21). Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- `keepAliveResult(once, stream)`: a checked result. -/
abbrev keepAliveResult.spec : Prop :=
  ∀ (o st : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client }}
    (App (App (Val (@! client.keepAliveResult)) (Val #o)) (Val #st))
  {{ (r : client.Result), RET #r; ⌜r.Checked' = true⌝ }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
