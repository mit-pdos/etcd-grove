/- Lean-first (no Rocq counterpart).

`failed(rs)`: whether one of the results (read-only here) is `codeErr` (`cErr`): an operation
whose outcome the server does not know (`oneShot` then records the transaction as unknown).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireBuf

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI
open bbolt (Data BktData BoltEnt bktEnts)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

/-- See the file header. -/
abbrev failed.spec : Prop :=
  ∀ (sl : GoSlice) (rs : List ResA) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ resultsOwn dq sl rs }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.failed)) (Val #sl))
  {{ (b : Bool), RET #b; resultsOwn dq sl rs ∗ ⌜b = true ↔ ∃ r ∈ rs, r.code = cErr⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
