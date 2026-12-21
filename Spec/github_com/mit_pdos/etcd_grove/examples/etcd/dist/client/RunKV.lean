/-
`client.RunKV(eps, nodes, ops, ready)` (the kv workload's orchestration): `ready()`, then `kvremote.Orch`, a
panic on porcupine's `Illegal`, then the read of the store without the wrapper (`outsideNamespace(eps)`) and a
panic if it counts a key outside the namespace (etcd-grove#100). Proved for any precondition `OP eps nodes
ops` that splits into one of `Orch` (`Orch.specWith`) and the raw read's (`kvRawRead eps`, `client/NsRead.lean`).
Lean-first (no Rocq counterpart); N7-kv, M1 (`notes/etcd-dist-n7kv.md`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KvDefs
@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : client.Assumptions]

/-- From the precondition `OP` at the endpoints `epsL`, `nodes` and `ops`, `RunKV` does not panic. -/
abbrev RunKV.spec (OP : List GoString → List GoString → w64 → IProp GF) : Prop :=
  ∀ (eps nodes : GoSlice) (epsL ns : List GoString) (ops : w64) (ready : GoFunc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      eps ↦*□ epsL ∗ nodes ↦*□ ns ∗ readySpec ready ∗ OP epsL ns ops }}
    (App (App (App (App (Val (@! client.RunKV)) (Val #eps)) (Val #nodes)) (Val #ops)) (Val #ready))
  {{ (r : client.Result), RET #r; True }}

end spec

end etcd_dist
end EtcdGrove
end Perennial
