/- Lean-first (no Rocq counterpart).

`(*cache).putW(id, o)` (k8setcd3.go; stage E of 7f-6): makes `o` watcher `id`'s cached object (any
object: G2).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Calls

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI k8s
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj item mstore mcfg state)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- See the file header. -/
abbrev cache.putW.spec : Prop :=
  ∀ (c : StoreCfg GF DObj) (tbl : Loc) (B : Nat) (id : w64) (o : Obj),
  uint.nat o.ResourceVersion' < B →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 ∗ isCacheB c tbl B }}
    (App (App (Val (tbl @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.cache.ty @!! go!"putW")) (Val #id)) (Val #o))
  {{ RET #(); True }}

end spec

end k8s_etcd3
end EtcdGrove
end Perennial
