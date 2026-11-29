/- Lean-first (no Rocq counterpart).

`Seeded.NewCache(clients, ops)` (`export.go`, K8-8): `newWCache(clients, clients*ops, s.st0.rv)`, the
driver's cache floored at the seeded store's revision; `newWCache`'s spec at that floor.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Calls

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI k8s
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj item mstore mcfg state Seeded)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- See the file header. -/
abbrev Seeded.NewCache.spec : Prop :=
  ∀ (c : StoreCfg GF DObj) (B : Nat) (s : Seeded) (clients ops : w64), uint.Z s.st0'.rv' < 2 ^ 62 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 }}
    (App (App (Val #(methods Seeded.ty go!"NewCache" #s)) (Val #clients)) (Val #ops))
  {{ (tbl : Loc), RET #tbl; isCacheB c tbl B ∗ cacheFloor tbl s.st0'.rv' }}

end spec

end k8s_etcd3
end EtcdGrove
end Perennial
