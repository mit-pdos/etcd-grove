/- Lean-first (no Rocq counterpart).

`Record(tbl, in, out)` (`export.go`, K8-8): the end of `Apply` for the distributed driver (`RunStore`), which
calls the store itself: an answer with a name becomes the client's cached object (`cache.put`), a watch's last
object the client's watch cache (`cache.putW`), and the table's done counter is counted (`tbl.done.Add(1)`, for
every operation but a watch). Its premise is `cache.put`'s, for the one case that calls it: the answer's object
is a cached object of the configuration (`cachedObjOk`) when the operation is not a watch (`KWatch = 5`), has no
error and has a name.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Calls

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI k8s
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- See the file header. -/
abbrev Record.spec : Prop :=
  ∀ (c : StoreCfg GF DObj) (tbl : Loc) (B : Nat) (x : Input) (y : Output), OutRevsBelow B x y →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 ∗ isCacheB c tbl B ∗
      (⌜x.Kind' ≠ W64 5 ∧ y.Err' = W64 0 ∧ y.Name' ≠ []⌝ -∗ cachedObjOk c (objOfL y)) }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Record)) (Val #tbl)) (Val #x))
      (Val #y))
  {{ RET #(); True }}

end spec

end k8s_etcd3
end EtcdGrove
end Perennial
