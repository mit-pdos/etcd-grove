/- Lean-first (no Rocq counterpart).

`Gen(tbl, id)` (k8s_etcd3.go): `genFrom` of a random number and client `id`'s cached object in the
table `tbl` (`isCache c tbl`), or (stage E of 7f-6) for a watcher a watch (`genWatch` of its
watcher object, or a skipped one): an input `Gen` may return (`GenInA`), its cached object one of
the store `c`
(`cachedIn`): boxed, `Apply`'s input (`kInOk c`), as `Check`'s closure gives `lintest.genSpec`
(stage 7b: the table). (K8-41, I2) With the table's bound `B` (`isCacheB`), every revision the input names
is below `max(floor, B) + 201` (`InRevsBelow`, for any answer), and its precondition string is at most eight
bytes.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.MDefs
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
abbrev Gen.spec : Prop :=
  ∀ (c : StoreCfg GF DObj) (tbl : Loc) (B : Nat) (id f : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 ∗
      isCacheB c tbl B ∗ cacheFloor tbl f }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Gen)) (Val #tbl))
      (Val #id))
  {{ (x : Input), RET #x; ⌜GenInA x ∧ FloorOk f x ∧ x.Client' = id⌝ ∗
      ⌜(∀ y, InRevsBelow (max (uint.nat f) B + 201) x y) ∧ x.PreRV'.length ≤ 8 ∧
        (x.UseCached' = true → uint.nat x.Cached'.ResourceVersion' < B)⌝ ∗ cachedIn c x }}

end spec

end k8s_etcd3
end EtcdGrove
end Perennial
