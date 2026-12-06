/- Lean-first (no Rocq counterpart).

`sortStrings(xs)`: sorts `xs` in place: afterwards it holds a permutation of its strings in
increasing bytewise order (`go.GoStringLt`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI
open github_com.anishathalye.porcupine
open bbolt (Data BktData BoltEnt bktEnts)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

/-- See the file header. -/
abbrev sortStrings.spec : Prop :=
  ∀ (sl : GoSlice) (xs : List GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ sl ↦* xs }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.sortStrings)) (Val #sl))
  {{ (ys : List GoString), RET #(); sl ↦* ys ∗
      ⌜ys.Perm xs ∧ ys.Pairwise fun a b => ¬ go.GoStringLt b a⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
