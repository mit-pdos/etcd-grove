/-
`h.push(d)` (`wait_time.go`, etcd-io/etcd#22495: the deadlines' min-heap). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.wait.TimeList

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI _root_.Perennial.go_etcd_io.etcd.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `h.push(d)`, `*h` the slice `sl` with contents `xs`: `*h` a slice whose contents are a
permutation of `xs ++ [d]` (`append`, then the sift-up's swaps). The heap order is not stated:
`Trigger`'s safety needs only the contents. -/
abbrev wait.deadlineHeap.push.spec : Prop :=
  ∀ (hp : Loc) (sl : GoSlice) (xs : List w64) (d : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.wait ∗ hp ↦ sl ∗ dheapOwn sl xs }}
    (App (Val (hp @!! go.GoType.PointerType wait.deadlineHeap.ty @!! go!"push")) (Val #d))
  {{ RET #(); ∃ (sl' : GoSlice) (ys : List w64), hp ↦ sl' ∗ dheapOwn sl' ys ∗
      ⌜ys.Perm (xs ++ [d])⌝ }}

end spec

end EtcdGrove
end Perennial
