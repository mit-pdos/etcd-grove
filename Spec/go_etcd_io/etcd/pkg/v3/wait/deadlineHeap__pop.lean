/-
`h.pop()` (`wait_time.go`, etcd-io/etcd#22495: the deadlines' min-heap). Lean-first (no Rocq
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

/-- `h.pop()`, `*h` the slice `sl` with contents `xs`, not empty and shorter than `2 ^ 62` (the
sift-down's child index `2*i+2` must not overflow `int`: the code has no overflow check, unlike
`container/heap`'s `down`): it returns the first element `t`, and `*h` is a slice whose contents
`ys` with `t` are a permutation of `xs`. -/
abbrev wait.deadlineHeap.pop.spec : Prop :=
  ∀ (hp : Loc) (sl : GoSlice) (xs : List w64),
  0 < xs.length → xs.length < 2 ^ 62 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.wait ∗ hp ↦ sl ∗ dheapOwn sl xs }}
    (App (Val (hp @!! go.GoType.PointerType wait.deadlineHeap.ty @!! go!"pop")) (Val #()))
  {{ (t : w64), RET #t; ∃ (sl' : GoSlice) (ys : List w64), hp ↦ sl' ∗ dheapOwn sl' ys ∗
      ⌜xs.head? = some t ∧ xs.Perm (t :: ys)⌝ }}

end spec

end EtcdGrove
end Perennial
