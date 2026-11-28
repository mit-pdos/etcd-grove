/-
`errors.Join(errs...)`, with what it returns (go1.27.3 `src/errors/join.go`): `nil` exactly when every
error of `errs` is `nil`, otherwise a fresh `*joinError` whose `errs` field holds the non-`nil` ones, in
order, never written again (`joinError` has no method that writes it). So the result's error tree is
known: `errors.Is` on it walks those errors (`Proof/errors/JoinTree.lean`; etcd-io/etcd#19935's
`watcher.Close` joins its streams' close errors and calls `errors.Is` on the join). The slice is only
read. Proved (`Proof/errors/JoinPtr.lean`) over Perennial's translation of Go's `Join`. The weaker
`errors.Join.spec` (`Spec/errors/Join.lean`) is the `nil` half. Lean-first (no Rocq counterpart).
-/
module

public import Perennial.Proof.errors.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev errors.JoinPtr.spec : Prop :=
  ∀ (sl : GoSlice) (dq : DFrac) (es : List GoInterface),
  {{ (sl ↦*{dq} es : IProp GF) }}
    (App (Val (@! _root_.Perennial.errors.Join)) (Val #sl))
  {{ (e : GoInterface), RET #e; sl ↦*{dq} es ∗
      (⌜e = interface.nil ∧ ∀ x ∈ es, x = interface.nil⌝ ∨
        ∃ (l : Loc) (s : GoSlice),
          ⌜e = interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.joinError.ty) #l⌝ ∗
          l.[_root_.Perennial.errors.joinError, go!"errs"] ↦□ s ∗
          s ↦*□ es.filter (· ≠ interface.nil)) }}

end spec

end EtcdGrove
end Perennial
