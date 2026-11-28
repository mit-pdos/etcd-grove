/-
`(*errors.joinError).Unwrap()` (go1.27.3 `src/errors/join.go`: `func (e *joinError) Unwrap() []error
{ return e.errs }`): returns its `errs` field. Perennial's model of `errors` translates `Join` but not
`joinError`'s methods (`Perennial/Code/errors.toml`'s `translate` list: `errorString*` but no
`joinError*`), so the method has no body in the semantics: the trust boundary, an axiom
(`Proof/errors/joinError__Unwrap.lean`), until Perennial translates it (`notes/perennial-changes.md`).
`errors.Is` calls it on an `errors.Join` error (etcd-io/etcd#19935's `watcher.Close`). Lean-first (no
Rocq counterpart).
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
abbrev errors.joinError.Unwrap.spec : Prop :=
  ∀ (l : Loc) (s : GoSlice),
  {{ (l.[_root_.Perennial.errors.joinError, go!"errs"] ↦□ s : IProp GF) }}
    (App (Val #(methods (go.GoType.PointerType _root_.Perennial.errors.joinError.ty) go!"Unwrap" #l))
      (Val #()))
  {{ RET #s; True }}

end spec

end EtcdGrove
end Perennial
