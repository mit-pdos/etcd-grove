/-
`authStore.Close` (`server/auth/store.go`): the server's `Cleanup` closes the auth store (R2b-3c
part 2, 2026-11-04). Lean-first (no Rocq counterpart); see
`Proof/go_etcd_io/etcd/server/v3/auth/InvAuth.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.auth auth

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- **`as.Close()`**, with the token provider's admin resource (`tpAdmin`, which `AuthDisable` also
takes) and, with auth's names, the apply thread's share of the current backend's name (`closeIn`: the apply
thread has stopped): under `beMu`'s write lock, once no reader is in `lockedReadTx`'s section, the store is
closed for good (`authShutM`: the checks fail with `ErrStopped`), and the backend's whole currency comes out
(`closeOut`), what its release needs (`authBkLife`) before the backend closes; then, under `enabledMu`, if
auth is enabled, the token provider's `disable()`; it returns `nil`. The model's state is unchanged (the
flag is only read). (#102 item 6, 2026-12-22: until then it closed only the provider.) -/
abbrev auth.authStore.Close.spec : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode) (γc : AuthBkNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      tpAdmin st M ∗ closeIn M γc }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"Close")) (Val #()))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ tpAdmin st M ∗
      authShutM M ∗ closeOut M γc }}

end spec

end EtcdGrove
end Perennial
