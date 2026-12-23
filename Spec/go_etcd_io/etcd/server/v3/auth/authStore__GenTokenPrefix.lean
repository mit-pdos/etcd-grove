/-
`authStore.GenTokenPrefix` (`server/auth/store.go`): the token provider's prefix (C1's A4,
2026-10-29). Lean-first (no Rocq counterpart).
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

/-- **`as.GenTokenPrefix()`** (`as.tokenProvider.genTokenPrefix()`): a prefix with no space
(`tokPrefixOk`), of at most `tokPrefixMax` bytes, on success or the model's `ErrAuthFailed` (the provider's contract). Not in the
off modes (`M.isOn = true`; #89 1d.2 N3: off, the store's invariant holds no provider contract;
`EtcdServer.Authenticate` reaches it only after `CheckPassword`, which fails when auth is disabled). -/
abbrev auth.authStore.GenTokenPrefix.spec : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      ⌜M.isOn = true⌝ }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"GenTokenPrefix")) (Val #()))
  {{ (s : GoString) (err : GoInterface), RET (PairV #s #err);
      (⌜err = GoInterface.nil ∧ tokPrefixOk s ∧ s.length ≤ tokPrefixMax⌝ ∨ authErrOf .authFailed err) }}

end spec

end EtcdGrove
end Perennial
