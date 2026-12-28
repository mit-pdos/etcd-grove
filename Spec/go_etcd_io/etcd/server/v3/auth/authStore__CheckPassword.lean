/-
`authStore.CheckPassword` (`server/auth/store.go`): the password check of the request side (the auth
plan's E2j, 2026-10-26). Lean-first (no Rocq counterpart); see
`Proof/go_etcd_io/etcd/server/v3/auth/Reads.lean` (`passwordChecked`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.Reads
public import Proof.go_etcd_io.etcd.server.v3.auth.PwChecked

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.auth auth go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- **`as.CheckPassword(username, password)`** with a reader slot of `enabledMu` and of `beMu` and
the backend's read resource `R` (a request's, as the permission checks'): `IsAuthEnabled`, the
user and the revision under the locked read transaction, then bcrypt's comparison of the stored
hash outside the lock; the answer `passwordChecked` (auth enabled, the user in a recorded state and
the revision of a recorded state not earlier than it: the read transaction's view has a state per
bucket; 2026-11-16, until then one recorded state with both, which Go breaks), the slots and `R`
kept; and `notEnabled` (an `ErrAuthNotEnabled` only when auth was off at a recorded state: #84 part
2, (a1)). For a caller with a lower bound `i` of the published index, on success and on `ErrAuthNotEnabled` the
login was good at a state recorded no earlier than `i` (`loginOkIf`: auth off, or the user's stored password
accepts `password`; #101 item 6). Of a store closed because the server has stopped, only `ErrStopped`, with no login
checked (`passwordChecked`; #102 item 6). -/
abbrev auth.authStore.CheckPassword.spec : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode) (username password : GoString) (i : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      enabledRd st M ∗ beRd st R M ∗ R ∗ authPubLbM M i }}
    (App (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"CheckPassword"))
      (Val #username)) (Val #password))
  {{ (rev : w64) (err : GoInterface), RET (PairV #rev #err); enabledRd st M ∗ beRd st R M ∗ R ∗
      passwordChecked M username rev err ∗ notEnabled M err ∗ loginOkIf M i username password err }}

end spec

end EtcdGrove
end Perennial
