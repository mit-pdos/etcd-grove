/-
**The auth store's `Authenticate` side, as the server sees it** (C1's A4, 2026-10-31): `authnStoreOk`,
the contract `EtcdServer.Authenticate` takes on `s.AuthStore()`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.auth.Reads
public import Proof.go_etcd_io.etcd.server.v3.auth.PwChecked

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The auth store's `Authenticate` side** (persistent; C1's A4, 2026-10-31): the methods
`EtcdServer.Authenticate` calls on it. `CheckPassword(name, pw)`, with the caller's reader resource
`RD` (held and given back: the real method read-locks `enabledMu` and the backend), returns some
revision and an error one the gRPC layer can take (`applyErrIs`). `GenTokenPrefix()` returns a prefix
without spaces (`auth.tokPrefixOk`; at most `auth.tokPrefixMax` bytes; required for an `Authenticate` entry) or `ErrAuthFailed`.
`Revision()` returns. In the store's mode `M` (#84 part 2, (a1)/(a2), 2026-12-06), `CheckPassword`'s
answer (`auth.passwordChecked`: on success auth enabled, the user present at the revision) and
`auth.notEnabled` (its `ErrAuthNotEnabled` only with auth off at a recorded state); until then nothing of
its success. For a caller with a lower bound `n` of the published index, `auth.loginOkIf` (the login good at a
state no older than `n`; #101 item 6). Nothing of `Revision`'s verdict (the token's issue is the apply thread's). Of the kind of `isReqAuth` (`InvRequest.lean`; a module of its own so that the
request path's modules do not rebuild); of the real store, `authnStoreOk_of_authInv`
(`AuthReqDerive.lean`), exported with auth on only (with auth off the store is `NewAuthStore`'s
axiom, which states no such clause). -/
def authnStoreOk (M : auth.AuthMode) (st : GoInterface) (RD : IProp GF) : IProp GF :=
  iprop(∃ ai : GoInterfaceOk, ⌜st = GoInterface.ok ai⌝ ∗
    □ (∀ (name pw : GoString) (n : Nat),
      {{ RD ∗ auth.authPubLbM M n }} (App (App (Val #(methods ai.ty go!"CheckPassword" ai.v)) (Val #name)) (Val #pw))
      {{ (rev : w64) (err : GoInterface), RET (PairV #rev #err); RD ∗ applyErrIs err ∗
        -- (#102 item 6) the last case of `passwordChecked`: the store closed, `ErrStopped`
        auth.passwordChecked M name rev err ∗ auth.notEnabled M err ∗
        auth.loginOkIf M n name pw err }}) ∗
    □ ({{ True }} (App (Val #(methods ai.ty go!"GenTokenPrefix" ai.v)) (Val #()))
      {{ (pre : GoString) (err : GoInterface), RET (PairV #pre #err);
          ⌜err = GoInterface.nil ∧ auth.tokPrefixOk pre ∧ pre.length ≤ auth.tokPrefixMax⌝ ∨ auth.authErrOf .authFailed err }}) ∗
    □ ({{ True }} (App (Val #(methods ai.ty go!"Revision" ai.v)) (Val #()))
      {{ (x : w64), RET #x; True }}))

instance authnStoreOk_persistent (M : auth.AuthMode) (st : GoInterface) (RD : IProp GF) :
    Persistent (authnStoreOk (GF := GF) M st RD) := by
  unfold authnStoreOk; infer_instance

end defs

end EtcdGrove
end Perennial
