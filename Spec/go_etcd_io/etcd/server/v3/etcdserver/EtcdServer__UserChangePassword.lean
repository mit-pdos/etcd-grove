/-
`s.UserChangePassword(ctx, r)` (`v3_server.go`): unless the request's password is empty, the
password hashed (`bcrypt.GenerateFromPassword` at the auth store's `BcryptCost()`), the hash put
base64-encoded in `r.HashedPassword` and `r.Password` cleared; then `raftRequest` on
`&pb.InternalRaftRequest{AuthUserChangePassword: r}`. Lean-first (no Rocq counterpart); #101 item 6
(2026-12-21), as `EtcdServer.UserAdd` (the auth plan's E2x), vocabulary `AuthEntry.lean`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__UserAdd
public import Spec.golang_org.x.crypto.bcrypt.Model

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The request `UserChangePassword` proposes for `(name, pw, hpw)`** (the request's `Name`,
`Password` and `HashedPassword` when the handler is called): the name `name`, no password, and as
the hash the request's own `hpw` when `pw` is empty (the handler hashes nothing), otherwise the
standard base64 encoding (`encoding.base64.stdEnc`: the server's own form, which `selectPassword`
decodes to the same bytes) of a stored bcrypt hash of `pw` (`bcrypt.isHashOf`; #101 item 6, 2026-12-21,
until then of some bytes). -/
def changePwProposed (name pw hpw : GoString) (m : apply.ChangePasswordModel) : Prop :=
  m.name = name ∧ m.password = [] ∧ (pw = [] → m.hashed = hpw) ∧
    (pw ≠ [] → ∃ hs : List w8, m.hashed = auth.stdB64Enc hs ∧ bcrypt.isHashOf hs pw)

/-- **`s.UserChangePassword(ctx, r)`** for the request `r` (not nil) with the name `name`, its
passwords owned (the handler writes them), the server's auth store `ast` (its `authStore` field,
read-only) whose `BcryptCost()` returns: the request it proposes is one `changePwProposed name pw
hpw` describes. The proposal is the contract `authRaftOk` for the response type
`*pb.AuthUserChangePasswordResponse`, for any such model of the request (the persistent `Hraft`), as
for the other Auth entry points (`EtcdServer.UserAdd.spec`); the outcome: the hashing's error,
before any proposal (`nil`, the error, one the gRPC layer takes, `applyErrIs`, and `P` back), or
`authEntryOut`. The request is owned as the codec's content (`EtcdPb.authUserChangePasswordReqOwnC`, 2026-12-23, #91): the server writes
its password fields, then freezes it for the proposal; its hidden cells go to protobuf's invariant, which
`proto.MarshalIRR` needs, since `Marshal` writes the size cache.
The request's encoded size is below `EtcdPb.reqSizeMax` (2026-12-23, #91): a real restriction, not a vacuous one. `Marshal`
allocates that size, and Go's `make` panics from `2 ^ 48` bytes on; this says nothing about a call with a larger request, which
Go accepts. It excludes no request that arrives through gRPC (`grpcMsgMax`). -/
abbrev EtcdServer.UserChangePassword.spec : Prop :=
  ∀ (s : Loc) (ctx : GoInterfaceOk) (ast : GoInterfaceOk) (r : Loc) (name pw hpw : GoString)
    (P : IProp GF) (Q : Loc → GoInterface → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      structFieldRef EtcdServer go!"authStore" s ↦□ GoInterface.ok ast ∗
      bcryptCostOk ast ∗
      (∃ c, EtcdPb.authUserChangePasswordReqOwnC r c ∗
        ⌜c.name = name ∧ c.password = pw ∧ c.hashedPassword = hpw ∧
          EtcdPb.authUserChangePasswordReqSize c < EtcdPb.reqSizeMax⌝) ∗
      P ∗
      □ (∀ m : apply.ChangePasswordModel, ⌜changePwProposed name pw hpw m⌝ →
          authRaftOk s ctx (irrUserChangePassword m) etcdserverpb.AuthUserChangePasswordResponse.ty
            P Q) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"UserChangePassword"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗ P) ∨ (applyErrIs err ∗ authEntryOut Q resp err) }}

end spec

end EtcdGrove
end Perennial
