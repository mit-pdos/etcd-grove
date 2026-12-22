/-
**The auth queries as raft requests** (#102 item 5, 2026-12-22): the query a request asks (`authQueryOf`) and the
requests admitted (`authQueryOk`), purely (their results: `AuthQueryReq.lean`). Definitions only.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.AuthQuery
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthClass

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- **The auth query `rq` asks**, if it is one: by what `dispatch` does with it. -/
def apply.authQueryOf (rq : apply.IRRModel) : Option auth.AuthQuery :=
  match apply.dispatchKind rq with
  | .authUserGet => rq.authUserGet.map .userGet
  | .authUserList => some .userList
  | .authRoleGet => rq.authRoleGet.map .roleGet
  | .authRoleList => some .roleList
  | .authStatus => some .authStatus
  | _ => none

/-- **An admitted auth query**: one of the five, needing the admin permission only if it is a list (`needAdminPermission`
reads every field, `dispatch` the first set: the server proposes the query's field alone). It changes no KV state, no
lease and no auth state. -/
def apply.authQueryOk (rq : apply.IRRModel) : Prop :=
  (apply.authQueryOf rq).isSome = true ∧
    (apply.needAdminPermission rq = true →
      apply.dispatchKind rq = .authUserList ∨ apply.dispatchKind rq = .authRoleList)

end EtcdGrove
end Perennial
