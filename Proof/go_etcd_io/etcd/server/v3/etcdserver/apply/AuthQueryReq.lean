/-
**The auth queries' results** (#102 item 5, 2026-12-22): what the apply thread hands the waiter of a query
(`authQueryAr`; the query a request asks is `authQueryOf`, `AuthQueryKind.lean`): the reply, frozen, the answer (`auth.authQueryAns`) of the auth state the entry met. The boundary
between the apply layer, which makes it, and the proposer, which reads it. Definitions only.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthQueryKind
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvUber
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGetResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserListResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGetResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleListResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthStatusResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

/-- The type of a query's response (`Result.Resp` points to one). -/
@[reducible] def apply.authQueryRespTy [GooseExts] [GoGlobalContext] : auth.AuthQuery → go.GoType
  | .userGet _ => etcdserverpb.AuthUserGetResponse.ty
  | .userList => etcdserverpb.AuthUserListResponse.ty
  | .roleGet _ => etcdserverpb.AuthRoleGetResponse.ty
  | .roleList => etcdserverpb.AuthRoleListResponse.ty
  | .authStatus => etcdserverpb.AuthStatusResponse.ty

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The queries whose application may take the backend's batch lock**, and so run the hook: `RoleList` (`GetAllRoles`,
`schema/auth_roles.go`) and `RoleGet` (its check's `HasRole`). -/
def apply.authQueryLocks : auth.AuthQuery → Prop
  | .roleGet _ | .roleList => True
  | _ => False

/-- **A query's reply `resp` holding the answer `a`, frozen** (persistent; as `adminRespRo`'s): the backend completes it
(`resp.Header = a.newHeader()`) and nothing writes it later. -/
def apply.authQueryRespRo (resp : Loc) : (q : auth.AuthQuery) → q.Ans → IProp GF
  | .userGet _, roles => iprop(∃ c : EtcdPb.AuthUserGetRespC, EtcdPb.authUserGetRespRoC resp c ∗ ⌜c.roles = roles⌝)
  | .userList, names => iprop(∃ c : EtcdPb.AuthUserListRespC, EtcdPb.authUserListRespRoC resp c ∗ ⌜c.users = names⌝)
  | .roleGet _, ps => iprop(∃ c : EtcdPb.AuthRoleGetRespC, EtcdPb.authRoleGetRespRoC resp c ∗
      ⌜c.perm.map (fun k => (⟨k.permType, k.key, k.rangeEnd⟩ : auth.PermW)) = ps⌝)
  | .roleList, names => iprop(∃ c : EtcdPb.AuthRoleListRespC, EtcdPb.authRoleListRespRoC resp c ∗ ⌜c.roles = names⌝)
  | .authStatus, a => iprop(∃ c : EtcdPb.AuthStatusRespC, EtcdPb.authStatusRespRoC resp c ∗
      ⌜c.enabled = a.1 ∧ c.authRevision = a.2⌝)

instance apply.authQueryRespRo_persistent (resp : Loc) (q : auth.AuthQuery) (a : q.Ans) :
    Persistent (apply.authQueryRespRo (GF := GF) resp q a) := by
  cases q <;> unfold apply.authQueryRespRo <;> infer_instance

/-- **A query's reply for the deferred warnings of `dispatch`** (persistent; `adminRespRo` at the query's response type):
frozen, or, of a request that failed, nil. (A refused principal's is an empty reply, frozen.) -/
def apply.queryRespRo (resp : Loc) (err : GoInterface) : auth.AuthQuery → IProp GF
  | .userGet _ => apply.adminRespRo (EtcdPb.pbAuthUserGetRespC (GF := GF)) resp err
  | .userList => apply.adminRespRo (EtcdPb.pbAuthUserListRespC (GF := GF)) resp err
  | .roleGet _ => apply.adminRespRo (EtcdPb.pbAuthRoleGetRespC (GF := GF)) resp err
  | .roleList => apply.adminRespRo (EtcdPb.pbAuthRoleListRespC (GF := GF)) resp err
  | .authStatus => apply.adminRespRo (EtcdPb.pbAuthStatusRespC (GF := GF)) resp err

instance apply.queryRespRo_persistent (resp : Loc) (err : GoInterface) (q : auth.AuthQuery) :
    Persistent (apply.queryRespRo (GF := GF) resp err q) := by
  cases q <;> unfold apply.queryRespRo <;> infer_instance

/-- **What an applier's method for the query `q` returns to `user`** (persistent) at the history `hs`: an error, one of
the auth package's, or no error and the answer of the latest state, frozen. That `user` may ask it is not said of the list queries, whose check is `Apply`'s,
before the dispatch (`adminPassL`).

The margin: at an error it does not say why. Go fails here only for a `user` who may not ask (`UserGet`, `RoleGet`) or an
absent user or role; the lists and `AuthStatus` never fail. Kept weak, since no client can use the reason: at the client
an error may also be a timeout. -/
def apply.queryOut (hs : List auth.AuthState) (user : GoString) (q : auth.AuthQuery) (resp : Loc) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err ≠ GoInterface.nil⌝ ∗ authErrVarAnyIs err) ∨ ∃ (sta : auth.AuthState) (a : q.Ans),
    ⌜err = GoInterface.nil ∧ hs.getLast? = some sta ∧ (¬ q.isList → auth.authQueryMay sta user q) ∧ auth.authQueryIs sta q a⌝ ∗
    apply.authQueryRespRo resp q a)

instance apply.queryOut_persistent (hs : List auth.AuthState) (user : GoString) (q : auth.AuthQuery) (resp : Loc)
    (err : GoInterface) : Persistent (apply.queryOut (GF := GF) hs user q resp err) := by
  unfold apply.queryOut; infer_instance

open Iris.ProofMode in
/-- A query's error is one of the auth package's, or none. -/
theorem apply.queryOut_errVar (hs : List auth.AuthState) (user : GoString) (q : auth.AuthQuery) (resp : Loc)
    (err : GoInterface) : apply.queryOut hs user q resp err ⊢ authErrVarAnyIs (GF := GF) err := by
  unfold apply.queryOut
  iintro (⟨-, H⟩ | ⟨%sta, %a, %h, -⟩)
  · iexact H
  · iunfold authErrVarAnyIs; ileft; ipureintro; exact h.1

/-- **An auth query's result `ar`, at the auth state `st` its entry met** (persistent): read-only; without an error, its
response is frozen and holds an answer of `st` to the request's principal (`auth.authQueryAns`). With an error, nothing,
though once dispatched Go fails only for a principal who may not ask (then the response is an empty one, `authApplierV3`)
or an absent user or role, and never for the lists or `AuthStatus`: a margin kept because no client can use the reason (at
the client an error may also be a timeout). Nothing for
another request, or an entry that was skipped or refused before the dispatch (`out`). -/
def apply.authQueryAr (ar : Loc) (rq : apply.IRRModel) (st : auth.AuthState) (out : apply.ApplyOut) : IProp GF :=
  match apply.authQueryOf rq with
  | none => iprop(True)
  | some q => iprop(⌜∀ o b, out ≠ .dispatched o b⌝ ∨
      ∃ v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result, ar ↦□ v ∗
        (⌜v.Err' ≠ GoInterface.nil⌝ ∨ ∃ (resp : Loc) (a : q.Ans),
          ⌜v.Resp' = interface.mkOk (go.GoType.PointerType (apply.authQueryRespTy q)) #resp ∧
            auth.authQueryAns st (apply.principalOf rq).Username' q a⌝ ∗
          apply.authQueryRespRo resp q a))

instance apply.authQueryAr_persistent (ar : Loc) (rq : apply.IRRModel) (st : auth.AuthState) (out : apply.ApplyOut) :
    Persistent (apply.authQueryAr (GF := GF) ar rq st out) := by
  unfold apply.authQueryAr; split <;> infer_instance

/-- Of a request that is no auth query, nothing. -/
theorem apply.authQueryAr_other (ar : Loc) (rq : apply.IRRModel) (st : auth.AuthState) (out : apply.ApplyOut)
    (h : apply.authQueryOf rq = none) : ⊢ apply.authQueryAr (GF := GF) ar rq st out := by
  unfold apply.authQueryAr; rw [h]; exact BI.true_intro

/-- **An auth query's answer `resp`, as the server returns it on success**, at the auth state `st` its entry met
(persistent): its frozen response holds an answer of `st` to the request's principal. Nothing of another request. -/
def apply.authQueryAnsIs (resp : GoInterface) (rq : apply.IRRModel) (st : auth.AuthState) : IProp GF :=
  match apply.authQueryOf rq with
  | none => iprop(True)
  | some q => iprop(∃ (l : Loc) (a : q.Ans),
      ⌜resp = interface.mkOk (go.GoType.PointerType (apply.authQueryRespTy q)) #l ∧
        auth.authQueryAns st (apply.principalOf rq).Username' q a⌝ ∗ apply.authQueryRespRo l q a)

instance apply.authQueryAnsIs_persistent (resp : GoInterface) (rq : apply.IRRModel) (st : auth.AuthState) :
    Persistent (apply.authQueryAnsIs (GF := GF) resp rq st) := by
  unfold apply.authQueryAnsIs; split <;> infer_instance

open Iris.ProofMode in
/-- **The answer from the result**: dispatched, without an error. -/
theorem apply.authQueryAnsIs_of_ar (ar : Loc) (rq : apply.IRRModel) (st : auth.AuthState) (o : apply.Outcome)
    (b : Bool) (v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result) (hv : v.Err' = GoInterface.nil) :
    apply.authQueryAr (GF := GF) ar rq st (.dispatched o b) -∗ ar ↦□ v -∗ apply.authQueryAnsIs v.Resp' rq st := by
  unfold apply.authQueryAr apply.authQueryAnsIs
  split
  · iintro - -; itrivial
  · iintro (%h | ⟨%v', #Hv', H⟩) #Hv
    · exact absurd rfl (h o b)
    icombine Hv Hv' gives %Heq
    subst Heq
    icases H with (%h | ⟨%l, %a, %h, #Hr⟩)
    · exact absurd hv h
    iexists l, a
    iframe Hr
    ipureintro; exact h

end defs

end EtcdGrove
end Perennial
