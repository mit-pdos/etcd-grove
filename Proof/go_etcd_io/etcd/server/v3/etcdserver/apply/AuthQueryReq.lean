/-
**The auth queries as raft requests, and their results** (#102 item 5, 2026-12-22): the query a request asks
(`authQueryOf`), the requests admitted (`authQueryOk`), and what the apply thread hands the waiter of one
(`authQueryAr`): the reply, frozen, the answer (`auth.authQueryAns`) of the auth state the entry met. The boundary
between the apply layer, which makes it, and the proposer, which reads it. Definitions only.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.AuthQuery
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthClass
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

/-- **An auth query's result `ar`, at the auth state `st` its entry met** (persistent): read-only; without an error, its
response is frozen and holds an answer of `st` to the request's principal (`auth.authQueryAns`). With an error, nothing: the
principal was refused (then the response is an empty one, `authApplierV3`), or the user or role is absent. Nothing for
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
