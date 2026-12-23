/-
**etcd's specs of the Auth service's five queries** (#102 item 5): `UserGet`, `UserList`, `RoleGet`, `RoleList` and
`AuthStatus`, what the server registers for them (`etcdAuthQuerySpec`), and the proof that a handler meets it
(`authQueryHandlerOk`), one for the five: they differ in the request's model, the query read off it and the
answer read off the reply (`AuthQueryRpc`). Lean-first (no Rocq counterpart).

**The spec** asks the caller for a lower bound `L₀` of the requested log only (a query changes nothing: no update of the
auth history) and, on success, tells it the reply's content with `queryReplied`: the content is the answer of the auth
state after a requested prefix above `L₀`. An error says nothing.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvAuthQuery
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthQueryOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthService
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthQueryRpc

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **What the answer `a` to the query `q` tells the caller** (persistent; `queryOutOn`'s, less the response's memory):
`a` is the answer of the auth state after a committed prefix `L`, to the principal the server stamped, bound to the
call's token `tok`; `L` is at the fold of a requested prefix above the caller's `L₀` (`reqLbRes`). -/
def queryReplied (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString) (q : auth.AuthQuery)
    (a : q.Ans) (L₀ : List EntryModel) : IProp GF :=
  iprop(∃ (hm : apply.HeaderModel) (L : List EntryModel),
    ⌜auth.authQueryAns (kvAuth ρ.kv L) hm.username q a⌝ ∗ reqLbRes ρ.raft.raft.log ρ.kv L₀ L ∗
    hdrBoundT T E.authMode tok hm)

instance queryReplied_persistent (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (tok : Option GoString) (q : auth.AuthQuery) (a : q.Ans) (L₀ : List EntryModel) :
    Persistent (queryReplied T E ρ tok q a L₀) := by
  unfold queryReplied; infer_instance

/-- **etcd's spec of an auth query** (see the file header): the request's content `m` asks `R.q m`, the reply's `c`
answers `R.ans m c`. -/
def etcdAuthQuerySpecW {ReqC RespC : Type} (R : AuthQueryRpc ReqC RespC) (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcMd → ReqC → (RespC → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md m Φ Ψe =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ L₀ : List EntryModel, srvReqLogLb ρ.raft L₀ ∗
      (∀ c : RespC, queryReplied T E ρ (auth.mdTokenOf md) (R.q m) (R.ans m c) L₀ -∗ Φ c))

end defsHF

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

open Iris.ProofMode in
/-- **A query's handler meets its spec**, from the spec of the `*AuthServer`'s method `m` (`hw`), of the server's
method of the same name (`hin`) and of `raftRequest` (`hRR`), and what the messages' models are: the decoded request
gives the server method's precondition (`hrecv`), the frozen reply holding an answer is one grpc sends (`hsend`), and
the reply is none of the KV service's, which the log interceptor reads (`hnk`). -/
theorem authQueryHandlerOk {Req Rep : ProtoMsg GF} (m : GoString) (R : AuthQueryRpc Req.M Rep.M) (rqOf : Req.M → apply.IRRModel) (ReqP : Loc → Req.M → IProp GF)
    [∀ r x, Persistent (ReqP r x)] (hnk : ¬ kvRespTy Rep.ty)
    (hw : authWrapSpec (GF := GF) (hG := hG) m)
    (hin : ∀ (s : Loc) (ctx : GoInterfaceOk) (r : Loc) (x : Req.M) (P : IProp GF) (Q : Loc → GoInterface → IProp GF),
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ReqP r x ∗ P ∗
          authRaftOk s ctx (rqOf x) (apply.authQueryRespTy (R.q x)) P Q }}
        (App (App (Val (srvM s m)) (Val #(GoInterface.ok ctx))) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyErrIs err ∗ authEntryOut Q resp err }})
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG))
    (hrecv : ∀ r x, Req.recv r x ⊢ ReqP r x)
    (hid : ∀ x, (rqOf x).id = W64 0) (hq : ∀ x, apply.authQueryOk (rqOf x))
    (hqq : ∀ x, apply.authQueryOf (rqOf x) = some (R.q x))
    (hsend : ∀ l x (a : (R.q x).Ans), apply.authQueryRespRo l (R.q x) a ⊢ ∃ c, Rep.send l c ∗ ⌜R.ans x c = a⌝)
    (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        authServerIs p s ∗ isServerReqM true s E ρ ∗ □ (|==> idCred ρ.ids 1) ⊢
      grpcHandlerOwnOkMd (Req := Req) (Rep := Rep)
        (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! m)
        (authSlot s E) (etcdAuthQuerySpecW R (srvTLSId s) E ρ) := by
  iintro ⟨#Pv, #Ps, #Has, #Hsrv, #HNR⟩
  unfold grpcHandlerOwnOkMd
  iintro %x %Φ %Ψe %ci %cd %r !> %Ψ ⟨Hslot, #Hctx, #Hrc, #Hr, -, Hspec⟩ HΨ
  ihave HΨ := srvOut_other4 _ hnk $$ HΨ
  ihave #Hreq := hrecv r x $$ Hr
  iunfold authSlot at Hslot
  icases Hslot with ⟨Hlt, Hrd⟩
  iunfold grpcSpecAt at Hspec
  icases Hspec with ⟨%md, #Hmd, Hspec⟩
  ihave #HtokC := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  iunfold etcdAuthQuerySpecW at Hspec
  icases Hspec with ⟨#HΨe, %L₀, #HL₀, Hk⟩
  ihave Hid0 := HNR
  imod Hid0 with Hid
  imod (kvLogLb_nil (GF := GF) E.γs) with #HF
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  ihave #Hra := authRaftOk_query hRR s E ρ ci cd (auth.mdTokenOf md) (rqOf x) (R.q x) L₀ (hid x) (hq x) (hqq x) $$ []
  · iframe #
  ihave #Hin : authInnerOk s m (GoInterface.ok ci) r
      iprop(srvLeadTimeReader s ∗ E.RD ∗ idCred ρ.ids 1 ∗ ∃ F, srvApi.kvLogLb E.γs F)
      (queryOutOn s E ρ (auth.mdTokenOf md) (R.q x) L₀) $$ []
  · iunfold authInnerOk
    iintro !> %Ψ' HP' HΨ'
    iapply (hin s ci r x iprop(srvLeadTimeReader s ∗ E.RD ∗ idCred ρ.ids 1 ∗ ∃ F, srvApi.kvLogLb E.γs F)
      (queryOutOn s E ρ (auth.mdTokenOf md) (R.q x) L₀)) $$ [HP'] HΨ'
    isplitl []
    · iexact Ps
    isplitl []
    · iexact Hreq
    isplitl [HP']
    · iexact HP'
    iexact Hra
  iapply (hw p s ci r iprop(srvLeadTimeReader s ∗ E.RD ∗ idCred ρ.ids 1 ∗ ∃ F, srvApi.kvLogLb E.γs F)
      (queryOutOn s E ρ (auth.mdTokenOf md) (R.q x) L₀)) $$ [Hlt Hrd Hid]
  · isplitl []
    · iexact Pv
    isplitl []
    · iexact Has
    isplitl [Hlt Hrd Hid]
    · isplitl [Hlt]
      · iexact Hlt
      isplitl [Hrd]
      · iexact Hrd
      isplitl [Hid]
      · iexact Hid
      iexists []; iexact HF
    iexact Hin
  inext
  iintro %resp %err Hout
  ihave ⟨#HSe, Hout⟩ := authWrapOut_srvErrOk _ resp err $$ Hout
  ihave Hed := handlerErrOut_allSrv (GF := GF) Ψe err $$ HΨe HSe
  iapply HΨ
  iframe Hed HSe
  iunfold authWrapOut at Hout
  iunfold queryOutOn at Hout
  iunfold authSlot
  icases Hout with (⟨%He, Hlt, Hrd, (⟨-, %hm, %L, %a, #Hhb, #HL, %ha, #Hro⟩ | %Hne)⟩ | ⟨%He, -, %e0, -, Hlt, Hrd, -⟩)
  · iframe Hlt Hrd
    iintro -
    ihave ⟨%c, #Hc, %hc⟩ := hsend resp x a $$ Hro
    iexists c
    iframe Hc
    iapply Hk
    unfold queryReplied
    iexists hm, L
    iframe HL
    isplitr
    · ipureintro; rw [hc]; exact ha
    ihave %hau := isServerReqM_au true s E ρ $$ Hsrv
    irevert Hhb
    rw [hau]
    iintro #Hhb
    iapply hdrBoundM_tok s E (auth.mdTokenOf md) hm $$ Hhb
  · exact absurd rfl Hne
  · iframe Hlt Hrd
    iintro %hn
    exact absurd hn He.2

end proof

end v3rpc
end EtcdGrove
end Perennial
