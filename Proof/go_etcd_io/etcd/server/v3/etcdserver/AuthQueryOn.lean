/-
**The auth queries through the server's proposal, auth on** (#102 item 5, 2026-12-22): `raftRequest` on an admitted
auth query (`apply.authQueryOk`), as the contract its entry point takes (`authRaftOk`): no client update; on success the
frozen reply, the answer of the auth state the entry met (`queryOutOn`). The queries' `AdminOn.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AdminOn

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section pure
variable [GooseExts]

/-- What is read off the stamped request is the request's, but for the principal. -/
theorem authQueryOf_withHeader (rq : apply.IRRModel) (hm : apply.HeaderModel) :
    apply.authQueryOf (apply.withHeader rq hm) = apply.authQueryOf rq := rfl

theorem authQueryOk_withHeader (rq : apply.IRRModel) (hm : apply.HeaderModel) (h : apply.authQueryOk rq) :
    apply.authQueryOk (apply.withHeader rq hm) := h

/-- A query is no transaction: within protobuf's recursion limit. -/
theorem irrDepthOk_of_authQuery {rq : apply.IRRModel} (h : apply.authQueryOk rq) : apply.irrDepthOk rq := by
  have h := h.1
  apply apply.irrDepthOk_of_txn_none
  apply apply.txn_none_of_dispatchKind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro he <;> unfold apply.authQueryOf at h <;> rw [he] at h <;>
    simp at h

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **What the server answers to the query `q` with auth on** (the contract's `Q`; `adminOutOn`'s): on `nil`, `l` holds,
frozen, an answer `a` of the auth state after a prefix `L` of the committed log to the principal the server stamped on the
request, whose header is bound to the call's token `tok`, `L` at the fold of a prefix of the requested log above the
caller's `L₀` (`reqLbRes`). An error says nothing. -/
def queryOutOn (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString) (q : auth.AuthQuery)
    (L₀ : List EntryModel) (l : Loc) (err : GoInterface) : IProp GF :=
  iprop(srvLeadTimeReader s ∗ E.RD ∗
    ((⌜err = GoInterface.nil⌝ ∗ ∃ (hm : apply.HeaderModel) (L : List EntryModel) (a : q.Ans),
        hdrBoundM true s E tok hm ∗ reqLbRes ρ.raft.raft.log ρ.kv L₀ L ∗
        ⌜auth.authQueryAns (kvAuth ρ.kv L) hm.username q a⌝ ∗ apply.authQueryRespRo l q a) ∨
     ⌜err ≠ GoInterface.nil⌝))

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **An auth query's proposal in the mode `on`**, at any header: nothing but the caller's lower bound. -/
theorem reqPropOkM_true_query (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (rq : apply.IRRModel) (L₀ : List EntryModel) (hq : apply.authQueryOk rq) :
    srvReqLogLb (GF := GF) γ L₀ ⊢ reqPropOkM true γ γk Gb rq (fun _ => reqLbRes γ.raft.log γk L₀) := by
  have hoth := authQueryOk_other rq hq
  iintro #HL₀
  iunfold reqPropOkM
  isplitr
  · iapply primaryStamp_other _ _ hoth.2.2.2.2.1
  isplitl
  rotate_left
  · ipureintro
    apply attrIdOk_of_kind
    intro he
    have h := hq.1
    unfold apply.authQueryOf at h; rw [he] at h; simp at h
  iintro %hm
  iunfold reqPropOkOn
  iright
  iright
  iright
  iright
  iright
  iexists L₀
  iframe HL₀
  ipureintro
  exact ⟨authQueryOk_withHeader rq hm hq, rfl⟩

/-- **`raftRequest` on an auth query, auth on**: the contract its entry point takes. -/
theorem authRaftOk_query (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (tok : Option GoString) (rq : apply.IRRModel) (q : auth.AuthQuery) (L₀ : List EntryModel)
    (hid : rq.id = W64 0) (hq : apply.authQueryOk rq) (hqq : apply.authQueryOf rq = some q) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ isServerReqM true s E ρ ∗
      context.isContext ctx cd ∗ context.libCtxOk ctx ∗ auth.ctxToken (GoInterface.ok ctx) tok ∗
      trace.spanCtxOk ctx ∗ context.startTimeOk ctx ∗ srvReqLogLb ρ.raft L₀ ⊢
    authRaftOk s ctx rq (apply.authQueryRespTy q)
      iprop(srvLeadTimeReader s ∗ E.RD ∗ idCred ρ.ids 1 ∗ ∃ F, srvApi.kvLogLb E.γs F)
      (queryOutOn s E ρ tok q L₀) := by
  iintro ⟨#Hpkg, #Hsrv, #Hctx, #Hlib, #HtokC, #Hspc, #Hst, #HL₀⟩
  iunfold authRaftOk
  iintro %p
  iintro !> %Φ ⟨⟨Hrd, Hard, Hcred, %F, #HF⟩, #Hirr, Hhdr⟩ HΦ
  ihave %hau := isServerReqM_au true s E ρ $$ Hsrv
  have hRR := hRR s E ρ
  rw [hau] at hRR
  ihave #HtokR : □ (⌜true = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) $$ []
  · iintro !> -; iexact HtokC
  wp_apply hRR ctx cd tok p rq (fun _ => reqLbRes ρ.raft.raft.log ρ.kv L₀) iprop(True) F hid
      (irrDepthOk_of_authQuery hq) $$ [Hrd Hard Hcred Hhdr] as %resp %err ⟨Hrd, Hard, Hres⟩
  · iframe # Hrd Hard Hcred Hhdr
    isplit
    · itrivial
    iapply reqPropOkMC_intro
    iapply reqPropOkM_true_query ρ.raft ρ.kv _ rq L₀ hq $$ HL₀
  iapply HΦ
  icases Hres with (⟨%Herr, %hm, %rq', %L, %Hwire, -, Hok, -, #HQh, #Hhb⟩ | ⟨%Hre, #HaE, -⟩)
  · subst Herr
    subst Hwire
    iunfold appliedOkM at Hok
    icases Hok with ⟨%x, %x', %o, %skip, -, -, -, -, -, -, -, -, -, -, -, #Hqa⟩
    unfold apply.authQueryAnsIs
    rw [authQueryOf_withHeader, hqq]
    icases Hqa with ⟨%l, %a, %h, #Hro⟩
    isplitl []
    · iapply applyErrIs_nil
    ileft
    isplitr
    · ipureintro; rfl
    iexists l
    isplitr
    · ipureintro; exact h.1
    iunfold queryOutOn
    iframe Hrd Hard
    ileft
    isplitr
    · ipureintro; rfl
    iexists hm, L, a
    iframe Hhb HQh Hro
    ipureintro; exact h.2
  · iframe HaE
    iright
    isplitr
    · ipureintro; exact Hre
    iunfold queryOutOn
    iframe Hrd Hard
    iright
    ipureintro; exact Hre.2

end lemmas

end EtcdGrove
end Perennial
