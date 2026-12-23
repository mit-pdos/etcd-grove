/-
**The served `Authenticate`'s proposal with auth on** (C1's A4, 2026-10-31; `notes/c1-plan.md`).
`EtcdServer.Authenticate` proposes `&pb.InternalRaftRequest{Authenticate: {Name, SimpleToken}}`
(`irrAuthenticate ⟨name, [], pre⟩`: no password, checked before), which the mode `on` admits with pure facts only (`reqPropOkOn`'s third case:
`adminPropOk`'s `.authenticate` clause, the prefix's `auth.tokPrefixOk`; no admin permission, no
history update):
- `adminPropOk_authenticate`, `reqPropOkM_true_authn`: the admission.
- `appliedOkM_authn`: the law that reads an `Authenticate`'s answer out of `raftRequest`'s success
  (`appliedOkM true`'s `authnAnsM` at `.on γa`): an `*AuthenticateResponse` whose token was issued
  to the request's user.
- `authnRaft_on`: one round, `raftRequest.spec` with auth on on the request: on `nil` that response;
  (#84 part 2 (a2), (S2), 2026-12-06) on an error, which (`authnErrIs`), and `ErrAuthNotEnabled` only
  with auth off (`auth.notEnabled`).
- `apply.authErrOf_authErrVarAnyIs`, `notEnabled_of_readErrIs`, `notEnabled_of_authNA`: the error facts the
  sources give, as `Authenticate`'s post states them.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateRequestWire
public import Proof.go_opentelemetry_io.otel.trace.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AdminOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthWhy

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section pure
variable [GooseExts] [go_gctx : GoGlobalContext]

theorem dispatchKind_irrAuthenticate (name pre : GoString) (hm : apply.HeaderModel) :
    apply.dispatchKind (apply.withHeader (irrAuthenticate ⟨name, [], pre⟩) hm) = .authenticate := by
  simp [apply.dispatchKind, apply.withHeader, irrAuthenticate, apply.irrEmpty]

/-- **An `Authenticate`'s request to raft leaves room for its header** (landing B1 of #91, 2026-12-23): the name from the
client's request `⟨name, pw, []⟩`, below `EtcdPb.reqSizeMax`, no password, and the provider's prefix. -/
theorem irrSizeOk_authenticate (name pw pre : GoString)
    (h : EtcdPb.authenticateReqSize ⟨name, pw, []⟩ < EtcdPb.reqSizeMax) (hp : pre.length ≤ auth.tokPrefixMax) :
    EtcdPb.irrSizeOk { EtcdPb.irrEmpty with authenticate := some ⟨name, [], pre, []⟩ } := by
  have hpre : EtcdPb.lenSize pre ≤ 26 := by
    unfold auth.tokPrefixMax at hp
    have := EtcdPb.varintSize_le_nine (n := pre.length) (by omega)
    unfold EtcdPb.lenSize; split <;> omega
  have hsz : EtcdPb.internalAuthReqSize ⟨name, [], pre, []⟩ < 2 ^ 48 - 2 ^ 20 + 32 := by
    unfold EtcdPb.authenticateReqSize EtcdPb.reqSizeMax at h
    have h0 : EtcdPb.lenSize [] = 0 := rfl
    unfold EtcdPb.internalAuthReqSize
    simp only [List.length_nil, h0] at h ⊢
    omega
  have hvz := EtcdPb.varintSize_le_nine (Nat.lt_trans hsz (by decide))
  unfold EtcdPb.irrSizeOk EtcdPb.irrHdrRoom EtcdPb.irrSize
  simp only [EtcdPb.irrEmpty, Option.map_none, EtcdPb.optLenSizeT, List.length_nil, EtcdPb.varSize,
    ite_true]
  dsimp only [EtcdPb.irrWAuthenticate, Option.map_some]
  omega

/-- **The request is admitted**, for a prefix the provider makes. -/
theorem adminPropOk_authenticate (name pre : GoString) (h : auth.tokPrefixOk pre) :
    adminPropOk (irrAuthenticate ⟨name, [], pre⟩) :=
  ⟨by simp only [apply.adminKindOk]
      simp only [apply.dispatchKind, irrAuthenticate, apply.irrEmpty]
      simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp [apply.needAdminPermission], ?_⟩
      intro am h'; cases h'; exact h,
   by simp [apply.noSideEffect, irrAuthenticate, apply.irrEmpty],
   by simp [irrAuthenticate, apply.irrEmpty],
   rolesSorted_srvAuthSt0⟩

end pure

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The proposal's permission in the mode `on`**: admitted, at any header, with the result the
step's determinacy at the commit (`adminPropRes`). -/
theorem reqPropOkM_true_authn (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (name pre : GoString) (h : auth.tokPrefixOk pre) :
    ⊢ reqPropOkM (GF := GF) true γ γk Gb (irrAuthenticate ⟨name, [], pre⟩)
        (fun hm => adminPropRes γk (apply.withHeader (irrAuthenticate ⟨name, [], pre⟩) hm)) := by
  iunfold reqPropOkM
  isplitr
  · iapply primaryStamp_other _ _ (by simp [apply.dispatchKind, irrAuthenticate, apply.irrEmpty])
  isplitl
  rotate_left
  · ipureintro
    exact attrIdOk_of_kind _ _ (by simp [apply.dispatchKind, irrAuthenticate, apply.irrEmpty])
  iintro %hm
  iunfold reqPropOkOn
  iright
  iright
  ileft
  ipureintro
  exact ⟨adminPropOk_authenticate name pre h, by simp [apply.needAdminPermission, apply.withHeader,
      irrAuthenticate, apply.irrEmpty], rfl⟩

/-- **An `Authenticate`'s answer, read out of `raftRequest`'s success** (with auth on at `γa`):
an `*AuthenticateResponse` `rp`, frozen (`EtcdPb.authenticateRespRoC`, no unknown fields; #81 R-W D10),
whose token was issued to the request's user, at a positive index (`auth.tokIdxPos`; #84 part 2 A′). -/
theorem appliedOkM_authn (E : apply.AEnv GF) (ρ : ReqNames) (γa : auth.AuthNames)
    (hγa : E.authMode = .on γa) (rq' : apply.IRRModel) (F : mvcc.Log) (resp : GoInterface)
    (L : List EntryModel) (hk : apply.dispatchKind rq' = .authenticate) :
    appliedOkM true E ρ rq' F resp L ⊢
      ∃ (am : apply.AuthenticateModel) (rp : Loc) (c : EtcdPb.AuthenticateRespC),
        ⌜rq'.authenticate = some am ∧
          resp = interface.mkOk (go.GoType.PointerType etcdserverpb.AuthenticateResponse.ty) #rp⌝ ∗
        EtcdPb.authenticateRespRoC rp c ∗ ⌜c.uf = []⌝ ∗ auth.tokIssued γa c.token am.name ∗
        ⌜auth.tokIdxPos c.token⌝ := by
  unfold appliedOkM authnAnsM
  simp only [hγa]
  iintro H
  icases H with ⟨%x, %x', %o, %skip, -, -, -, -, -, -, Ha, -⟩
  icases Ha with (%Hn | ⟨%am, %rp, %v, %Hp, Hrp, %Hvu, #Ht, %Htip⟩)
  · exact absurd hk Hn
  iexists am, rp, v
  isplitr
  · ipureintro; exact Hp
  iframe Hrp Ht
  ipureintro; exact ⟨Hvu, Htip⟩

/-- **A read-index error is not `ErrAuthNotEnabled`** (#84 part 2 (a2)): `readErrIs`'s and the auth
package's are told apart (`readErrIs_authErrVarAnyIs`). -/
theorem notEnabled_of_readErrIs (M : auth.AuthMode) (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      readErrIs err -∗ auth.notEnabled M err := by
  iintro #Hpa #Hpe #Hr
  unfold auth.notEnabled
  iintro !> #Ha
  ihave #Hv := apply.authErrOf_authErrVarAnyIs _ err $$ Hpa Ha
  ihave #Hpp : (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors) $$ []
  · isplitl []
    · iexact Hpa
    · iexact Hpe
  ihave %Hn := readErrIs_authErrVarAnyIs err $$ Hpp Hr Hv
  exact absurd Hn hne

/-- **A proposal's error, for an `Authenticate`, is not `ErrAuthNotEnabled`** (#84 part 2 (a2)):
`raftRequest`'s (a6) conjunct, at a request with an `Authenticate`. -/
theorem notEnabled_of_authNA (M : auth.AuthMode) (rq : apply.IRRModel) (err : GoInterface)
    (h : rq.authenticate ≠ none) :
    □ (⌜rq.authenticate ≠ none⌝ -∗ auth.authErrOf .authNotEnabled err -∗ False) ⊢
      auth.notEnabled (GF := GF) M err := by
  iintro #H
  unfold auth.notEnabled
  iintro !> #Ha
  ihave HF := H $$ %h Ha
  iexfalso
  iexact HF

/-- **One round of `Authenticate`'s proposal** (`raftRequest.spec` with auth on, on `irrAuthenticate`):
the run's slots back, the error one the gRPC layer can take, and on `nil` an
`*AuthenticateResponse`, frozen (`EtcdPb.authenticateRespRoC`, no unknown fields; #81 R-W D10), whose token
was issued to `name`; (#84 part 2 (a2), (S2), 2026-12-06) on an error, `ErrAuthNotEnabled` only with auth
off (the apply's verdict, (a5)'s tie; the proposal's, never, (a6)), and which (`authnErrIs`: the
apply's an auth error variable's, the proposal's `propFailIs`). -/
theorem authnRaft_on (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γa : auth.AuthNames) (hγa : E.authMode = .on γa)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (p : Loc) (name pre : GoString)
    (hpre : auth.tokPrefixOk pre) (F : mvcc.Log) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM true s E ρ ∗ srvLeadTimeReader s ∗ E.RD ∗ idCred ρ.ids 1 ∗
        context.isContext ctx cd ∗ context.libCtxOk ctx ∗ trace.spanCtxOk ctx ∗
        context.startTimeOk ctx ∗ irrReqOwn p (irrAuthenticate ⟨name, [], pre⟩) ∗
        srvApi.kvLogLb E.γs F }}
      (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"raftRequest"))
        (Val #(GoInterface.ok ctx))) (Val #p))
    {{ (resp err : GoInterface), RET (PairV #resp #err); srvLeadTimeReader s ∗ E.RD ∗
        applyErrIs err ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ (rp : Loc) (c : EtcdPb.AuthenticateRespC),
            ⌜resp = interface.mkOk (go.GoType.PointerType etcdserverpb.AuthenticateResponse.ty) #rp⌝ ∗
            EtcdPb.authenticateRespRoC rp c ∗ ⌜c.uf = []⌝ ∗ auth.tokIssued γa c.token name ∗
            ⌜auth.tokIdxPos c.token⌝) ∨
         ⌜resp = GoInterface.nil ∧ err ≠ GoInterface.nil⌝ ∗ auth.notEnabled (.on γa) err ∗
           authnErrIs err) }} := by
  iintro %Φ ⟨#Hpkg, #Hsrv, Hlt, Hrd, Hid, #Hctx, #Hlib, #Hspc, #Hst, Hirr, #HF⟩ HΦ
  -- (perheap C1a) some token of the context (`libCtxOk`'s incoming part): `Authenticate` reads none
  -- (`processInternalRaftRequestOnce` skips `AuthInfoFromCtx`), its header's user empty
  ihave ⟨%tok, #Htk⟩ := auth.ctxToken_of_libCtxOk ctx $$ Hlib
  ihave #HtokR : □ (⌜true = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) $$ []
  · iintro !> -; iexact Htk
  have hRR := hRR s E ρ
  ihave %hau := isServerReqM_au true s E ρ $$ Hsrv
  rw [hau] at hRR
  ihave #Hperm0 := reqPropOkM_true_authn (GF := GF) ρ.raft ρ.kv
    (hdrBoundM true s E tok) name pre hpre
  ihave Hperm := reqPropOkMC_intro _ _ _ _ _ _ $$ Hperm0
  ihave Hperm := and_intro (PROP := IProp GF) true_intro .rfl $$ Hperm
  wp_apply hRR ctx cd tok p (irrAuthenticate ⟨name, [], pre⟩) _ iprop(True) F rfl (apply.irrDepthOk_of_txnW_none rfl) $$ [Hlt Hrd Hid Hirr Hperm]
    as %resp %err ⟨Hlt, Hrd, Hres⟩
  · iframe; iframe #
  icases Hres with (⟨%Herr, %hm, %rq', %L, %Hwire, -, Hok, -, -, -⟩ | ⟨%Hre, #HaE, Hx⟩)
  · subst Herr
    have hrq := Hwire
    have hk : apply.dispatchKind rq' = .authenticate := by
      rw [hrq]; exact dispatchKind_irrAuthenticate name pre hm
    ihave ⟨%am, %rp, %v, %Hp, Hrp, %Hvu, #Ht, %Htip⟩ := appliedOkM_authn E ρ γa hγa rq' F resp L hk $$ Hok
    obtain ⟨Ham, Hresp⟩ := Hp
    have hname : am.name = name := by
      rw [hrq] at Ham
      simp only [apply.withHeader, irrAuthenticate, apply.irrEmpty, Option.some.injEq] at Ham
      rw [← Ham]
    iapply HΦ
    iframe Hlt Hrd
    isplitr
    · iapply applyErrIs_nil
    ileft
    isplitr
    · ipureintro; rfl
    iexists rp, v
    rw [← hname]
    isplitr
    · ipureintro; exact Hresp
    iframe Hrp Ht
    ipureintro; exact ⟨Hvu, Htip⟩
  · iapply HΦ
    iframe Hlt Hrd HaE
    iright
    isplitr
    · ipureintro; exact Hre
    ihave #Pauth : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
    · iPkgInit
    icases Hx with (⟨%hm, %rq', %Hw, Happ, -⟩ | ⟨-, #HpF, -, #HnA, -⟩)
    · have hk : apply.dispatchKind rq' = .authenticate := by
        rw [Hw]; exact dispatchKind_irrAuthenticate name pre hm
      have hn : apply.needAdminPermission rq' = false := by
        rw [Hw]; simp [apply.needAdminPermission, apply.withHeader, irrAuthenticate, apply.irrEmpty]
      ihave #HaT := authnErrM_of_appliedErrM true E ρ rq' F err $$ Happ
      ihave ⟨⟨%e, %Hx, #HaO⟩, #HnE⟩ := authnErrM_on E γa hγa rq' err hk hn $$ HaT
      iframe HnE
      unfold authnErrIs
      iright; ileft
      isplitl []
      · iapply apply.authErrOf_authErrVarAnyIs e err $$ Pauth HaO
      iexists e; iframe HaO; ipureintro; exact Hx
    · isplitr
      · -- (a6)'s conjunct, its premise met by the request's `Authenticate`
        unfold auth.notEnabled
        iintro !> #Ha
        iexfalso
        iapply HnA
        all_goals first | iexact Ha | (ipureintro; trivial) |
          (ipureintro; simp [irrAuthenticate, apply.irrEmpty])
      unfold authnErrIs
      iright; iright; iexists _; iexact HpF

end lemmas

end EtcdGrove
end Perennial
