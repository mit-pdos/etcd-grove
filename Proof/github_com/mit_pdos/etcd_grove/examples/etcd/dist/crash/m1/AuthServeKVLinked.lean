/- Bind the stable authenticated client view to the active generation's
handlers. Range and Txn carry permission and publication evidence back
to the stable history. Put and Delete need only the local token binding. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthReadBridge
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthServeTableLinked
@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section served
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]


open go_etcd_io.etcd.api.v3 authon
set_option maxHeartbeats 2200000


variable [HasExt netExt] [go_etcd_io.etcd.client.v3.Assumptions]

open client

theorem grpcRunOkMd_reply {Req Rep : ProtoMsg GF} (mh : val) (srv : GoInterface)
    (ics : List GoFunc) (P : IProp GF) [Persistent P] (S S' : GrpcSpecMd Req Rep)
    (err : Bool)
    (h : ∀ md m Φ Ψe, P ∗ S' md m Φ Ψe ⊢ |={⊤}=> S md m (fun x => iprop(|={⊤}=> Φ x))
      (if err then fun d => iprop(|={⊤}=> Ψe d) else Ψe)) :
    P ∗ grpcRunOkMd mh srv ics S ⊢ grpcRunOkMd mh srv ics S' := by
  iintro ⟨#HP, #Hm⟩
  unfold grpcRunOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HT, Hlc, Hctx, Hrc, Hd, Hch, HSpec⟩ HΨ
  iunfold grpcSpecAt at HSpec
  icases HSpec with ⟨%md, #Hmd, H⟩
  imod h md m Φ Ψe $$ [H] with H
  · iframe HP H
  iapply wp_ncfupd_post _ _ rfl
  iapply Hm $$ %m %(fun x => iprop(|={⊤}=> Φ x))
    %(if err then fun d => iprop(|={⊤}=> Ψe d) else Ψe) %ci %cd %dec %ui
    [HT Hlc Hctx Hrc Hd Hch H]
  · iframe HT Hlc Hctx Hrc Hd Hch
    iunfold grpcSpecAt; iexists md; iframe Hmd H
  inext
  iintro %resp %e ⟨HT, Hout, He, #Hse⟩ Hnc
  ihave He : iprop(|={⊤}=> handlerErrOut Ψe e) $$ [He]
  · cases err <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · imodintro; iexact He
    iunfold handlerErrOut
    iunfold handlerErrOut at He
    icases He with ⟨%d, Hd, H⟩
    by_cases he : e ≠ GoInterface.nil ∧ d ∈ handlerDescs
    · imod H $$ %he with H
      imodintro; iexists d; iframe Hd; iintro -; iexact H
    imodintro; iexists d; iframe Hd; iintro %h; contradiction
  imod He with He
  by_cases he : e = GoInterface.nil
  · icases Hout $$ %he with ⟨%l, %m', %hresp, Hsend, HΦ⟩
    imod HΦ with HΦ
    imodintro; iframe Hnc
    iapply HΨ; iframe HT He Hse
    iintro -
    iexists l, m'; iframe Hsend HΦ; ipureintro; exact hresp
  imodintro; iframe Hnc
  iapply HΨ; iframe HT He Hse
  iintro %h; contradiction

/-- **The KV runs, given the member's Range and Txn conversions** (#98 srvd-on2, 2026-12-19): `authKVRuns_of_server`'s
proof with its bridge (`readMember`) abstracted to a persistent `P` giving the member's token binding (`hW`) and the
Range and Txn runs at the view (`hR`, `hT`); the no-crash member (`ServeOnNCLinked.lean`) has them without a bridge. -/
theorem authKVRuns_of_conv [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p q s : Loc)
    (E : apply.AEnv GF) (ρ : ReqNames) (cid mid n : w64) (mid' : w64) (il im iu : GoFunc)
    (hau : ρ.kv.au = true)
    (HL : srvLevels (GF := GF)) (hrb : receiptBound GF ≤ 2 ^ 62)
    (Γ : DistView) (γa : auth.AuthNames) (hM : E.authMode = .on γa)
    (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (P : IProp GF) [Persistent P]
    (hW : P ⊢ memberWV (srvTLSId s) (memberView Γ γa) mid')
    (hR : ∀ (mh : val) (srv : GoInterface) (ics : List GoFunc),
      P ∗ grpcRunOkMd mh srv ics (client.etcdRangeSpecOnWhy (srvTLSId s) E ρ.rd cid mid') ⊢
        grpcRunOkMd (Req := pbRangeRequestU) (Rep := pbRangeResponse) mh srv ics (etcdRangeSpecVOn Γ mid))
    (hT : ∀ (mh : val) (srv : GoInterface) (ics : List GoFunc),
      P ∗ grpcRunOkMd mh srv ics (client.etcdTxnSpecOn (srvTLSId s) E ρ ρ.rd cid mid') ⊢
        grpcRunOkMd (Req := pbTxnRequestU) (Rep := pbTxnResponse) mh srv ics (etcdTxnSpecVOn Γ mid)) :
    P ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ ρ.rd none (W64 0) [] .none 0 none) cid mid' n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        srvRevokeBuilt s E ∗ srvRunPool s E ρ.rd ∗
        kvWlIsM ρ.kv.au ρ.kv none ⊢
      □ authKVRuns Γ mid q [il, im, iu] := by
  iintro ⟨#HP, #Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hq, #Hil, #Him, #Hiu, #Hb, #Hrp, #Hpin⟩
  ihave #⟨Hp, Hr, Hd, Ht, -⟩ := client.etcd_kvRunOksM p q s E ρ ρ.rd none cid mid' n il im iu
    (fun _ => rfl) HL (by simp [hau]) $$ []
  · iframe #; ipureintro; exact Hany
  rw [hau]
  let T : IProp GF := srvTLSId s
  ihave #Hw : memberWV T (memberView Γ γa) mid' $$ []
  · iapply hW; iexact HP
  imodintro
  iunfold authKVRuns
  ihave HpOn := grpcRunOkMd_mono _ _ _ _ (client.etcdPutSpecOnWhy T E ρ cid mid')
    (by
      intro md o Φ Ψ
      refine .trans ?_ (client.etcdPutSpecMWl_none true T E ρ cid mid' md o Φ Ψ)
      exact client.etcdPutSpecM_ofWhy T E ρ cid mid' md o Φ Ψ) $$ Hp
  isplitl [HpOn]
  · iapply (grpcRunOkMd_reply (Req := pbPutRequestU) (Rep := pbPutResponse) _ _ _
      (memberWV T (memberView Γ γa) mid') (client.etcdPutSpecOnWhy T E ρ cid mid') (etcdPutSpecVOn Γ) true
      (etcdPutSpecVOn_M hrb T E ρ cid mid' (memberView Γ γa) hM hk hh hr))
    iframe Hw HpOn
  ihave HrOn := grpcRunOkMd_mono _ _ _ _ (client.etcdRangeSpecOnWhy T E ρ.rd cid mid')
    (by
      intro md o Φ Ψ
      exact client.etcdRangeSpecM_ofWhy T E ρ.rd cid mid' md o Φ Ψ) $$ Hr
  isplitl [HrOn]
  · iapply hR
    iframe HP HrOn
  ihave HdOn := grpcRunOkMd_mono _ _ _ _ (client.etcdDeleteSpecOn T E ρ cid mid')
    (by
      intro md o Φ Ψ
      refine .trans ?_ (client.etcdDeleteSpecMWl_none true T E ρ cid mid' md o Φ Ψ)
      exact client.etcdDeleteSpecM_true T E ρ cid mid' md o Φ Ψ) $$ Hd
  isplitl [HdOn]
  · iapply (grpcRunOkMd_reply (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse) _ _ _
      (memberWV T (memberView Γ γa) mid') (client.etcdDeleteSpecOn T E ρ cid mid') (etcdDeleteSpecVOn Γ) false
      (etcdDeleteSpecVOn_M hrb T E ρ cid mid' (memberView Γ γa) hM hk hh hr))
    iframe Hw HdOn
  ihave HtOn := grpcRunOkMd_mono _ _ _ _ (client.etcdTxnSpecOn T E ρ ρ.rd cid mid')
    (by
      intro md o Φ Ψ
      refine .trans ?_ (client.etcdTxnSpecMWl_none true T E ρ ρ.rd cid mid' md o Φ Ψ)
      exact client.etcdTxnSpecM_true T E ρ ρ.rd cid mid' md o Φ Ψ) $$ Ht
  iapply hT
  iframe HP HtOn

theorem authKVRuns_of_server [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p q s : Loc)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cid mid n : w64) (mid' : w64) (il im iu : GoFunc)
    (hau : ρ.kv.au = true) (hrd : γr = ρ.rd) (hw : wl = none)
    (HL : srvLevels (GF := GF)) (hrb : receiptBound GF ≤ 2 ^ 62)
    (Γ : DistView) (γa : auth.AuthNames) (hM : E.authMode = .on γa)
    (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog) :
    readMember (srvTLSId s) s E γr Γ mid γa ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid' n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        kvWlIsM ρ.kv.au ρ.kv wl ⊢
      □ authKVRuns Γ mid q [il, im, iu] := by
  subst γr wl
  refine authKVRuns_of_conv p q s E ρ cid mid n mid' il im iu hau HL hrb Γ γa hM hk hh hr
    (readMember (srvTLSId s) s E ρ.rd Γ mid γa) ?_
    (fun mh srv ics => rangeRun_live hrb _ s E ρ.rd cid mid mid' Γ γa hM hau hk hh hr mh srv ics)
    (fun mh srv ics => txnRun_live hrb _ s E ρ ρ.rd cid mid mid' Γ γa hM hau hk hh hr hk hh hr mh srv ics)
  iintro #Hmem
  iunfold readMember at Hmem
  icases Hmem with ⟨-, -, #H, -⟩
  iExactEq H; rfl

end served
end etcd_dist
end EtcdGrove
end Perennial
