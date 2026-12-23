/- Starting a session using the distributed lease service. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KeepAliveTable
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseGrantLiveDist
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.go_etcd_io.etcd.client.v3.concurrency.SessionStart
public import Proof.go_etcd_io.etcd.client.v3.LeaseClient
public import Proof.context.Link
public import Proof.go_etcd_io.etcd.client.v3.EtcdModelKV
public import Proof.go_etcd_io.etcd.client.v3.Client__Ctx
public import Proof.go_etcd_io.etcd.client.v3.concurrency.NewSession

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client concurrency etcd_dist etcd_dist.view
open go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [api_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [cn : go_etcd_io.etcd.client.v3.concurrency.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

private theorem wp_keepAlive_many : lessor.KeepAlive.specMany (GF := GF) (hG := hG) :=
  lessor.KeepAlive.wp_proof_many client.context.wp_WithValue client.v3.lessor.wp_keepAliveCtxCloser
    client.v3.lessor.wp_recvKeepAliveLoop client.v3.lessor.wp_deadlineLoop

private theorem wp_grant : Lease_GrantLive_dist.spec (GF := GF) (hG := hG) :=
  Lease_GrantLive_dist.wp_proof client.v3.lessor.wp_Grant

/-- The same Lease field supplies both operations, even if the RPCs select different members. -/
theorem sessionStartClient_of_new [π : NetProtoGS] (cl : Loc) (eps : List GoString)
    (V : WEnv GF) (Γ : DistView) (hauth : Γ.auth = false) (hlm : Γ.kv.lm = .revocable)
    (hls : ∀ a b : w64, Γ.ls a = Γ.ls b → a = b)
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.io ∗ isPkgInit (PROP := IProp GF) pkg_id.context ∗
      isNewClient cl eps V ∗ clientNoProxy cl ∗ membersAt (Gg := hG.goose_globalGS) eps Γ ∗
      kvLeaseRight Γ.kv ⊢ ∃ cx : GoInterface, sessionStartClient cl cx := by
  iintro ⟨#Pc, #Pio, #Pctx, #Hcl, #Hnp, #Hm, #HKR⟩
  ihave ⟨%cx, #Hc⟩ := isNewClient_ctx cl eps V $$ Hcl
  ihave #Hcl' := Hcl
  iunfold isNewClient at Hcl'
  icases Hcl' with ⟨-, #Hretry, -, -, ⟨%lp, #Hlf, -⟩, -⟩
  iunfold retryClientOk at Hretry
  icases Hretry with ⟨-, #Hlg, -⟩
  ihave #Hlc := leaseClientAtL_of_members cl lp eps V Γ $$ [$Hcl $Hnp $Hlf $Hm]
  ihave ⟨#Hla, #Hks⟩ := lessorKA_of_endpoints cl lp eps V Γ (fun _ => True) hauth hlm $$ Hlc
  ihave #Heof := client.eofOk_of_init hAs $$ Pio
  ihave #Htg := EtcdGrove.ctxErrTargets_of $$ Pctx
  ihave #HcAW := client.ctxErrClientAllW_of context.wp_ErrAny hAs $$ Pctx
  ihave #Hall : client.ctxErrClientAll (GF := GF) $$ []
  · iunfold client.ctxErrClientAll
    iunfold client.ctxErrClientAllW at HcAW
    iexact HcAW
  iexists cx
  unfold sessionStartClient
  iexists lessorIfaceOf lp
  iframe Hc Hlg Hlf
  unfold sessionStartOps
  isplitl []
  · iintro !> %ci %cd %ttl %Φ !> ⟨Hlt, #Hctx, #Hmd⟩ HΦ
    ihave #Hok := ctxOk_of_isContext ci cd $$ [$Hctx $Hmd]
    iunfold client.ctxErrClientAll at Hall
    ihave #Hce := Hall $$ %ci %cd Hctx
    iapply (wp_grant cl lp eps V Γ (fun _ => True) ci cd ttl hlm hauth hls) $$ [Hlt]
    · iframe Hlt
      iframe #
    inext
    iintro %resp %err ⟨Hlt, Hres⟩
    iapply HΦ
    iframe Hlt
    icases Hres with (⟨%He, %m, #Hid, -, %Hnz, -⟩ | %He)
    · iright
      isplitr
      · ipureintro; exact He
      iexists m.id
      iframe Hid
      ipureintro; exact Hnz
    · ileft; ipureintro; exact He.1
  · iintro !> %ctx %cs %id %Φ !> ⟨#Hctx, #HctxO⟩ HΦ
    iapply (wp_keepAlive_many lp eps ctx cs id) $$ []
    · iframe #
    inext
    iintro %ch %err Hres
    iapply HΦ
    icases Hres with (%Herr | ⟨%Herr, %γ, #Hany⟩)
    · ileft; ipureintro; exact Herr
    · iright
      isplitr
      · ipureintro; exact Herr
      iexists γ
      unfold isChanAny
      iexists (kaRespFor (GF := GF) id)
      iexact Hany

/-- Sessions for the KV model. This model issues no revocation permits.
The result supports Lease, Orphan and the lock operations. Close still
requires a permit even after NewSession returns successfully. -/
theorem wp_newSession_kv (γk : KMNames) (cl : Loc) (cx : GoInterface)
    (sl : GoSlice) (gs : List (SessionOpts → SessionOpts))
    (pctx : GoInterfaceOk) (pcs : context.ContextDesc (IProp GF)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency ∗ levelTok 0 ∗
        sessionStartClient cl cx ∗ sessOptsAt sl gs ∗
        ⌜(sessOptsFold gs (SessionOpts.init cx)).ctx = GoInterface.ok pctx⌝ ∗
        context.isContext pctx pcs ∗ metadata.outgoingCtxOkC pctx }}
      (App (App (Val (@! go_etcd_io.etcd.client.v3.concurrency.NewSession)) (Val #cl)) (Val #sl))
    {{ (s : Loc) (err : GoInterface), RET (PairV #s #err); levelTok 0 ∗
        (⌜s = null ∧ err ≠ GoInterface.nil⌝ ∨
          (⌜err = GoInterface.nil ∧ s ≠ null⌝ ∗ ∃ (γ : SessionNames) (id : w64),
            isSession (EM := etcdModelOfKV γk) s γ cl id ∗
            ⌜sessionLeaseOk (sessOptsFold gs (SessionOpts.init cx)) id⌝)) }} := by
  iintro %Φ ⟨#P, Hlt, #Hstart, #Ho, %Hpc, #Hctx, #Hmd⟩ HΦ
  iapply NewSession.wp_proofStartOps (EM := etcdModelOfKV γk) client.v3.Client.wp_GetLogger
    Client.Ctx.wp_proof cl cx sl gs pctx pcs $$ [Hlt] HΦ
  iframe Hlt
  iframe #
  isplitr
  · unfold sessionRevokeReady
    iintro !> %id #Hpermit
    iexfalso
    iexact Hpermit
  ipureintro; exact Hpc

end Perennial.EtcdGrove.etcd_dist_client
