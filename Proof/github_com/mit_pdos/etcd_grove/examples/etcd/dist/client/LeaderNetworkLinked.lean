/- Connect the returned ElectionServer directly to a client built by clientv3.New.
The lease and KV fields belong to that client and use the same server membership. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.LeaderServiceLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ContenderGetLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.SessionStartLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.v3election

open Iris Iris.BI Iris.ProofMode Net client concurrency etcd_dist etcd_dist_client
open go_etcd_io.etcd.server.v3.etcdserver
open _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3election

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3election.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.cache.v3.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

/-- The normal network client supplies the session and Get operations for this request.
The KM model issues no revocation permits. The session helper only calls Orphan. -/
theorem ElectionServer.wp_Leader_network [π : NetProtoGS]
    (sv : GoInterfaceOk) (c req : Loc) (eps : List GoString) (V : WEnv GF)
    (Γ : DistView) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (hauth : Γ.auth = false) (hlm : Γ.kv.lm = .revocable)
    (hls : ∀ a b : w64, Γ.ls a = Γ.ls b → a = b)
    (nsl : GoSlice) (name : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (maxReq : Nat) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election ∗
      levelTok 0 ∗ isElectionService sv c ∗
      isNewClient c eps V ∗ clientNoProxy c ∗ membersAt (Gg := hG.goose_globalGS) eps Γ ∗
      kvLeaseRight Γ.kv ∗ kmInv γ ∗
      structFieldRef v3electionpb.LeaderRequest go!"Name" req ↦□ nsl ∗ nsl ↦*□ name ∗
      ⌜v3rpc.etcdMaxRequestBytesOk maxReq ∧
        v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) name⌝ ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx }}
    (App (App (Val #(methods sv.ty go!"Leader" sv.v))
      (Val #(GoInterface.ok ctx))) (Val #req))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗
        ∃ (hdr kp : Loc) (R : w64) (kv : EtcdKv)
          (v : v3electionpb.LeaderResponse),
        resp ↦ v ∗ ⌜v.Header' = hdr ∧ v.Kv' = kp⌝ ∗ hdrRevAt hdr R ∗
        etcdReached (EM := etcdModelOfKV γ) R ∗ kvValAt kp kv ∗
        leaderKvAt (EM := etcdModelOfKV γ) (name ++ go!"/") kv R) ∨
      ⌜resp = null ∧ err ≠ GoInterface.nil⌝) }} := by
  letI : EtcdModel GF := etcdModelOfKV γ
  have hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty :=
    Or.inr (by go_type_set)
  iintro %Φ ⟨#Hpkg, Hlt, #Hs, #Hcl, #Hnp, #Hm, #HKR, #Hinv, Hreq⟩ HΦ
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Prpc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave #Pio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave ⟨%cx, #Hsc⟩ := sessionStartClient_of_new c eps V Γ hauth hlm hls hAs
    $$ [$Pc $Pio $Pctx $Hcl $Hnp $Hm $HKR]
  ihave #Hready : sessionRevokeReady (GF := GF) c $$ []
  · unfold sessionRevokeReady
    iintro !> %id #Hpermit
    iexfalso
    iexact Hpermit
  ihave #Hce : ctxErrClientAll (GF := GF) $$ []
  · rw [show ctxErrClientAll (GF := GF) = ctxErrClientAllW by rfl]
    iapply client.ctxErrClientAllW_of context.wp_ErrAny hAs $$ Pctx
  ihave #Hsn : sortNamesOk (GF := GF) $$ []
  · iapply sortNamesOk_of_init hAs $$ [$Ppb $Prpc]
  ihave ⟨%api, #Hkv⟩ := kvClient_of_new c eps V Γ $$ [$Hcl $Hnp $Hm]
  ihave #HK : isKv (GF := GF) api γ.kv false $$ []
  · rw [hγ]
    iapply isKv_of_kvClientAt c api eps V Γ hauth $$ Hkv
  iunfold kvClientAt at Hkv
  icases Hkv with ⟨-, -, #HKV, -⟩
  have hp : name ++ go!"/" ≠ [] := by simp
  ihave #Hget := isQueueKV_of_km api γ _ hp $$ [$Pc $HK $Hinv $Hce $Hsn]
  iapply ElectionServer.wp_Leader_queue sv c req cx nsl name ctx cs maxReq
    $$ [$Hpkg $Hlt $Hs $Hsc $Hready $Hreq] HΦ
  unfold leaderClient
  iexists kvIfaceOf api
  iframe HKV Hget

end Perennial.EtcdGrove.v3election
