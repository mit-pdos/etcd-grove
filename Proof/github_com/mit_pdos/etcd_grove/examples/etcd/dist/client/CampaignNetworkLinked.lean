/- Connect the returned ElectionServer directly to a client built by clientv3.New.
The lease and KV fields belong to that client and use the same server membership. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.CampaignServiceLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ContenderLinked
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

/-- The same network client starts the session, commits the campaign transaction
and watches for earlier keys to disappear. Cleanup uses the guarded Resign
transaction. The caller need not provide any method contracts. -/
theorem ElectionServer.wp_Campaign_network [π : NetProtoGS]
    (sv : GoInterfaceOk) (c req : Loc) (eps : List GoString) (t : GName) (V : WEnv GF)
    (Γ : DistView) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (hauth : Γ.auth = false) (hlm : Γ.kv.lm = .revocable)
    (hls : ∀ a b : w64, Γ.ls a = Γ.ls b → a = b)
    (P : GoString → Prop) (hW : γ.W = onePutLog P) (hne : eps ≠ [])
    (nsl vsl : GoSlice) (name val : GoString) (lease : w64) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (maxReq : Nat) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election ∗
      levelTok 0 ∗ isElectionService sv c ∗ isNewClient c eps (tableWEnv Γ eps t V) ∗
      clientNoProxy c ∗ membersAt (Gg := hG.goose_globalGS) eps Γ ∗ auth.modeTag t auth.AuthMode.off ∗
      kvLeaseRight Γ.kv ∗ kmInv γ ∗ kmReachedAt γ (W64 1) ∗
      ⌜v3rpc.etcdMaxRequestBytesOk maxReq⌝ ∗
      structFieldRef v3electionpb.CampaignRequest go!"Name" req ↦□ nsl ∗ nsl ↦*□ name ∗
      structFieldRef v3electionpb.CampaignRequest go!"Lease" req ↦□ lease ∗
      structFieldRef v3electionpb.CampaignRequest go!"Value" req ↦□ vsl ∗ vsl ↦*□ val ∗
      ⌜v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) name ∧
        v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) val⌝ ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx }}
    (App (App (Val #(methods sv.ty go!"Campaign" sv.v))
      (Val #(GoInterface.ok ctx))) (Val #req))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      campaignReply (EM := etcdModelOfKV γ) nsl name val lease resp err }} := by
  letI : EtcdModel GF := etcdModelOfKV γ
  have hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty :=
    Or.inr (by go_type_set)
  iintro %Φ ⟨#Hpkg, Hlt, #Hs, #Hcl, #Hnp, #Hm, #Ht, #HKR, #Hinv, #H1, Hreq⟩ HΦ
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
  ihave ⟨%cx, #Hsc⟩ := sessionStartClient_of_new c eps (tableWEnv Γ eps t V) Γ hauth hlm hls hAs
    $$ [$Pc $Pio $Pctx $Hcl $Hnp $Hm $HKR]
  ihave #Hready : sessionRevokeReady (GF := GF) c $$ []
  · unfold sessionRevokeReady
    iintro !> %id #Hpermit
    iexfalso
    iexact Hpermit
  have hp : name ++ go!"/" ≠ [] := by simp
  have hl : γ.kv.lm = .revocable := by rw [hγ]; exact hlm
  ihave #Hmc := locksClient_of_new hAs c eps t V Γ hauth γ hγ P hW hl _ hp hne
    $$ [$Pc $Ppb $Pctx $Prpc $Hcl $Hnp $Hm $Ht $Hinv $H1]
  iapply ElectionServer.wp_Campaign_at (locksClient γ) (wp_locks_Election_Campaign γ)
    sv c req cx nsl vsl name val lease ctx cs maxReq
    $$ [$Hpkg $Hlt $Hs $Hsc $Hready $Hmc $Hreq] HΦ

end Perennial.EtcdGrove.v3election
