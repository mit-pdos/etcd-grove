/-
Call the four unary ElectionServer methods through the interface returned by
NewElectionServer. The request and response predicates are those of the linked
concrete methods. The caller supplies the existing session and election client
contract at each use.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.NewElectionServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.Link

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.v3election

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.concurrency concurrency
  _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3election

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3election.Assumptions]

variable [EtcdModel GF]

/-- The campaign can win or lose its key before taking the lead. -/
theorem ElectionServer.wp_Campaign [HasExt reflectExt] (sv : GoInterfaceOk) (c req : Loc)
    (nsl vsl : GoSlice) (name val : GoString) (lease : w64) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (maxReq : Nat) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election ∗
      levelTok 0 ∗ isElectionService sv c ∗ electionClientOk c ∗
      ⌜v3rpc.etcdMaxRequestBytesOk maxReq⌝ ∗
      structFieldRef v3electionpb.CampaignRequest go!"Name" req ↦□ nsl ∗ nsl ↦*□ name ∗
      structFieldRef v3electionpb.CampaignRequest go!"Lease" req ↦□ lease ∗
      structFieldRef v3electionpb.CampaignRequest go!"Value" req ↦□ vsl ∗ vsl ↦*□ val ∗
      ⌜v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) name ∧
        v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) val⌝ ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ context.isCancelCtxCtx ctx cs }}
    (App (App (Val #(methods sv.ty go!"Campaign" sv.v))
      (Val #(GoInterface.ok ctx))) (Val #req))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗
        ∃ (key : GoString) (rev r rv R id : w64) (hdr lk : Loc)
          (ksl : GoSlice) (v : v3electionpb.CampaignResponse) (lv : v3electionpb.LeaderKey),
        resp ↦ v ∗ lk ↦ lv ∗ ksl ↦* key ∗
        ⌜v.Header' = hdr ∧ v.Leader' = lk ∧ lv.Name' = nsl ∧ lv.Key' = ksl ∧ lv.Rev' = rev ∧
          lv.Lease' = id ∧ id ≠ W64 0 ∧ (lease ≠ W64 0 → id = lease)⌝ ∗
        hdrRevAt hdr r ∗ etcdReached R ∗ keyValAt (name ++ go!"/") key rev val rv ∗
        (leaderAt (name ++ go!"/") key rev R ∨ campaignLost (name ++ go!"/") key rev R) ∗
        ⌜(name ++ go!"/") <+: key⌝) ∨
      ⌜resp = null ∧ err ≠ GoInterface.nil⌝) }} := by
  iintro %Φ ⟨#Hpkg, Hlt, #Hs, Hargs⟩ HΦ
  iunfold isElectionService at Hs
  icases Hs with ⟨%es, %he, #Hes⟩
  obtain ⟨rfl, -⟩ := he
  iapply electionServer.wp_Campaign es c req nsl vsl name val lease ctx cs maxReq
    $$ [$Hpkg $Hlt $Hes $Hargs] HΦ

/-- Resign keeps the missing-leader error and the concrete delete result. -/
theorem ElectionServer.wp_Resign (sv : GoInterfaceOk) (c req lk : Loc)
    (name key : GoString) (rev lease : w64)
    (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (maxReq : Nat) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election ∗
      levelTok 0 ∗ isElectionService sv c ∗ electionClientOk c ∗
      ⌜v3rpc.etcdMaxRequestBytesOk maxReq⌝ ∗
      structFieldRef v3electionpb.ResignRequest go!"Leader" req ↦□ lk ∗
      (⌜lk = null⌝ ∨ leaderKeyAt lk name key rev lease ∗ ⌜name ≠ []⌝ ∗
        ⌜v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) name ∧
          v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) key⌝) ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ context.isCancelCtxCtx ctx cs }}
    (App (App (Val #(methods sv.ty go!"Resign" sv.v))
      (Val #(GoInterface.ok ctx))) (Val #req))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜lk = null ∧ resp = null⌝ ∗ globalAddr ErrMissingLeaderKey ↦□ err ∗
        ⌜err ≠ GoInterface.nil⌝) ∨
      (⌜err = GoInterface.nil⌝ ∗ ∃ (hdr : Loc) (v : v3electionpb.ResignResponse),
        resp ↦ v ∗ ⌜v.Header' = hdr⌝ ∗
        (⌜¬ name <+: key⌝ ∨ ∃ R : w64, hdrRevAt hdr R ∗ etcdReached R ∗ notLeaderAt name key rev R)) ∨
      ⌜resp = null ∧ err ≠ GoInterface.nil⌝) }} := by
  iintro %Φ ⟨#Hpkg, Hlt, #Hs, Hargs⟩ HΦ
  iunfold isElectionService at Hs
  icases Hs with ⟨%es, %he, #Hes⟩
  obtain ⟨rfl, -⟩ := he
  iapply electionServer.wp_Resign es c req lk name key rev lease ctx cs maxReq
    $$ [$Hpkg $Hlt $Hes $Hargs] HΦ

/-- A successful lookup identifies the oldest key under the requested name. -/
theorem ElectionServer.wp_Leader (sv : GoInterfaceOk) (c req : Loc)
    (nsl : GoSlice) (name : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (maxReq : Nat) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election ∗
      levelTok 0 ∗ isElectionService sv c ∗ electionClientOk c ∗
      structFieldRef v3electionpb.LeaderRequest go!"Name" req ↦□ nsl ∗ nsl ↦*□ name ∗
      ⌜v3rpc.etcdMaxRequestBytesOk maxReq ∧
        v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) name⌝ ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ context.isCancelCtxCtx ctx cs }}
    (App (App (Val #(methods sv.ty go!"Leader" sv.v))
      (Val #(GoInterface.ok ctx))) (Val #req))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗
        ∃ (hdr kp : Loc) (R : w64) (kv : EtcdKv)
          (v : v3electionpb.LeaderResponse),
        resp ↦ v ∗ ⌜v.Header' = hdr ∧ v.Kv' = kp⌝ ∗ hdrRevAt hdr R ∗ etcdReached R ∗
        kvValAt kp kv ∗ leaderKvAt (name ++ go!"/") kv R) ∨
      ⌜resp = null ∧ err ≠ GoInterface.nil⌝) }} := by
  iintro %Φ ⟨#Hpkg, Hlt, #Hs, Hargs⟩ HΦ
  iunfold isElectionService at Hs
  icases Hs with ⟨%es, %he, #Hes⟩
  obtain ⟨rfl, -⟩ := he
  iapply electionServer.wp_Leader es c req nsl name ctx cs maxReq
    $$ [$Hpkg $Hlt $Hes $Hargs] HΦ

/-- Proclaim preserves the lease and revision evidence for a successful update. -/
theorem ElectionServer.wp_Proclaim (sv : GoInterfaceOk) (c req lk : Loc)
    (vsl : GoSlice) (name key val : GoString) (rev lease : w64)
    (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (maxReq : Nat) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election ∗
      levelTok 0 ∗ isElectionService sv c ∗ electionClientOk c ∗
      ⌜v3rpc.etcdMaxRequestBytesOk maxReq⌝ ∗
      structFieldRef v3electionpb.ProclaimRequest go!"Leader" req ↦□ lk ∗
      (⌜lk = null⌝ ∨ leaderKeyAt lk name key rev lease ∗ ⌜name ≠ []⌝ ∗
        ⌜v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) name ∧
          v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) key⌝) ∗
      structFieldRef v3electionpb.ProclaimRequest go!"Value" req ↦□ vsl ∗ vsl ↦*□ val ∗
      ⌜v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) val⌝ ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ context.isCancelCtxCtx ctx cs }}
    (App (App (Val #(methods sv.ty go!"Proclaim" sv.v))
      (Val #(GoInterface.ok ctx))) (Val #req))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜lk = null ∧ resp = null⌝ ∗ globalAddr ErrMissingLeaderKey ↦□ err ∗
        ⌜err ≠ GoInterface.nil⌝) ∨
      (⌜err = GoInterface.nil⌝ ∗ ∃ (hdr : Loc) (v : v3electionpb.ProclaimResponse),
        resp ↦ v ∗ ⌜v.Header' = hdr⌝ ∗
        (⌜¬ name <+: key⌝ ∨ ∃ (r id : w64), hdrRevAt hdr r ∗ etcdReached r ∗
          proclaimedAt name key rev val id r ∗ ⌜id ≠ W64 0 ∧ (lease ≠ W64 0 → id = lease)⌝)) ∨
      ⌜resp = null ∧ err ≠ GoInterface.nil⌝) }} := by
  iintro %Φ ⟨#Hpkg, Hlt, #Hs, Hargs⟩ HΦ
  iunfold isElectionService at Hs
  icases Hs with ⟨%es, %he, #Hes⟩
  obtain ⟨rfl, -⟩ := he
  iapply electionServer.wp_Proclaim es c req lk vsl name key val rev lease ctx cs maxReq
    $$ [$Hpkg $Hlt $Hes $Hargs] HΦ

end Perennial.EtcdGrove.v3election
