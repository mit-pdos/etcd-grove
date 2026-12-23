/- ResumeElection stores the exact request name. Proclaim and Resign
use transactions on the KV interface without waiting for a watch. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.LeaderServiceLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.v3election

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.concurrency concurrency
  _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3election

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3election.Assumptions]
variable [EM : EtcdModel GF]

def resumedClient (c : Loc) (name : GoString) : IProp GF :=
  contenderOps c name

instance resumedClient_persistent (c : Loc) (name : GoString) :
    Persistent (resumedClient (GF := GF) c name) := by
  unfold resumedClient contenderOps; infer_instance

omit [go_etcd_io.etcd.server.v3.etcdserver.api.v3election.Assumptions] in
private theorem resumedClient_ops (c : Loc) (name : GoString) :
    resumedClient (GF := GF) c name ⊢ contenderOps c name := by
  unfold resumedClient
  iintro H; iexact H

private theorem ResumeElection.wp_proofResumed
    (s : Loc) (γ : SessionNames) (client : Loc) (id : w64) (pfx leaderKey : GoString)
    (leaderRev : w64) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency ∗
      isSession s γ client id ∗
      resumedClient client pfx ∗ ⌜pfx ≠ [] ∧ pfx.length ≤ concPfxMax⌝ ∗
      ⌜leaderKey.length ≤ concStrMax⌝ }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.client.v3.concurrency.ResumeElection)) (Val #s))
      (Val #pfx)) (Val #leaderKey)) (Val #leaderRev))
  {{ (e : Loc), RET #e; isElection e s γ client id pfx resumedClient ∗
      electionState e s { key := leaderKey, rev := leaderRev, sess := s, hdr := null } }} := by
  wp_start as ⟨#Hs, #Hc, ⟨%Hp, %Hpl⟩, %Hkl⟩
  iapply wp_fupd
  wp_auto
  irename «$r0» => He
  generalize «$r0_ptr» = e at *
  iStructNamed He
  ipersist session
  ipersist keyPrefix
  imodintro
  iapply HΦ
  unfold isElection electionState
  iframe
  iframe #
  ipureintro
  simp only [concPfxMax, concStrMax] at Hpl Hkl; simp [Hp, Hpl, Hkl]

private theorem wp_resume_Proclaim :
    Election.Proclaim.specAt (GF := GF) (hG := hG) resumedClient :=
  Election.Proclaim.wp_proof_at resumedClient resumedClient_ops Session.wp_Client
    v3.wp_CreateRevision v3.wp_Compare Session.wp_Lease v3.wp_WithLease v3.wp_OpPut

private theorem wp_resume_Resign :
    Election.Resign.specAt (GF := GF) (hG := hG) resumedClient :=
  Election.Resign.wp_proof_at resumedClient resumedClient_ops Session.wp_Client
    v3.wp_CreateRevision v3.wp_Compare v3.wp_OpDelete

def proclaimReply (lk : Loc) (name key val : GoString) (rev lease : w64)
    (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(((⌜lk = null ∧ resp = null⌝ ∗ globalAddr ErrMissingLeaderKey ↦□ err ∗
        ⌜err ≠ GoInterface.nil⌝) ∨
      (⌜err = GoInterface.nil⌝ ∗ ∃ (hdr : Loc) (v : v3electionpb.ProclaimResponse),
        resp ↦ v ∗ ⌜v.Header' = hdr⌝ ∗
        (⌜¬ name <+: key⌝ ∨ ∃ (r id : w64), hdrRevAt hdr r ∗ etcdReached r ∗
          proclaimedAt name key rev val id r ∗ ⌜id ≠ W64 0 ∧ (lease ≠ W64 0 → id = lease)⌝)) ∨
      ⌜resp = null ∧ err ≠ GoInterface.nil⌝))

theorem electionServer.Proclaim.wp_proofResumed (es c req lk : Loc) (cx : GoInterface)
    (vsl : GoSlice) (name key val : GoString) (rev lease : w64)
    (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (maxReq : Nat) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election ∗
      levelTok 0 ∗ isElectionServer es c ∗ sessionStartClient c cx ∗
      sessionRevokeReady c ∗ □ (⌜name ≠ []⌝ -∗ resumedClient c name) ∗
      ⌜v3rpc.etcdMaxRequestBytesOk maxReq⌝ ∗
      structFieldRef v3electionpb.ProclaimRequest go!"Leader" req ↦□ lk ∗
      (⌜lk = null⌝ ∨ leaderKeyAt lk name key rev lease ∗ ⌜name ≠ []⌝ ∗
        ⌜v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) name ∧
          v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) key⌝) ∗
      structFieldRef v3electionpb.ProclaimRequest go!"Value" req ↦□ vsl ∗ vsl ↦*□ val ∗
      ⌜v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) val⌝ ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx }}
    (App (App (Val (es @!! go.GoType.PointerType electionServer.ty @!! go!"Proclaim"))
      (Val #(GoInterface.ok ctx))) (Val #req))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      proclaimReply lk name key val rev lease resp err }} := by
  wp_start as ⟨Hlt, #Hes, #Hsc, #Hready, #Hops, %Hcfg, #Hlf, Hlk,
    #Hvf, #Hvs, %Hrecvv, #Hctx, #HctxC⟩
  unfold proclaimReply
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency $$ []
  · iPkgInit
  by_cases hlk : lk = null
  · subst hlk
    ihave #Hfact : (v3electionInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    iunfold v3electionInit at Hfact
    icases Hfact with ⟨%e0, #He0⟩
    wp_auto
    iapply HΦ
    iframe Hlt
    ileft
    iframe He0
    ipureintro
    exact ⟨⟨rfl, rfl⟩, by simp⟩
  icases Hlk with (%Hnull | ⟨#Hlk, %Hne, %Hrecv⟩)
  · exact absurd Hnull hlk
  iunfold leaderKeyAt at Hlk
  icases Hlk with ⟨%nsl, %ksl, #Hnf, #Hns, #Hkf, #Hks, #Hrf, #Hlsf⟩
  wp_auto
  simp only [hlk, decide_false]
  (try wp_auto)
  wp_apply electionServer.session.wp_proofStart es c cx lease ctx cs
    $$ [$Hlt $Hes $Hsc $Hready $Hctx $HctxC] as %s %err ⟨Hlt, Hs⟩
  icases Hs with (⟨%Hs, %γ, %id, #Hss, %Hid⟩ | %Hs)
  rotate_left
  · obtain ⟨rfl, Herr⟩ := Hs
    cases err with
    | nil => exact absurd rfl Herr
    | ok e =>
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iright; iright
      ipureintro
      exact ⟨rfl, Herr⟩
  obtain ⟨rfl, Hsn⟩ := Hs
  (try wp_auto)
  wp_apply wp_bytes_to_string nsl name DFrac.discard $$ [$Hns] as -
  (try wp_auto)
  wp_apply wp_bytes_to_string ksl key DFrac.discard $$ [$Hks] as -
  (try wp_auto)
  ihave #Hmc := Hops $$ %Hne
  wp_apply ResumeElection.wp_proofResumed s γ c id name key rev $$ [$Hcpkg $Hss $Hmc] as %e ⟨#He, Hest⟩
  · ipureintro
    exact ⟨⟨Hne, Nat.le_of_lt (v3rpc.grpcRecvBytesOk.lt Hcfg Hrecv.1)⟩,
      Nat.le_of_lt (Nat.lt_trans (v3rpc.grpcRecvBytesOk.lt Hcfg Hrecv.2) (by decide))⟩
  (try wp_auto)
  wp_apply wp_bytes_to_string vsl val DFrac.discard $$ [$Hvs] as -
  (try wp_auto)
  ihave #Hlo := etcdReached_zero (GF := GF)
  wp_apply wp_resume_Proclaim e s γ c id name ⟨key, rev, s, null⟩ ctx cs val (W64 0) $$
      [$Hcpkg $Hlt $He $Hest $Hctx $HctxC $Hlo] as %err ⟨Hlt, Hp⟩
  · ipureintro; exact Nat.le_of_lt (Nat.lt_trans (v3rpc.grpcRecvBytesOk.lt Hcfg Hrecvv) (by decide))
  icases Hp with (⟨%Hok2, %hdr, Hest, Hfacts⟩ | ⟨#Hpe, -⟩ | ⟨%Hne', -⟩)
  · obtain ⟨rfl, -⟩ := Hok2
    (try wp_auto)
    wp_apply Election.wp_Header e s ⟨key, rev, s, hdr⟩ $$ [$Hcpkg $Hest] as Hest
    (try wp_auto)
    irename «$r0» => Hr
    generalize «$r0_ptr» = r0 at *
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists hdr, _
    iframe Hr
    isplitr
    · ipureintro; rfl
    icases Hfacts with (%Hnp | ⟨%r, #Hhr, #Hr', #Hpa, -⟩)
    · ileft; ipureintro; exact Hnp
    · iright
      iexists r, id
      iframe Hhr Hr' Hpa
      ipureintro; exact Hid
  · iunfold isPkgErr at Hpe
    icases Hpe with ⟨-, %Hne'⟩
    cases err with
    | nil => exact absurd rfl Hne'
    | ok e =>
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iright; iright
      ipureintro
      exact ⟨rfl, Hne'⟩
  · cases err with
    | nil => exact absurd rfl Hne'
    | ok e =>
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iright; iright
      ipureintro
      exact ⟨rfl, Hne'⟩

theorem ElectionServer.wp_Proclaim_resumed (sv : GoInterfaceOk) (c req lk : Loc) (cx : GoInterface)
    (vsl : GoSlice) (name key val : GoString) (rev lease : w64)
    (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (maxReq : Nat) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election ∗
      levelTok 0 ∗ isElectionService sv c ∗ sessionStartClient c cx ∗
      sessionRevokeReady c ∗ □ (⌜name ≠ []⌝ -∗ resumedClient c name) ∗
      ⌜v3rpc.etcdMaxRequestBytesOk maxReq⌝ ∗
      structFieldRef v3electionpb.ProclaimRequest go!"Leader" req ↦□ lk ∗
      (⌜lk = null⌝ ∨ leaderKeyAt lk name key rev lease ∗ ⌜name ≠ []⌝ ∗
        ⌜v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) name ∧
          v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) key⌝) ∗
      structFieldRef v3electionpb.ProclaimRequest go!"Value" req ↦□ vsl ∗ vsl ↦*□ val ∗
      ⌜v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) val⌝ ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx }}
    (App (App (Val #(methods sv.ty go!"Proclaim" sv.v))
      (Val #(GoInterface.ok ctx))) (Val #req))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      proclaimReply lk name key val rev lease resp err }} := by
  iintro %Φ ⟨#Hpkg, Hlt, #Hs, Hargs⟩ HΦ
  iunfold isElectionService at Hs
  icases Hs with ⟨%es, %he, #Hes⟩
  obtain ⟨rfl, -⟩ := he
  iapply electionServer.Proclaim.wp_proofResumed es c req lk cx vsl name key val rev lease ctx cs maxReq
    $$ [$Hpkg $Hlt $Hes $Hargs] HΦ

def resignReply (lk : Loc) (name key : GoString) (rev lo : w64)
    (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(((⌜lk = null ∧ resp = null⌝ ∗ globalAddr ErrMissingLeaderKey ↦□ err ∗
        ⌜err ≠ GoInterface.nil⌝) ∨
      (⌜err = GoInterface.nil⌝ ∗ ∃ (hdr : Loc) (v : v3electionpb.ResignResponse),
        resp ↦ v ∗ ⌜v.Header' = hdr⌝ ∗
        (⌜¬ name <+: key⌝ ∨ ∃ R : w64, hdrRevAt hdr R ∗ etcdReached R ∗ notLeaderAt name key rev R ∗
          ⌜sint.Z lo ≤ sint.Z R⌝)) ∨
      ⌜resp = null ∧ err ≠ GoInterface.nil⌝))

theorem electionServer.Resign.wp_proofResumed (es c req lk : Loc) (cx : GoInterface)
    (name key : GoString) (rev lease lo : w64)
    (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (maxReq : Nat) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election ∗
      levelTok 0 ∗ isElectionServer es c ∗ sessionStartClient c cx ∗
      sessionRevokeReady c ∗ □ (⌜name ≠ []⌝ -∗ resumedClient c name) ∗
      etcdReached lo ∗ ⌜v3rpc.etcdMaxRequestBytesOk maxReq⌝ ∗
      structFieldRef v3electionpb.ResignRequest go!"Leader" req ↦□ lk ∗
      (⌜lk = null⌝ ∨ leaderKeyAt lk name key rev lease ∗ ⌜name ≠ []⌝ ∗
        ⌜v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) name ∧
          v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) key⌝) ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx }}
    (App (App (Val (es @!! go.GoType.PointerType electionServer.ty @!! go!"Resign"))
      (Val #(GoInterface.ok ctx))) (Val #req))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      resignReply lk name key rev lo resp err }} := by
  wp_start as ⟨Hlt, #Hes, #Hsc, #Hready, #Hops, #Hlo, %Hcfg, #Hlf, Hlk, #Hctx, #HctxC⟩
  unfold resignReply
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency $$ []
  · iPkgInit
  by_cases hlk : lk = null
  · subst hlk
    ihave #Hfact : (v3electionInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    iunfold v3electionInit at Hfact
    icases Hfact with ⟨%e0, #He0⟩
    wp_auto
    iapply HΦ
    iframe Hlt
    ileft
    iframe He0
    ipureintro
    exact ⟨⟨rfl, rfl⟩, by simp⟩
  icases Hlk with (%Hnull | ⟨#Hlk, %Hne, %Hrecv⟩)
  · exact absurd Hnull hlk
  iunfold leaderKeyAt at Hlk
  icases Hlk with ⟨%nsl, %ksl, #Hnf, #Hns, #Hkf, #Hks, #Hrf, #Hlsf⟩
  wp_auto
  simp only [hlk, decide_false]
  (try wp_auto)
  wp_apply electionServer.session.wp_proofStart es c cx lease ctx cs
    $$ [$Hlt $Hes $Hsc $Hready $Hctx $HctxC] as %s %err ⟨Hlt, Hs⟩
  icases Hs with (⟨%Hs, %γ, %id, #Hss, %Hid⟩ | %Hs)
  rotate_left
  · obtain ⟨rfl, Herr⟩ := Hs
    cases err with
    | nil => exact absurd rfl Herr
    | ok e =>
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iright; iright
      ipureintro
      exact ⟨rfl, Herr⟩
  obtain ⟨rfl, Hsn⟩ := Hs
  (try wp_auto)
  wp_apply wp_bytes_to_string nsl name DFrac.discard $$ [$Hns] as -
  (try wp_auto)
  wp_apply wp_bytes_to_string ksl key DFrac.discard $$ [$Hks] as -
  (try wp_auto)
  ihave #Hmc := Hops $$ %Hne
  wp_apply ResumeElection.wp_proofResumed s γ c id name key rev $$ [$Hcpkg $Hss $Hmc] as %e ⟨#He, Hest⟩
  · ipureintro
    exact ⟨⟨Hne, Nat.le_of_lt (v3rpc.grpcRecvBytesOk.lt Hcfg Hrecv.1)⟩,
      Nat.le_of_lt (Nat.lt_trans (v3rpc.grpcRecvBytesOk.lt Hcfg Hrecv.2) (by decide))⟩
  (try wp_auto)
  wp_apply wp_resume_Resign e s γ c id name ⟨key, rev, s, null⟩ ctx cs lo $$
      [$Hcpkg $Hlt $He $Hest $Hctx $HctxC $Hlo] as %err ⟨Hlt, Hp⟩
  icases Hp with (⟨%Hc, -⟩ | ⟨%Hok2, %hdr, Hest, Hfacts⟩ | ⟨%Hne', -⟩)
  · exact absurd Hc.1 Hsn
  · obtain ⟨-, rfl⟩ := Hok2
    (try wp_auto)
    wp_apply Election.wp_Header e s ⟨[], rev, null, hdr⟩ $$ [$Hcpkg $Hest] as Hest
    (try wp_auto)
    irename «$r0» => Hr
    generalize «$r0_ptr» = r0 at *
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists hdr, _
    iframe Hr
    isplitr
    · ipureintro; rfl
    icases Hfacts with (%Hnp | ⟨%R, #Hhr, #HR, Hnl, Hle⟩)
    · ileft; ipureintro; exact Hnp
    · iright
      iexists R
      iframe Hhr HR Hnl Hle
  · obtain ⟨-, Hne'⟩ := Hne'
    cases err with
    | nil => exact absurd rfl Hne'
    | ok e =>
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iright; iright
      ipureintro
      exact ⟨rfl, Hne'⟩

theorem ElectionServer.wp_Resign_resumed (sv : GoInterfaceOk) (c req lk : Loc) (cx : GoInterface)
    (name key : GoString) (rev lease lo : w64)
    (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (maxReq : Nat) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election ∗
      levelTok 0 ∗ isElectionService sv c ∗ sessionStartClient c cx ∗
      sessionRevokeReady c ∗ □ (⌜name ≠ []⌝ -∗ resumedClient c name) ∗
      etcdReached lo ∗ ⌜v3rpc.etcdMaxRequestBytesOk maxReq⌝ ∗
      structFieldRef v3electionpb.ResignRequest go!"Leader" req ↦□ lk ∗
      (⌜lk = null⌝ ∨ leaderKeyAt lk name key rev lease ∗ ⌜name ≠ []⌝ ∗
        ⌜v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) name ∧
          v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) key⌝) ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx }}
    (App (App (Val #(methods sv.ty go!"Resign" sv.v))
      (Val #(GoInterface.ok ctx))) (Val #req))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      resignReply lk name key rev lo resp err }} := by
  iintro %Φ ⟨#Hpkg, Hlt, #Hs, Hargs⟩ HΦ
  iunfold isElectionService at Hs
  icases Hs with ⟨%es, %he, #Hes⟩
  obtain ⟨rfl, -⟩ := he
  iapply electionServer.Resign.wp_proofResumed es c req lk cx name key rev lease lo ctx cs maxReq
    $$ [$Hpkg $Hlt $Hes $Hargs] HΦ

end Perennial.EtcdGrove.v3election
