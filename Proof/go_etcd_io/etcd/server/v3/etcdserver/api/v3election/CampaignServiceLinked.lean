/- A per-request Campaign proof. Keep the acquisition transaction and the
final wait outcome separate because the key can disappear while waiting. -/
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

/-- The initial transaction creates or reuses the session key. A successful RPC
reports its key and creation revision even when the campaign subsequently lost it. -/
def campaignReply (nsl : GoSlice) (name val : GoString) (lease : w64)
    (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(((⌜err = GoInterface.nil⌝ ∗
        ∃ (key : GoString) (rev r rv R id : w64) (hdr lk : Loc)
          (ksl : GoSlice) (v : v3electionpb.CampaignResponse) (lv : v3electionpb.LeaderKey),
        resp ↦ v ∗ lk ↦ lv ∗ ksl ↦* key ∗
        ⌜v.Header' = hdr ∧ v.Leader' = lk ∧ lv.Name' = nsl ∧ lv.Key' = ksl ∧ lv.Rev' = rev ∧
          lv.Lease' = id ∧ id ≠ W64 0 ∧ (lease ≠ W64 0 → id = lease)⌝ ∗
        hdrRevAt hdr r ∗ etcdReached R ∗ keyValAt (name ++ go!"/") key rev val rv ∗
        (leaderAt (name ++ go!"/") key rev R ∨ campaignLost (name ++ go!"/") key rev R) ∗
        (∃ (tx : Loc) (fresh : Bool), acquisition (name ++ go!"/") key id rev tx fresh) ∗
        ⌜(name ++ go!"/") <+: key ∧ 0 < sint.Z rev ∧ sint.Z rev ≤ sint.Z r ∧
          sint.Z r ≤ sint.Z rv ∧ sint.Z rv ≤ sint.Z R⌝) ∨
      ⌜resp = null ∧ err ≠ GoInterface.nil⌝))

theorem electionServer.Campaign.wp_proofAt
    (C : Loc → GoString → IProp GF) [∀ cl pfx, Persistent (C cl pfx)]
    (hEC : Election.Campaign.specAt (GF := GF) (hG := hG) C)
    (es c req : Loc) (cx : GoInterface)
    (nsl vsl : GoSlice) (name val : GoString) (lease : w64) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (maxReq : Nat) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election ∗
      levelTok 0 ∗ isElectionServer es c ∗ sessionStartClient c cx ∗
      sessionRevokeReady c ∗ C c (name ++ go!"/") ∗
      ⌜v3rpc.etcdMaxRequestBytesOk maxReq⌝ ∗
      structFieldRef v3electionpb.CampaignRequest go!"Name" req ↦□ nsl ∗ nsl ↦*□ name ∗
      structFieldRef v3electionpb.CampaignRequest go!"Lease" req ↦□ lease ∗
      structFieldRef v3electionpb.CampaignRequest go!"Value" req ↦□ vsl ∗ vsl ↦*□ val ∗
      ⌜v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) name ∧
        v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) val⌝ ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx }}
    (App (App (Val (es @!! go.GoType.PointerType electionServer.ty @!! go!"Campaign"))
      (Val #(GoInterface.ok ctx))) (Val #req))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      campaignReply nsl name val lease resp err }} := by
  wp_start as ⟨Hlt, #Hes, #Hsc, #Hready, #Hmc, %Hcfg, #Hnf, #Hns, #Hlf,
    #Hvf, #Hvs, %Hrecv, #Hctx, #HctxC⟩
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency $$ []
  · iPkgInit
  wp_auto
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
      unfold campaignReply
      iframe Hlt
      iright
      ipureintro
      exact ⟨rfl, Herr⟩
  obtain ⟨rfl, Hsn⟩ := Hs
  (try wp_auto)
  wp_apply wp_bytes_to_string nsl name DFrac.discard $$ [$Hns] as -
  (try wp_auto)
  wp_apply NewElection.wp_proof_at C s γ c id name $$ [$Hcpkg $Hss $Hmc] as %e ⟨#He, Hest⟩
  · ipureintro; exact v3rpc.grpcRecvBytesOk.lt Hcfg Hrecv.1
  (try wp_auto)
  wp_apply wp_bytes_to_string vsl val DFrac.discard $$ [$Hvs] as -
  (try wp_auto)
  ihave #Hlo := etcdReached_zero (GF := GF)
  wp_apply hEC e s γ c id (name ++ go!"/") ElectionSt.init ctx cs val (W64 0) $$
      [$Hcpkg $Hlt $He $Hest $Hctx $HctxC $Hlo] as %err ⟨Hlt, Hc⟩
  · ipureintro; exact Nat.le_of_lt (Nat.lt_trans (v3rpc.grpcRecvBytesOk.lt Hcfg Hrecv.2) (by decide))
  icases Hc with (⟨%Herr, %key, %rev, %r, %rv, %R, %hdr, Hest, #Hhr, #HR, #Hkv, Hacq, Hout, %Hp⟩ |
    ⟨%Hne, %st', Hest⟩)
  rotate_left
  · cases err with
    | nil => exact absurd rfl Hne
    | ok e =>
      (try wp_auto)
      iapply HΦ
      unfold campaignReply
      iframe Hlt
      iright
      ipureintro
      exact ⟨rfl, Hne⟩
  subst Herr
  (try wp_auto)
  wp_apply Election.wp_Header e s ⟨key, rev, s, hdr⟩ $$ [$Hcpkg $Hest] as Hest
  (try wp_auto)
  wp_apply Election.wp_Key e s ⟨key, rev, s, hdr⟩ $$ [$Hcpkg $Hest] as Hest
  (try wp_auto)
  wp_apply wp_string_to_bytes key as %ksl ⟨Hksl, -⟩
  (try wp_auto)
  wp_apply Election.wp_Rev e s ⟨key, rev, s, hdr⟩ $$ [$Hcpkg $Hest] as Hest
  (try wp_auto)
  wp_apply Session.wp_Lease s γ c id $$ [$Hcpkg $Hss]
  (try wp_auto)
  irename «$r0» => Hr
  generalize «$r0_ptr» = r0 at *
  (try wp_auto)
  iapply HΦ
  unfold campaignReply
  iframe Hlt
  ileft
  isplitr
  · ipureintro; rfl
  iexists key, rev, r, rv, R, id, hdr, _, ksl, _, _
  iframe Hr Hksl Hhr HR Hkv Hout Hacq
  iframe
  ipureintro
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, Hid.1, Hid.2⟩,
    Hp.1, Hp.2.1, Hp.2.2.1, Hp.2.2.2.2⟩

theorem ElectionServer.wp_Campaign_at
    (C : Loc → GoString → IProp GF) [∀ cl pfx, Persistent (C cl pfx)]
    (hEC : Election.Campaign.specAt (GF := GF) (hG := hG) C)
    (sv : GoInterfaceOk) (c req : Loc) (cx : GoInterface)
    (nsl vsl : GoSlice) (name val : GoString) (lease : w64) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (maxReq : Nat) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election ∗
      levelTok 0 ∗ isElectionService sv c ∗ sessionStartClient c cx ∗
      sessionRevokeReady c ∗ C c (name ++ go!"/") ∗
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
      campaignReply nsl name val lease resp err }} := by
  iintro %Φ ⟨#Hpkg, Hlt, #Hs, Hargs⟩ HΦ
  iunfold isElectionService at Hs
  icases Hs with ⟨%es, %he, #Hes⟩
  obtain ⟨rfl, -⟩ := he
  iapply electionServer.Campaign.wp_proofAt C hEC es c req cx nsl vsl name val lease ctx cs maxReq
    $$ [$Hpkg $Hlt $Hes $Hargs] HΦ

end Perennial.EtcdGrove.v3election
