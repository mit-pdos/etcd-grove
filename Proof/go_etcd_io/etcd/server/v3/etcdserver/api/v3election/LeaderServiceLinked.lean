/- The Election handler calls NewSession, Orphan and one exact Get. It
does not revoke leases or use the watch and transaction interfaces. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.NewElectionServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.LeaderQueueLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.v3election

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.concurrency concurrency
  _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3election

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3election.Assumptions]
variable [EtcdModel GF]

/-- The session is orphaned before returning to the handler. -/
theorem electionServer.session.wp_proofStart
    (es c : Loc) (cctx : GoInterface) (lease : w64) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election ∗
      levelTok 0 ∗ (isElectionServer es c ∗ sessionStartClient c cctx ∗ sessionRevokeReady c ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx) }}
    (App (App (Val (es @!! go.GoType.PointerType electionServer.ty @!! go!"session"))
      (Val #(GoInterface.ok ctx))) (Val #lease))
  {{ (s : Loc) (err : GoInterface), RET (PairV #s #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil ∧ s ≠ null⌝ ∗ ∃ (γ : SessionNames) (id : w64),
        isSession s γ c id ∗ ⌜id ≠ W64 0 ∧ (lease ≠ W64 0 → id = lease)⌝) ∨
      ⌜s = null ∧ err ≠ GoInterface.nil⌝) }} := by
  wp_start as ⟨Hlt, #Hes, #Hsc, #Hready, #Hctx, #HctxC⟩
  iunfold isElectionServer at Hes
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_WithLease $$ [$Hcpkg] as %f1 #Hf1
  (try wp_auto)
  wp_apply wp_WithContext $$ [$Hcpkg] as %f2 #Hf2
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoFunc) [f1, f2]
  isplitr
  · ipureintro; rfl
  iintro %slp ⟨Hsl, -⟩
  ipersist Hsl
  ihave #Hopts : iprop(sessOptsAt (slice.mk slp (W64 2) (W64 2))
      [withLeaseSM lease, withContextM (GoInterface.ok ctx)]) $$ []
  · iunfold sessOptsAt
    iexists [f1, f2]
    isplit
    · iExactEq Hsl; rfl
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %f %g %Hfi %Hgi
    rcases i with _ | _ | i
    · simp at Hfi Hgi; subst Hfi; subst Hgi; iexact Hf1
    · simp at Hfi Hgi; subst Hfi; subst Hgi; iexact Hf2
    · simp at Hfi
  (try wp_auto)
  wp_apply NewSession.wp_proofStartOps v3.Client.wp_GetLogger v3.Client.wp_Ctx
     c cctx _ [withLeaseSM lease, withContextM (GoInterface.ok ctx)] ctx cs $$
      [$Hcpkg $Hlt $Hsc $Hctx $HctxC $Hready] as %s %err ⟨Hlt, Hs⟩
  · isplitr
    · iExactEq Hopts; rfl
    ipureintro; rfl
  icases Hs with (%Hs | ⟨%Hs, %γ, %id, #Hss, %Hid⟩)
  · obtain ⟨rfl, Herr⟩ := Hs
    cases err with
    | nil => exact absurd rfl Herr
    | ok e =>
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iright
      ipureintro
      exact ⟨rfl, Herr⟩
  obtain ⟨rfl, Hsn⟩ := Hs
  (try wp_auto)
  wp_apply Session.wp_Orphan s γ c id $$ [$Hcpkg $Hss] as -
  (try wp_auto)
  iapply HΦ
  iframe Hlt
  ileft
  isplitr
  · ipureintro; exact ⟨rfl, Hsn⟩
  iexists γ, id
  iframe Hss
  ipureintro
  simpa [sessionLeaseOk, sessOptsFold, withLeaseSM, withContextM, SessionOpts.init] using Hid

theorem electionServer.Leader.wp_proofQueue
    (es c req : Loc) (cctx : GoInterface) (nsl : GoSlice) (name : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (maxReq : Nat) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election ∗
      levelTok 0 ∗ (isElectionServer es c ∗ sessionStartClient c cctx ∗ sessionRevokeReady c ∗
      leaderClient c (name ++ go!"/") ∗
      structFieldRef v3electionpb.LeaderRequest go!"Name" req ↦□ nsl ∗ nsl ↦*□ name ∗
      ⌜v3rpc.etcdMaxRequestBytesOk maxReq ∧
        v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) name⌝ ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx) }}
    (App (App (Val (es @!! go.GoType.PointerType electionServer.ty @!! go!"Leader"))
      (Val #(GoInterface.ok ctx))) (Val #req))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (hdr kp : Loc) (R : w64) (kv : EtcdKv)
          (v : v3electionpb.LeaderResponse),
        resp ↦ v ∗ ⌜v.Header' = hdr ∧ v.Kv' = kp⌝ ∗ hdrRevAt hdr R ∗ etcdReached R ∗
        kvValAt kp kv ∗ leaderKvAt (name ++ go!"/") kv R) ∨
      ⌜resp = null ∧ err ≠ GoInterface.nil⌝) }} := by
  wp_start as ⟨Hlt, #Hes, #Hsc, #Hready, #Hmc, #Hnf, #Hns, %Hrecv, #Hctx, #HctxC⟩
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency $$ []
  · iPkgInit
  wp_auto
  wp_apply electionServer.session.wp_proofStart es c cctx _ ctx cs
    $$ [$Hlt $Hes $Hsc $Hready $Hctx $HctxC] as %s %err ⟨Hlt, Hs⟩
  icases Hs with (⟨%Hs, %γ, %id, #Hss, -⟩ | %Hs)
  rotate_left
  · obtain ⟨rfl, Herr⟩ := Hs
    cases err with
    | nil => exact absurd rfl Herr
    | ok e =>
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iright
      ipureintro
      exact ⟨rfl, Herr⟩
  obtain ⟨rfl, Hsn⟩ := Hs
  (try wp_auto)
  wp_apply wp_bytes_to_string nsl name DFrac.discard $$ [$Hns] as -
  (try wp_auto)
  wp_apply NewElection.wp_proof_at leaderClient s γ c id name $$ [$Hcpkg $Hss $Hmc] as %e ⟨#He, -⟩
  · ipureintro; exact v3rpc.grpcRecvBytesOk.lt Hrecv.1 Hrecv.2
  (try wp_auto)
  ihave #Hlo := etcdReached_zero (GF := GF)
  wp_apply Election.Leader.wp_proofQueue e s γ c id (name ++ go!"/") ctx cs (W64 0)
    $$ [$Hcpkg $Hlt $He $Hctx $HctxC $Hlo] as %l %lerr ⟨Hlt, Hl⟩
  icases Hl with (⟨%Hle, %R, %kp, %kv, #Hrr, #HR, #Hone, #Hlk, -⟩ | ⟨%Hln, #Hpe, -⟩ | %Hle)
  · subst Hle
    iunfold getRespRev at Hrr
    icases Hrr with ⟨%hdr, #Hhf, %Hhn, #Hhr⟩
    iunfold getRespOneKv at Hone
    icases Hone with ⟨%sl, #Hslf, #Hsl, #Hkv⟩
    (try wp_auto)
    ihave %Hlen := ownSlice_len $$ Hsl
    rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len by
      simp at Hlen; word)]
    icases ownSlice_elem_acc (sint.Z (W64 0)) kp sl DFrac.discard [kp] (by word) (by simp)
      $$ Hsl with ⟨#Hpe, -⟩
    (try wp_auto)
    irename «$r0» => Hr
    generalize «$r0_ptr» = r0 at *
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    ileft
    isplitr
    · ipureintro; rfl
    iexists hdr, kp, R, kv, _
    iframe Hr Hkv Hlk HR
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    iunfold hdrRevAt
    iframe Hhr
    ipureintro; exact Hhn
  · iunfold isPkgErr at Hpe
    icases Hpe with ⟨-, %Hne'⟩
    cases lerr with
    | nil => exact absurd rfl Hne'
    | ok e =>
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iright
      ipureintro
      exact ⟨rfl, Hne'⟩
  · obtain ⟨-, Hne'⟩ := Hle
    cases lerr with
    | nil => exact absurd rfl Hne'
    | ok e =>
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iright
      ipureintro
      exact ⟨rfl, Hne'⟩

/-- A successful lookup identifies the oldest key under the requested name. -/
theorem ElectionServer.wp_Leader_queue (sv : GoInterfaceOk) (c req : Loc) (cctx : GoInterface)
    (nsl : GoSlice) (name : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (maxReq : Nat) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election ∗
      levelTok 0 ∗ isElectionService sv c ∗ sessionStartClient c cctx ∗
      sessionRevokeReady c ∗ leaderClient c (name ++ go!"/") ∗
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
        resp ↦ v ∗ ⌜v.Header' = hdr ∧ v.Kv' = kp⌝ ∗ hdrRevAt hdr R ∗ etcdReached R ∗
        kvValAt kp kv ∗ leaderKvAt (name ++ go!"/") kv R) ∨
      ⌜resp = null ∧ err ≠ GoInterface.nil⌝) }} := by
  iintro %Φ ⟨#Hpkg, Hlt, #Hs, Hargs⟩ HΦ
  iunfold isElectionService at Hs
  icases Hs with ⟨%es, %he, #Hes⟩
  obtain ⟨rfl, -⟩ := he
  iapply electionServer.Leader.wp_proofQueue es c req cctx nsl name ctx cs maxReq
    $$ [$Hpkg $Hlt $Hes $Hargs] HΦ

end Perennial.EtcdGrove.v3election
