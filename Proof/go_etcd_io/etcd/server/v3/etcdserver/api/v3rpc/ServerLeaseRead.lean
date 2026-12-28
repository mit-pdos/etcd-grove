/-
**The server's lease reads meet the handlers' contract** (the lease rows at the gRPC level,
`notes/lease-grpc-plan.md`): `raftLeaseRead s E γl S R` (`InvLeaseRead.lean`) from the server's
proved `EtcdServer.LeaseTimeToLive.spec` and `EtcdServer.LeaseLeases.spec`, at the per-call
resources `S := leaseRdSlot s E γr` (`E.RD`, and for a forwarded `LeaseTimeToLive` its timeout context's level
token and the server's reader-side state) and the revision reader `R := mvcc.api.revRd E.γ true` (#102 item 6,
2026-12-22: a `Rev` slot of the store and the level-0 token, which the lessor's reader pool `lessorRdPool γl` and the
leases' pools, leveled pools at level 0, borrow from in turn: a gRPC run has it in its bundle, `srvRunBundle`,
stage B) (`srvKVAns`'s `revR`, so that the handlers' `A.revR` is it;
`LeaseLeases`' `newHeader()` reads the store's revision with it; `lean`'s store reader). The
two specs' bounds premises are this theorem's. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvLeaseRead
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LeaseTimeToLive
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LeaseLeases
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LeaseRenew
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvLeaseKeepAlive
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The server's lease reads, from its linked specs** (narrow R1, 2026-12-21: over `LeaseTimeToLive.specPeer`, without
`leasePeersOk`; no premise but the server's facts and the
bounds the two specs take, and the lessor's reader pool): `raftLeaseRead` at `S := leaseRdSlot s E γr` and `R := mvcc.api.revRd E.γ true`; the server's header ids `cs ms` stay inside
(`leasesAns`). -/
theorem raftLeaseRead_of_serverP
    (hTTL : EtcdServer.LeaseTimeToLive.specPeer (GF := GF) (hG := hG))
    (hLs : EtcdServer.LeaseLeases.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γl : GName) (cs ms : w64)
    (hT : threadBound GF ≤ 2 ^ 30 - 1) (hR : receiptBound GF ≤ 2 ^ 62) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthAt s E ∗
        srvAuthLeaseLb s E ∗ srvLessorRd s γl ∗ lease.lessorRdPool γl ∗ srvHeaderFacts s cs ms ∗ srvPeerRt s ⊢
      raftLeaseRead ρ.kv.au s E γl ρ.raft.raft (leaseRdSlot s E γr)
        (mvcc.api.revRd E.γ true) := by
  iintro ⟨#Hpkg, #Hq, #Hrd, #Hat, #Hal, #Hlr, #Hpool, #Hhf, #Hprt⟩
  ihave %hau := isServerReadM_au ρ.kv.au s E γr $$ Hrd
  iunfold raftLeaseRead
  isplitr
  · iunfold lessorTTLOk
    rw [show mvcc.api.revRd (GF := GF) E.γ true = iprop(mvcc.api.mvccRevSlots E.γ 1 ∗ levelTok 0) from rfl]
    iintro %ci %tok %cd %r %dq %v %n %m !> %Φ ⟨HS, ⟨HR, Htok⟩, #Hctx, #Hlib, #HtokC, #Hnet, #Hcause, #Hpub, #Hllb, Hr⟩ HΦ
    iunfold leaseRdSlot at HS
    icases HS with ⟨HRD, Hetok, Hrrd⟩
    wp_apply (hTTL s E ρ γr γl ci cd tok r dq v n m) $$ [HRD Htok Hetok Hrrd Hr]
      as %resp %err ⟨HRD, Htok, Hetok, Hrrd, Hr, Hans⟩
    · iframe; iframe #; ipureintro; exact hT
    iapply HΦ
    unfold leaseRdSlot
    iframe
    iunfold ttlAns
    icases Hans with (⟨%He, ⟨%w, Hw, %Hh, %Hid, Hhv, Huf, #Hf, ⟨%kbs, %ks, Hks, Hkbs, Hkv⟩⟩, #Hout, #Hcf⟩ | Herr)
    · ileft
      iframe Hout Hcf
      isplitr
      · ipureintro; exact He
      iexists w; iframe Hw Hhv Huf Hf
      isplitr
      · ipureintro; exact Hh
      isplitr
      · ipureintro; exact Hid
      iexists kbs, ks; iframe Hks Hkbs Hkv
    · iright; iexact Herr
  · iunfold lessorLeasesOk
    rw [show mvcc.api.revRd (GF := GF) E.γ true = iprop(mvcc.api.mvccRevSlots E.γ 1 ∗ levelTok 0) from rfl]
    iintro %ci %tok %cd %r %n %m !> %Φ ⟨HS, ⟨HR, Htok⟩, #Hctx, #Hlib, #HtokC, #Hpub, #Hllb⟩ HΦ
    iunfold leaseRdSlot at HS
    icases HS with ⟨HRD, Hetok, Hrrd⟩
    wp_apply (hLs s E γr γl ci cd tok r ms cs n m) $$ [HRD Htok HR]
      as %resp %err ⟨Htok, HR, HRD, Hans⟩
    · iframe; iframe #; rw [hau]; iframe #; ipureintro; exact ⟨hT, hR⟩
    iapply HΦ
    unfold leaseRdSlot
    iframe
    iunfold leasesAns
    icases Hans with (⟨%He, %i, %ids, %Hmi, #Hids, Hresp, #Hchk⟩ | Herr)
    · ileft
      iframe
      isplitr
      · ipureintro; exact He
      iframe #
      ipureintro; exact Hmi
    · iright; rw [← hau]; iexact Herr

/-- **The server's lease reads, from its linked specs, under `leasePeersOk`**: `raftLeaseRead_of_serverP`. -/
theorem raftLeaseRead_of_server (hTTL : EtcdServer.LeaseTimeToLive.spec (GF := GF) (hG := hG))
    (hLs : EtcdServer.LeaseLeases.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γl : GName) (cs ms : w64)
    (hT : threadBound GF ≤ 2 ^ 30 - 1) (hR : receiptBound GF ≤ 2 ^ 62) (hP : leasePeersOk) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthAt s E ∗
        srvAuthLeaseLb s E ∗ srvLessorRd s γl ∗ lease.lessorRdPool γl ∗ srvHeaderFacts s cs ms ∗ srvPeerRt s ⊢
      raftLeaseRead ρ.kv.au s E γl ρ.raft.raft (leaseRdSlot s E γr)
        (mvcc.api.revRd E.γ true) :=
  raftLeaseRead_of_serverP (hTTL hP) hLs s E ρ γr γl cs ms hT hR

/-- **The server's header fields, from its request side** (a law: `raftLeaseRead_of_server`'s
`srvHeaderFacts` premise needs no source of its own): the cluster's id and the member's of
`isServerReqM`'s fields (`srvReqFieldsAtM`: `cluster`, `memberID`, `lead`, `srvPeersOk`'s
`clusterCid`). -/
theorem srvHeaderFacts_of_reqM (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isServerReqM (GF := GF) on s E ρ ⊢ ∃ cs ms : w64, srvHeaderFacts s cs ms := by
  iintro #H
  ihave ⟨%v, #Hf⟩ : ∃ v : ReqFields, srvReqFieldsAtM s E ρ v $$ [H]
  · cases on with
    | false =>
      iunfold isServerReqM at H
      icases H with ⟨#Hv, -⟩
      iexact Hv
    | true =>
      iunfold isServerReqM at H
      icases H with ⟨#Hv, -, -⟩
      iexact Hv
  iunfold srvReqFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hmid, #Hlead, #Hcl, -, #Hpeers, -, -, -, -, -⟩
  iunfold srvPeersOk at Hpeers
  icases Hpeers with ⟨#Hcid, -, -⟩
  iexists v.cid, v.memberID
  iunfold srvHeaderFacts
  iexists v.cluster
  iframe #
  iunfold srvAtomicU64 at Hlead
  iunfold srvLeadInv
  iexact Hlead

/-- **The server's renewals, from its linked spec** (the keep-alive's contract): `raftLeaseRenew` at
`(E.RD ∗ srvLgReader s ∗ srvReadReader s γr) ∗ revRd E.γ true`, the loop's own readers with the header's revision
resource (`A.revR`), whose level 0 the renewal uses (#102 item 6, 2026-12-22), over the server's
facts, its peer round tripper (`srvPeerRt`) and the spec's thread bound. -/
theorem raftLeaseRenew_of_server (hRn : EtcdServer.LeaseRenew.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γl : GName)
    (hT : threadBound GF ≤ 2 ^ 30 - 1) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthAt s E ∗
        srvAuthLeaseLb s E ∗ srvLessorRd s γl ∗ lease.lessorRdPool γl ∗ srvPeerRt s ⊢
      raftLeaseRenew ρ.kv.au s E γl
        iprop((E.RD ∗ srvLgReader s ∗ srvReadReader s γr) ∗ mvcc.api.revRd E.γ true) := by
  iintro ⟨#Hpkg, #Hq, #Hrd, #Hat, #Hal, #Hlr, #Hpool, #Hpr⟩
  iunfold raftLeaseRenew
  iintro %ci %tok %cd %id %n %m !> %Φ ⟨⟨⟨HRD, Hlg, Hrr⟩, Hrev⟩, #Hctx, Hetok, #Hlib, #Hspc, #HtokC, #Hnet, #Hcause, #Hpub,
    #Hllb⟩ HΦ
  icases (mvcc.api.revRd_true_iff E.γ).1 $$ Hrev with ⟨Hsl, Htok⟩
  wp_apply (hRn s E ρ γr γl ci cd tok id n m) $$ [HRD Htok Hlg Hrr Hetok]
    as %ttl %err ⟨HRD, Htok, Hetok, Hlg, Hrr, Hans⟩
  · iframe; iframe #; ipureintro; exact hT
  iapply HΦ
  isplitl [HRD Hlg Hrr Hsl Htok]
  · iframe HRD Hlg Hrr
    iapply (mvcc.api.revRd_true_iff E.γ).2
    iframe
  iframe Hetok
  iunfold renewAns
  icases Hans with (⟨%Hn, Hc⟩ | Herr)
  · ileft
    isplitl []
    · ipureintro; exact Hn
    isplitl []
    · imodintro; itrivial
    iexact Hc
  · iright; iexact Herr

end proofs

end v3rpc
end EtcdGrove
end Perennial
