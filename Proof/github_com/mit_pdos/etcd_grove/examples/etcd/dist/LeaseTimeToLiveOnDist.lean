/-
`(*lessor).TimeToLive(ctx, id, opts...)` at member `mid`, auth on (with or without attached keys), at the cluster view
(F7, `notes/etcd-dist-f7.md`): proved over the client's generic `lessor.TimeToLive.specKeys` (#98, 2026-12-19; until
then an interim trust-boundary axiom). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseTimeToLiveOnDist
public import Spec.go_etcd_io.etcd.client.v3.lessor__TimeToLive
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnClientLeaseR

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authd

open Iris Iris.BI Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

open Iris.ProofMode authon in
/-- **`Lease_TimeToLiveOn_dist`** (#98, 2026-12-19; until then an interim axiom, reviewed `f7-c.md`, `f7-rerev-c.md`,
`f7-getOn-n1.md`): the client's generic `TimeToLive` with the reply's keys kept (`lessor.TimeToLive.specKeys`: the
`Keys` slice holds the decoded slices of the reply's keys) over the connection `leaseUserAt`'s token fact names
(`leaseUserAt_connR`), at member `mid`'s entry `etcdLeaseTTLSpecVOn` (the auth-on table's in the revocable mode,
`etcdSvcOn_leaseTTLR`), each attempt's precondition the entry's `_D` direction with the attempt's token fact taken in
the reply's continuation (`etcdLeaseTTLSpecVOn_Datt`), which is under `|={⊤}=>` and eliminated after the call. The
member names' injectivity is not used. -/
theorem Lease_TimeToLiveOn_dist.wp_proof (wp_TimeToLive : lessor.TimeToLive.specKeys (GF := GF) (hG := hG)) :
    Lease_TimeToLiveOn_dist.spec (GF := GF) (hG := hG) := by
  intro π cl lp ep V Γ mid cfg n₀ ctx cd om id sl gs _ _ hauth hlm ho
  iintro %Φ ⟨#Pc, Hlt, Huc, Hom, Hctx, Hce, Hopts, #Hn⟩ HΦ
  iunfold callerSupplied at Huc
  ihave ⟨%conn, #Hrem, #Hat, #Ha⟩ := leaseUserAt_connR cl lp ep V Γ mid cfg hauth $$ Huc
  ihave #Hreg := isGrpcRpcMd_on_of_addr (Req := pbLeaseTimeToLiveRequestU) (Rep := pbLeaseTimeToLiveResponse) ep
    go!"/etcdserverpb.Lease/LeaseTimeToLive" Γ mid hauth (etcdLeaseTTLSpecVOn (GF := GF) Γ mid) false
    (etcdSvcOn_leaseTTLR Γ mid hlm) $$ Ha
  iapply wp_fupd
  wp_apply (wp_TimeToLive lp conn [ep] (etcdLeaseTTLSpecVOn (GF := GF) Γ mid)
      (fun r => iprop(|={⊤}=> ttlPostD Γ mid (principalOf cfg) n₀ (id, leaseKeysFold gs false) r))
      ctx om cd id sl gs)
    $$ [Hlt Hom Hctx Hce Hopts] as %resp %err ⟨Hlt, Hres⟩
  · iframe Hlt Hom Hctx Hce Hopts
    iframe #
    imodintro
    inext
    unfold attemptPre
    iintro %md #Hmd
    iapply (etcdLeaseTTLSpecVOn_Datt Γ mid (principalOf cfg) om ho conn md n₀ (id, leaseKeysFold gs false)
      (fun _ => iprop(True)))
    isplitl []
    · imodintro; iintro %_; itrivial
    isplitl []
    · iunfold attTokV; iframe Hat Hmd
    iexact Hn
  icases Hres with (⟨%He, %m, %h, %ks, -, -, #Hid, -, -, #Hks, ⟨%ss, #Hss, #Hk⟩, Hq⟩ | ⟨%He, -⟩)
  · imod Hq with Hq
    iunfold ttlPostD at Hq
    icases Hq with ⟨%Hmid, %n, %hn, #Hpub, Hc1, Hc2⟩
    have hm : m.id = id := Hmid
    subst hm
    imodintro
    iapply HΦ
    iframe Hlt
    ileft
    isplitl []
    · ipureintro; exact He
    isplitl []
    · iexact Hid
    iexists n
    isplitl []
    · ipureintro; exact hn
    iframe Hpub
    isplitl [Hc1]
    · iexact Hc1
    cases hb : leaseKeysFold gs false
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    · simp only [↓reduceIte]
      iexists ks, ss, m.keys
      iframe Hks Hss Hk
      iexact Hc2
  · imodintro
    iapply HΦ
    iframe Hlt
    iright
    ipureintro; exact ⟨He.1, He.2.2⟩

end proof

end authd
end etcd_dist
end EtcdGrove
end Perennial
