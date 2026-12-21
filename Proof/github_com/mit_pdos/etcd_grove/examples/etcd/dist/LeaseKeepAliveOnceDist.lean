/-
`(*lessor).KeepAliveOnce(ctx, id)` at the cluster view (#101 item 2, 2026-12-21): `lessor.KeepAliveOnce.spec` at the
keep-alive entries of the endpoints' tables. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.lessor__KeepAliveOnce
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseKeepAliveOnceDist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace view

open Iris Iris.BI Iris.ProofMode Net client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- See the spec's docstring. -/
theorem Lease_KeepAliveOnce_dist.wp_proof (wp_KAO : lessor.KeepAliveOnce.spec (GF := GF) (hG := hG)) :
    Lease_KeepAliveOnce_dist.spec (GF := GF) (hG := hG) := by
  intro π cl lp eps V Γ M ctx cd id hlm hauth
  iintro %Φ ⟨#Pc, Hlt, #Hlc, #Hctx, #Hce, #Hic, #Heof⟩ HΦ
  icases view.lessorRemote_of_leaseClientAtL cl lp eps V Γ M $$ Hlc with ⟨%conn, #Hrem⟩
  ihave #Hlc' := Hlc
  iunfold leaseClientAtL at Hlc'
  icases Hlc' with ⟨-, -, -, #Hms⟩
  ihave #Hreg := ka_streams_at Γ M hauth hlm eps $$ Hms
  wp_apply (wp_KAO lp conn eps kaUpV (fun _ _ => etcdKaSpecV Γ.kv)
      (fun (q : KaReqM) (r : w64 × w64) =>
        (iprop(⌜r.1 = q.id⌝ ∗ (⌜r.2 = W64 0⌝ ∨ kaKtV Γ.kv r.1 r.2)) : IProp GF))
      ctx cd id) $$ [$Hlt] as %resp %err ⟨Hlt, Hres⟩
  · iframe #
    isplitr
    · iintro !>
      unfold kaUpV
      ipureintro
      exact ⟨rfl, rfl⟩
    iintro !> %a %md %γs %Dn #HS
    iintro !> %r Hd
    unfold etcdKaSpecV
    ihave Hv := HS $$ %0 %r Hd
    unfold etcdKaDnV
    icases Hv with ⟨%q, #Hq, %hid, Ht⟩
    iexists q
    unfold upAt
    iframe Hq Ht
    ipureintro
    exact hid
  icases Hres with (⟨%hne, %r, #Hr, ⟨%hid, Ht⟩, %herr⟩ | %herr)
  · iapply HΦ
    iframe Hlt
    ileft
    iframe Hr Ht
    ipureintro
    exact ⟨hne, hid, herr⟩
  · iapply HΦ
    iframe Hlt
    iright
    ipureintro
    exact herr

end proof

end view
end etcd_dist
end EtcdGrove
end Perennial
