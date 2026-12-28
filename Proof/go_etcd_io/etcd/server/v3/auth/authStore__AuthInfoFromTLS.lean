/-
`(*authStore).AuthInfoFromTLS` over its body: the context's peer is the transport's (`peer.peerCtxOk`), whose
`AuthInfo` is nil or insecure's `info`, so the checked assertion to `credentials.TLSInfo` fails and the result is
`nil`; the TLS state after it is not reached. Until 2026-12-28 a trust-boundary axiom.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__AuthInfoFromTLS
public import Spec.google_golang_org.grpc.peer.FromContext

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

theorem auth.authStore.AuthInfoFromTLS.wp_proof
    (wp_FromContext : peer.FromContext.spec (GF := GF) (hG := hG)) :
    auth.authStore.AuthInfoFromTLS.spec (GF := GF) (hG := hG) := by
  intro st R M ctx
  wp_start as ⟨-, #Hpeer, -⟩
  wp_auto
  wp_apply wp_FromContext ctx as %p %ok Hp
  · iframe #
  icases Hp with (%hp | ⟨%hok, #Hheld⟩)
  · obtain ⟨rfl, rfl⟩ := hp
    wp_auto
    iapply HΦ
    iunfold authInfoRO
    ileft; ipureintro; rfl
  subst hok
  iunfold peer.peerHeld at Hheld
  icases Hheld with (%hne | ⟨%l, %pv, %a, %la, %hpv, #Hl⟩)
  · exact absurd rfl (hne _ rfl)
  obtain ⟨hv, -, -, hai⟩ := hpv
  obtain rfl : p = l := by
    simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq, true_and] at hv
    exact go.intoVal_inj hv
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  ihave Hs := typedPointsto_split _ _ _ $$ Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hs with ⟨-, -, #HI, -⟩
  wp_auto
  simp only [decide_eq_false Hnn]
  rcases hai with hai | hai <;> rw [hai]
  · wp_auto
    iapply HΦ
    iunfold authInfoRO
    ileft; ipureintro; rfl
  · -- insecure's `info`: not a `TLSInfo`
    simp only [interface.mkOk]
    wp_auto
    iapply HΦ
    iunfold authInfoRO
    ileft; ipureintro; rfl

end proof

end EtcdGrove
end Perennial
