/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/newStreamRoundTripper.lean` (rafthttpfix,
2026-11-20; until then a trust-boundary axiom): `transport.NewTimeoutTransport(tlsInfo, dialTimeout, ConnReadTimeout, ConnWriteTimeout)`, the timeouts read from rafthttp's fact, over `NewTimeoutTransport`'s spec.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.newStreamRoundTripper
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutTransport

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.client.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions]

/-- `rafthttp.newStreamRoundTripper.wp_proof` for any predicate of the error (p2-su-err) and any premise `T` of the `TLSInfo`
(p2-mainlibs, 2026-12-28). -/
theorem rafthttp.newStreamRoundTripper.wp_proofErrT (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop)
    (Er : GoInterface → IProp GF)
    (hNTT : transport.NewTimeoutTransport.specErrT T Er (GF := GF) (hG := hG)) :
    rafthttp.newStreamRoundTripper.specErrT T Er (GF := GF) (hG := hG) := by
  intro tls dt Htls HT
  wp_start as #Hover
  ihave #Htp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport $$ []
  · iPkgInit
  ihave Hri : (go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.rafthttpInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hri with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HCRT, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HCWT, -⟩
  imod (startCell_over ⊤ CoPset.subseteq_top _ _) $$ Hover HCRT with #HCRTr
  imod (startCell_over ⊤ CoPset.subseteq_top _ _) $$ Hover HCWT with #HCWTr
  wp_auto
  wp_apply hNTT tls dt (W64 5000000000) (W64 5000000000) Htls HT as %tr %err Hres
  iapply HΦ
  icases Hres with (Hne | ⟨%He, #Hrt⟩)
  · ileft; iexact Hne
  · iright; isplitl
    · ipureintro; exact He
    · iunfold transport.peerRtOk; iexists tr; isplitr
      · ipureintro; rfl
      · iexact Hrt

/-- `rafthttp.newStreamRoundTripper.wp_proof` for any predicate of the error (p2-su-err). -/
theorem rafthttp.newStreamRoundTripper.wp_proofErr (Er : GoInterface → IProp GF)
    (hNTT : transport.NewTimeoutTransport.specErr Er (GF := GF) (hG := hG)) :
    rafthttp.newStreamRoundTripper.specErr Er (GF := GF) (hG := hG) :=
  fun tls dt Htls => rafthttp.newStreamRoundTripper.wp_proofErrT (fun _ => True) Er
    (fun info dt rd wr h _ => hNTT info dt rd wr h) tls dt Htls trivial

theorem rafthttp.newStreamRoundTripper.wp_proof
    (hNTT : transport.NewTimeoutTransport.spec (GF := GF) (hG := hG)) :
    rafthttp.newStreamRoundTripper.spec (GF := GF) (hG := hG) :=
  rafthttp.newStreamRoundTripper.wp_proofErr errNe hNTT

end proof

end EtcdGrove
end Perennial
