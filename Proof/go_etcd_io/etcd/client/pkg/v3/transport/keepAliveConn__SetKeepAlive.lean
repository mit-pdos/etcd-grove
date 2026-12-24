/-
The proof of `(*keepAliveConn).SetKeepAlive`, over `(*net.TCPConn).SetKeepAlive`'s spec.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.keepAliveConn__SetKeepAlive
public import Net.Spec.net.TCPConn__SetKeepAlive

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.client.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]
variable [π : NetProtoGS]

theorem transport.keepAliveConn.SetKeepAlive.wp_proof
    (hSet : _root_.Perennial.net.TCPConn.SetKeepAlive.spec (GF := GF) (hG := hG))
    (hErr : resErr_netErrOrNil.law (GF := GF) (hG := hG)) :
    transport.keepAliveConn.SetKeepAlive.spec (GF := GF) (hG := hG) := by
  intro k t cn a x y b
  wp_start as ⟨#Hk, #Hc, #His⟩
  ihave #Hsys := net.connAt_errnoOk _ _ _ _ _ _ $$ Hc
  wp_auto
  wp_apply hSet t cn true a x y b (fun res => iprop(⌜∃ st, SockOptOutcome st (some true) res⌝)) $$ [] as %err ⟨%res, -, #HE⟩
  · iframe Hc
    iapply sockopt_au $$ His
  iapply HΦ
  iapply hErr _ _ _ _ _ _ _ net.edTyped_none $$ [$Hsys $HE]

end proof

end EtcdGrove
end Perennial
