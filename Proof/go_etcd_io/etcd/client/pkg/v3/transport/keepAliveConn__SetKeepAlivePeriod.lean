/-
The proof of `(*keepAliveConn).SetKeepAlivePeriod`, over `(*net.TCPConn).SetKeepAlivePeriod`'s spec.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.keepAliveConn__SetKeepAlivePeriod
public import Net.Spec.net.TCPConn__SetKeepAlivePeriod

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

theorem transport.keepAliveConn.SetKeepAlivePeriod.wp_proof
    (hSet : _root_.Perennial.net.TCPConn.SetKeepAlivePeriod.spec (GF := GF) (hG := hG))
    (hErr : resErr_netErrOrNil.law (GF := GF) (hG := hG)) :
    transport.keepAliveConn.SetKeepAlivePeriod.spec (GF := GF) (hG := hG) := by
  intro k t cn a x y d
  wp_start as ⟨#Hk, #Hc, #His⟩
  ihave #Hsys := net.connAt_errnoOk _ _ _ _ _ _ $$ Hc
  wp_auto
  wp_apply hSet t cn true a x y d (fun res => iprop(⌜∃ st, SockOptOutcome st (keepIdleValid d) res⌝)) $$ [] as %err ⟨%res, -, #HE⟩
  · iframe Hc
    iapply sockopt_au $$ His
  iapply HΦ
  iapply hErr _ _ _ _ _ _ _ net.edTyped_none $$ [$Hsys $HE]

end proof

end EtcdGrove
end Perennial
