/-
**The results of `client/pkg/srv`** (discovery through DNS SRV records, 2026-12-28): each function's proof instantiated with
its callees' results, over the two laws of `net` (`net.LookupSRV.spec`, `net.ResolveTCPAddr.spec`: hypotheses, no axiom).
Written by hand. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.srv.GetSRVService
public import Proof.go_etcd_io.etcd.client.pkg.v3.srv.GetCluster
public import Proof.go_etcd_io.etcd.client.pkg.v3.srv.GetClient
public import Net.Proof.net.JoinHostPort
public import Net.Proof.net.TCPAddr__String
public import Proof.strings.TrimSuffix
public import Proof.net.url.Results
public import Proof.fmt.ErrorfWraps
public import Proof.fmt.ErrorfPlain
public import Proof.fmt.ErrorfPlainRd
public import Proof.fmt.ErrorfErrs
public import Perennial.Proof.internal.bytealg.Link
public import Perennial.Proof.fmt

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section results
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.srv.Assumptions]

theorem srv.wp_GetSRVService : srv.GetSRVService.spec (GF := GF) (hG := hG) :=
  srv.GetSRVService.wp_proof _root_.Perennial.fmt.wp_Sprintf

theorem srv.wp_GetCluster (hLookup : net.LookupSRV.spec (GF := GF) (hG := hG))
    (hResolve : net.ResolveTCPAddr.spec (GF := GF) (hG := hG)) : srv.GetCluster.spec (GF := GF) (hG := hG) :=
  srv.GetCluster.wp_proof hLookup hResolve
    (_root_.Perennial.net.JoinHostPort.wp_proof internal.bytealg.wp_IndexByteString)
    _root_.Perennial.net.TCPAddr.String.wp_proof strings.TrimSuffix.wp_proof _root_.Perennial.net.url.URL.String.wp
    _root_.Perennial.fmt.wp_Sprintf (fmt.ErrorfPlainRd.wp_proof fmt.ErrorfPlain.wp_proof) fmt.ErrorfWraps.wp_proof

theorem srv.wp_GetClient (hLookup : net.LookupSRV.spec (GF := GF) (hG := hG)) :
    srv.GetClient.spec (GF := GF) (hG := hG) :=
  srv.GetClient.wp_proof srv.wp_GetSRVService hLookup
    (_root_.Perennial.net.JoinHostPort.wp_proof internal.bytealg.wp_IndexByteString)
    _root_.Perennial.net.url.URL.String.wp _root_.Perennial.fmt.wp_Sprintf fmt.ErrorfErrs.wp_proof

end results

#print axioms srv.wp_GetSRVService
#print axioms srv.wp_GetCluster
#print axioms srv.wp_GetClient

end EtcdGrove
end Perennial
