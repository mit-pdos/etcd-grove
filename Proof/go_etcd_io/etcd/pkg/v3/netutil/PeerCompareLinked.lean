/-
The comparison in both passes of netutil.urlsEqual, for the canonical
IPv4 addresses used by the deployment. The membership join checks each
existing peer against candidate URLs, including unequal ones.
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.netutil.ParsePeerURL
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.normalizeHost
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.normalizePort
public import Net.Proof.net.SplitHostPortLinked
public import Net.Proof.net.ParseIPLinked
public import Net.Proof.net.IPStringLinked
public import Perennial.Proof.strings.Link

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

private theorem peerPrefix {s : GoString} (hs : types.plainPeerURL s) :
    s = go!"http://" ++ s.drop 7 := by
  obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 hs.1
  rw [← ht]
  simp

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.netutil.Assumptions]

/-- On plain HTTP peer URLs the normalized comparison returns exactly
byte equality, even on two different hosts or ports. A false result in
the first pass still sends the caller to resolveTCPAddrs. -/
theorem netutil.urlsHostNormalizedEqual.wp_peer (a b : GoString)
    (ha : types.plainPeerURL a) (hb : types.plainPeerURL b)
    (hia : netutil.ipv4HostPort (a.drop 7)) (hib : netutil.ipv4HostPort (b.drop 7)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.netutil }}
      (App (App (Val (@! netutil.urlsHostNormalizedEqual)) (Val #(netutil.peerURLOf a)))
        (Val #(netutil.peerURLOf b)))
    {{ RET #(decide (a = b)); True }} := by
  have hNorm : netutil.normalizeHost.spec (GF := GF) (hG := hG) :=
    netutil.normalizeHost.wp_proof _root_.Perennial.net.SplitHostPort.wp_linked
      _root_.Perennial.strings.wp_Trim _root_.Perennial.net.ParseIP.wp_linked
      _root_.Perennial.net.IP.To4.wp_linked _root_.Perennial.net.IP.String.wp_linked
      netutil.normalizePort.wp_proof
  wp_start as -
  wp_auto
  wp_apply (hNorm (a.drop 7) hia)
  wp_apply (hNorm (b.drop 7) hib)
  by_cases h : a = b
  · subst b
    simp only
    try wp_auto
    iapply HΦ
    itrivial
  · have hne : a.drop 7 ≠ b.drop 7 := fun he =>
      h ((peerPrefix ha).trans ((congrArg (go!"http://" ++ ·) he).trans (peerPrefix hb).symm))
    rw [decide_eq_false h, decide_eq_false hne]
    wp_auto
    iapply HΦ
    itrivial

end proof
end Perennial.EtcdGrove
