/-
**`StartEtcd`'s first call, `inCfg.Validate()`** (`server/embed/etcd.go:111`; p2-su-start, 2026-12-24; Lean-first, no Rocq counterpart): the second
`Validate` of a configuration that `parse` validated already, with a logger builder set and a mutex in use. It succeeds, and leaves its caller what it
had (`etcdmain.ownStart`), at a configuration that differs in the logging's fields only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.StartState
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__Validate

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

/-- The logging's fields are not the ones that `UpdateDefaultClusterFromName` reads or writes. -/
theorem etcdmain.startCfg_same [GooseExts] [GoGlobalContext] {s : etcdmain.MainSt} {r : embed.ParsedRefs}
    {c c' : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config} (hc : etcdmain.startCfg s r c) (h : embed.sameButLogging c c') :
    etcdmain.startCfg s r c' := by
  obtain ⟨c0, h0, rfl⟩ := hc
  obtain ⟨lg0, lo0, b0, f0, f0', rfl⟩ : ∃ lg lo b f f', c0 = { etcdmain.parsedCfg s r with
      logger' := lg, LogOutputs' := lo, ZapLoggerBuilder' := b
      ClientTLSInfo' := { (etcdmain.parsedCfg s r).ClientTLSInfo' with HandshakeFailure' := f }
      PeerTLSInfo' := { (etcdmain.parsedCfg s r).PeerTLSInfo' with HandshakeFailure' := f' } } := ⟨_, _, _, _, _, h0⟩
  refine ⟨{ etcdmain.parsedCfg s r with
      logger' := c'.logger', LogOutputs' := c'.LogOutputs', ZapLoggerBuilder' := c'.ZapLoggerBuilder'
      ClientTLSInfo' := { (etcdmain.parsedCfg s r).ClientTLSInfo' with HandshakeFailure' := c'.ClientTLSInfo'.HandshakeFailure' }
      PeerTLSInfo' := { (etcdmain.parsedCfg s r).PeerTLSInfo' with HandshakeFailure' := c'.PeerTLSInfo'.HandshakeFailure' } }, rfl, ?_⟩
  exact h

/-- A valid state's configuration passes `Validate`'s tests when `startEtcd` gets it, too. -/
theorem etcdmain.startCfg_valid [GooseExts] [GoGlobalContext] {s : etcdmain.MainSt} {r : embed.ParsedRefs}
    {c : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config} (hc : etcdmain.startCfg s r c)
    (hv : embed.validCfg (etcdmain.parsedCfg s r)) : embed.validCfg c := by
  obtain ⟨c0, h0, rfl⟩ := hc
  exact { embed.validCfg_same h0 hv with }

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- See the file header. -/
abbrev etcdmain.ownStart_Validate.law : Prop :=
  ∀ (s : etcdmain.MainSt) (ws : List GoString) (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir) (g : GoString → IProp GF)
    (σ0 : GMap GoString Bool) (ec : Loc) (r : embed.ParsedRefs) (c : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config),
    {{ isPkgInit (PROP := IProp GF) pkg_id.net ∗ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.tlsutil ∗
        embed.varsInit ∗ etcdmain.ownStart s ws R qc D g σ0 ec r c }}
      (App (Val (ec @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config.ty @!! go!"Validate")) (Val #()))
    {{ (c' : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config), RET #interface.nil;
        ⌜embed.sameButLogging c c'⌝ ∗ etcdmain.ownStart s ws R qc D g σ0 ec r c' }}

theorem etcdmain.ownStart_Validate (wp_Validate : embed.Config.Validate.spec (GF := GF) (hG := hG) embed.defaultLogging) :
    etcdmain.ownStart_Validate.law (GF := GF) (hG := hG) := by
  intro s ws R qc D g σ0 ec r c
  iintro %Φ ⟨#H1, #H2, #H3, #H4, #H5, #Hvars, Hs⟩ HΦ
  unfold etcdmain.ownStart etcdmain.ownParsed
  icases Hs with ⟨%Hok, %Hcfg, Hec, #Hlg, Hmu, #Hlgd, Hrefs, Hdisc, Hset, #Hgate, #HgateLaw, Hraft, Hdir, Hown⟩
  obtain ⟨hso, r0, hs, hkr⟩ := Hok
  icases Hrefs with ⟨Hlp, Hlc, Hlh, Hlm, Hap, Hac, Hep, Hcs, Hrefs⟩
  simp only [named]
  ihave %hacl := ownSlice_len _ _ _ $$ Hac
  ihave %hepl := ownSlice_len _ _ _ $$ Hep
  ihave %hcsl := ownSlice_len _ _ _ $$ Hcs
  have hac : r.advertiseClient ≠ slice.nil := by
    intro h
    have h1 := hacl.1
    rw [h] at h1
    unfold embed.urlsSt at h1
    rw [ite_eq_right hs.advertise] at h1
    revert h1; simp only [List.length_singleton]; decide
  have hep : r.endpoints.len = W64 0 := by have := hepl.1; simp only [List.length_nil] at this; word
  have hcs : r.cipherSuites.len = W64 0 := by have := hcsl.1; simp only [List.length_nil] at this; word
  have hv := etcdmain.startCfg_valid Hcfg (hs.valid r hkr hac hep hcs)
  have hg : c.ServerFeatureGate' = fgOf r.gate := by
    obtain ⟨c0, h0, rfl⟩ := Hcfg
    rw [hkr.2.2.2.2, ← hs.gate.1]
    change c0.ServerFeatureGate' = _
    rw [h0]; rfl
  obtain ⟨elp, elc, elh, elm, eap, eac⟩ : c.ListenPeerUrls' = r.listenPeer ∧ c.ListenClientUrls' = r.listenClient ∧
      c.ListenClientHttpUrls' = r.listenClientHttp ∧ c.ListenMetricsUrls' = r.listenMetrics ∧
      c.AdvertisePeerUrls' = r.advertisePeer ∧ c.AdvertiseClientUrls' = r.advertiseClient := by
    obtain ⟨c0, h0, rfl⟩ := Hcfg
    unfold embed.sameButLogging at h0
    rw [h0]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  iapply wp_Validate ec r.gate (DFrac.own 1) c _ _ _ _ _ _ serverGateKnown s.gates hv hs.bindAll hs.hostAll hg
    etcdmain.serverGate_checkpoint.1 etcdmain.serverGate_checkpoint.2 hs.checkpoint $$ [Hec Hmu Hlp Hlc Hlh Hlm Hap Hac]
  · rw [elp, elc, elh, elm, eap, eac]
    iframe H1 H2 H3 H4 H5 Hvars Hgate Hec Hlp Hlc Hlh Hlm Hap Hac
    iapply embed.defaultLogging_of_isLogged
    iframe Hmu
    iframe #
  rw [elp, elc, elh, elm, eap, eac]
  inext
  iintro %c' ⟨%hsame, Hec, #Hlg', Hmu, #Hlgd', Hlp, Hlc, Hlh, Hlm, Hap, Hac⟩
  iapply HΦ $$ %c'
  have hd : c'.Dir' = c.Dir' := congrArg (·.Dir') hsame
  rw [hd]
  isplitr
  · ipureintro; exact hsame
  isplitr
  · ipureintro; exact ⟨hso, r0, hs, hkr⟩
  isplitr
  · ipureintro; exact etcdmain.startCfg_same Hcfg hsame
  iframe
  iframe #

end proof

end EtcdGrove
end Perennial
