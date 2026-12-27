/-
**`parse` of `Args(c)`** (real start-up, 2026-12-24; Lean-first, no Rocq counterpart): `etcdmain.config.parse.spec` for the
command line of a deployment. `parseArgs_of` says that it returns no error and that the resulting configuration is
`embedCfg c ps r`, but for the logging's fields, for a `c` with `cfgArgsOk` and a machine with no `ETCD_*` variable
of a flag.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainArgs
public import Spec.go_etcd_io.etcd.server.v3.etcdmain.config__parse

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

namespace etcd_dist

open github_com.mit_pdos.etcd_grove.examples.etcd.dist etcdstart

section law
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `Args(c)`'s logging is what `setupLogging`'s proof covers: `NewConfig`'s defaults, at level `error`. -/
theorem embedCfg_defaultLogging (c : server.Config) (ps : List server.Peer) (r : embed.ParsedRefs) :
    (r.logOutputs ↦* [go!"default"] ∗ r.loggerMu ↦ (zeroValDef : _root_.Perennial.sync.RWMutex) : IProp GF) ⊢
      embed.defaultLogging (embedCfg c ps r) := by
  unfold embed.defaultLogging
  iintro ⟨Hout, Hmu⟩
  isplitr
  · ipureintro
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [show (embedCfg c ps r).LogOutputs' = r.logOutputs from rfl, show (embedCfg c ps r).loggerMu' = r.loggerMu from rfl]
  iframe Hout Hmu

/-- See the file header. `wp_parse` is `etcdmain.config.parse.wp_linked`'s conclusion. -/
theorem parseArgs_of (wp_parse : etcdmain.config.parse.spec (GF := GF) (hG := hG) embed.defaultLogging)
    [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
    (c : server.Config) (ps : List server.Peer) (hc : cfgArgsOk c)
    (p f : Loc) (l : embed.FlagLocs) (m : etcdmain.MainLocs) (r0 : embed.CfgRefs) (lvl : GoString) (arguments : GoSlice)
    (hver : Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_VERSION" = [])
    (henv : ∀ n ∈ etcdmain.mainNames, Fs.fsEnv (L := hG.goose_localGS) (flags.envName go!"ETCD" n) = [])
    (g : GoString → IProp GF) (σ0 : GMap GoString Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil ∗
        isPkgInit (PROP := IProp GF) pkg_id.internal.testlog ∗
        isPkgInit (PROP := IProp GF) pkg_id.net ∗ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.tlsutil ∗ embed.varsInit ∗ etcdmain.varsInit ∗ embed.raftTimeouts ∗ ownInitLb g σ0 ∗
        etcdmain.ownCmd p f l m r0 (etcdmain.mainSt0 r0 lvl) [] ∗
        arguments ↦*□ ((mainArgs c ps).map fun a => flag.argText a.name a.text) }}
      (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config.ty @!! go!"parse")) (Val #arguments))
    {{ (r : embed.ParsedRefs) (c' : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config), RET #interface.nil;
        ⌜etcdmain.keepsRefs r0 r ∧ embed.sameButLogging (embedCfg c ps r) c'⌝ ∗
        (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p) ↦ c' ∗ zapLoggerOk c'.logger' ∗ embed.ownLoggerMu c'.loggerMu' ∗
        etcdmain.ownParsed r (argVals c) ∗
        featuregate.isGate r0.gate serverGateKnown (featuregate.setGates serverGateKnown ∅ (argGates c)) ∗
        (∃ m : GMap GoString Bool, r0.flagsSet ↦$ m ∗
          ⌜∀ n, m !! n = if n ∈ (mainArgs c ps).map (·.name) then some true else none⌝) ∗ ownInitLb g σ0 }} := by
  have h := wp_parse p f l m r0 lvl arguments (mainArgs c ps) g σ0 (mainArgs_ok ps hc) (mainArgs_stateOk ps hc r0 lvl) hver
    (fun n hn _ => henv n hn) (fun r hk => by rw [parsedCfg_mainArgs c ps r0 lvl r hk]; exact embedCfg_defaultLogging c ps r)
  obtain ⟨hv, -, hg⟩ := applyArgs_mainArgs c ps r0 lvl
  iintro %Φ Hpre HΦ
  iapply h $$ Hpre
  inext
  iintro %r %c' ⟨%hk, Hr⟩
  iapply HΦ
  rw [hv, hg]
  iframe Hr
  ipureintro
  exact ⟨hk.1, parsedCfg_mainArgs c ps r0 lvl r hk.1 ▸ hk.2⟩

end law

end etcd_dist

end EtcdGrove
end Perennial
