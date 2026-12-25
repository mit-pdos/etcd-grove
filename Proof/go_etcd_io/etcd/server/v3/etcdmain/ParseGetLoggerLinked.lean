/-
**`GetLogger` after `parse`** (real start-up, 2026-12-24; Lean-first, no Rocq counterpart): `parse`'s post gives what the calls of
`cfg.ec.GetLogger()` in etcd's `main` need. `embed.Config.GetLogger.wp_owner` is one call by the owner, which has everything back for the
next (`startEtcdOrProxyV2` makes four: line 50, `SetupGlobalLoggers`, `identifyDataDirOrDie`'s argument and the deferred `Sync`);
`embed.Config.GetLogger.wp_thread` is a call by any goroutine, from a pool and a thread token (`e.GetLogger()` in `embed`'s goroutines);
`etcdmain.parse_GetLogger.wp_linked` is `main`'s first two calls, in sequence.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.ParseLinked
public import Proof.go_etcd_io.etcd.server.v3.embed.Logging
public import Proof.go_etcd_io.etcd.server.v3.embed.Config__GetLogger

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

-- `wp_thread` only reads the configuration, at any fraction (as `GetLogger`'s own proof).
attribute [-instance] _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_loggerMu
  _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_logger

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

/-- `cfg.GetLogger()` by the owner of the configuration's mutex (`embed.ownLoggerMu`). -/
theorem embed.Config.GetLogger.wp_owner (p : Loc) (dq : DFrac) (c : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ p ↦{dq} c ∗ embed.ownLoggerMu c.loggerMu' }}
      (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config.ty @!! go!"GetLogger")) (Val #()))
    {{ RET #c.logger'; p ↦{dq} c ∗ embed.ownLoggerMu c.loggerMu' }} := by
  iintro %Φ ⟨#Hsync, Hc, Hmu⟩ HΦ
  icases embed.ownLoggerMu_slot $$ Hmu with ⟨Hs, Hback⟩
  iapply embed.Config.GetLogger.wp_proof p dq c (fun _ => iprop(emp)) $$ [Hc Hs]
  · unfold embed.loggerSlot
    iframe Hsync Hc Hs
  inext
  iintro ⟨Hc, Hs⟩
  iapply HΦ
  iframe Hc
  iapply Hback
  unfold embed.loggerSlot
  iexact Hs

/-- `cfg.GetLogger()` by any goroutine: the slot is borrowed from the pool for the call, for a thread token. -/
theorem embed.Config.GetLogger.wp_thread (N : Namespace) (γ : GName) (p : Loc) (dq : DFrac)
    (c : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ p ↦{dq} c ∗ threadPool.isThreadPool N γ (embed.loggerSlot c.loggerMu') ∗ threadTok }}
      (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config.ty @!! go!"GetLogger")) (Val #()))
    {{ RET #c.logger'; p ↦{dq} c ∗ threadTok }} := by
  wp_start_folded as ⟨Hc, #Hpool, Ht⟩
  imod threadPool.borrow N γ _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Ht] with ⟨Hs, Hloan⟩
  · iframe Ht; iframe #
  iapply wp_fupd
  wp_method_call
  wp_auto
  unfold embed.loggerSlot
  wp_apply _root_.Perennial.sync.RWMutex.wp_RLock c.loggerMu' (fun _ => iprop(emp)) $$ [$Hs] as ⟨Hs, HP⟩
  wp_apply _root_.Perennial.sync.RWMutex.wp_RUnlock c.loggerMu' (fun _ => iprop(emp)) $$ [$Hs $HP] as Hs
  imod threadPool.giveBack N γ _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hs Hloan] with Ht
  · iframe Hpool Hloan Hs
  imodintro
  iapply HΦ
  iframe

/-- **`main`'s first two calls**, `cfg.parse(arguments)` and `cfg.ec.GetLogger()`, over `parse`'s post alone: the logger is not nil, and
everything `parse` gives is still there. -/
abbrev etcdmain.parse_GetLogger.law (P : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config → IProp GF) : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt]
    (p f : Loc) (l : embed.FlagLocs) (m : etcdmain.MainLocs) (r0 : embed.CfgRefs) (lvl : GoString)
    (arguments : GoSlice) (args : List etcdmain.MainArg),
  (∀ a ∈ args, a.ok) →
  etcdmain.stateOk r0 (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) args) (args.map (·.name)) →
  Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_VERSION" = [] →
  (∀ n ∈ etcdmain.mainNames, n ∉ args.map (·.name) → Fs.fsEnv (L := hG.goose_localGS) (flags.envName go!"ETCD" n) = []) →
  (∀ r : embed.ParsedRefs, etcdmain.keepsRefs r0 r → (r.logOutputs ↦* [go!"default"] ∗
    r.loggerMu ↦ (zeroValDef : _root_.Perennial.sync.RWMutex) : IProp GF) ⊢
      P (etcdmain.parsedCfg (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) args) r)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil ∗
      isPkgInit (PROP := IProp GF) pkg_id.internal.testlog ∗
      isPkgInit (PROP := IProp GF) pkg_id.net ∗ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.tlsutil ∗ embed.varsInit ∗ etcdmain.varsInit ∗ embed.ownRaftTimeouts ∗
      etcdmain.ownCmd p f l m r0 (etcdmain.mainSt0 r0 lvl) [] ∗
      arguments ↦*□ (args.map fun a => flag.argText a.name a.text) }}
    (App (Rec BAnon BAnon (App (Val ((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p) @!!
        go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config.ty @!! go!"GetLogger")) (Val #())))
      (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config.ty @!! go!"parse")) (Val #arguments)))
  {{ (r : embed.ParsedRefs) (c' : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config), RET #c'.logger'; ⌜c'.logger' ≠ null⌝ ∗
      ⌜etcdmain.keepsRefs r0 r ∧ embed.sameButLogging (etcdmain.parsedCfg (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) args) r) c'⌝ ∗
      (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p) ↦ c' ∗ zapLoggerOk c'.logger' ∗ embed.ownLoggerMu c'.loggerMu' ∗ embed.isLogged c' ∗ etcdmain.ownParsed r ((etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) args)).vals ∗
      featuregate.isGate r0.gate serverGateKnown ((etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) args)).gates ∗
      (∃ m : GMap GoString Bool, r0.flagsSet ↦$ m ∗ ⌜∀ n, m !! n = if n ∈ args.map (·.name) then some true else none⌝) ∗
      embed.ownRaftTimeouts }}

theorem etcdmain.parse_GetLogger.law_of (P : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config → IProp GF)
    (wp_parse : etcdmain.config.parse.spec (GF := GF) (hG := hG) P) :
    etcdmain.parse_GetLogger.law (GF := GF) (hG := hG) P := by
  intro _S _ok _hX p f l m r0 lvl arguments args h1 h2 h3 h4 h5
  iintro %Φ ⟨#Hsync, Hpre⟩ HΦ
  wp_bind (App (Val (p @!! _ @!! _)) _)
  iapply wp_parse p f l m r0 lvl arguments args h1 h2 h3 h4 h5 $$ Hpre
  inext
  iintro %r %c' ⟨%hk, Hec, #Hlg, Hmu, Hrest⟩
  wp_pures
  iapply embed.Config.GetLogger.wp_owner _ (DFrac.own 1) c' $$ [Hec Hmu]
  · iframe Hsync Hec Hmu
  inext
  iintro ⟨Hec, Hmu⟩
  ihave %hnn := zapLoggerOk_ne_null $$ Hlg
  iapply HΦ $$ %r %c'
  iframe Hec Hmu Hrest
  iframe #
  ipureintro
  exact ⟨hnn, hk⟩

/-- The same over `parse`'s linked result, for a deployment's logging. -/
theorem etcdmain.parse_GetLogger.wp_linked [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (wp_ToUpper : strings.ToUpper.specAscii (GF := GF) (hG := hG))
    (wp_ReplaceAll : strings.ReplaceAll.specByte (GF := GF) (hG := hG))
    (wp_ParseDuration : time.ParseDuration.spec (GF := GF) (hG := hG))
    (wp_ParseIP : _root_.Perennial.net.ParseIP.spec (GF := GF) (hG := hG))
    (hlaw : featuregate.sprintfEnabled.law (GF := GF) (hG := hG))
    (wp_Compact : slices.Compact.spec (GF := GF) (hG := hG)) :
    etcdmain.parse_GetLogger.law (GF := GF) (hG := hG) embed.defaultLogging :=
  etcdmain.parse_GetLogger.law_of embed.defaultLogging
    (etcdmain.config.parse.wp_linked wp_ToUpper wp_ReplaceAll wp_ParseDuration wp_ParseIP hlaw wp_Compact)

end linked

end EtcdGrove
end Perennial
