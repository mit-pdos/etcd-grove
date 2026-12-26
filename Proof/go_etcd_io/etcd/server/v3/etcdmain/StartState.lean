/-
**`startEtcdOrProxyV2` around its call of `startEtcd`** (`server/etcdmain/etcd.go:43`; p2-su-main, 2026-12-24; Lean-first, no Rocq counterpart).

* `startOk`: what a command line's state must meet beyond `stateOk`, for the calls between `parse` and `startEtcd`.
* `ownStart`: what the function holds when it calls `startEtcd(&cfg.ec)`.
* `startEtcd.law F Q`, `afterStart.law Q`: `startEtcd` and the statements after it (`startEtcd.lean`, `AfterStart.lean`), joined by any `Q`. `F` is what
  `startEtcd` needs besides `ownStart` (the WAL's directory, the network, ...), which this function only passes on.
* `storeTracing.law`: the function's first statement, `grpc.EnableTracing = false`. **False as it stands** (its docstring).
-/
module

public import Code.go_etcd_io.etcd.server.v3.etcdmain
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.StateOk
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.DataDir
public import Proof.go_etcd_io.etcd.server.v3.embed.Logging
public import Proof.go_etcd_io.etcd.server.v3.features.FlagGates
public import Proof.go_uber_org.zap.PkgInit
public import Proof.runtime.PkgInit
public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

namespace etcdmain

/-- **What the calls between `parse` and `startEtcd` need of the flags' state `s`**: peer and client addresses to listen on, plain advertised URLs
that are not etcd's defaults (so that the machine's default host does not matter), a data directory, and a log level that is not `debug`. -/
structure startOk [GooseExts] [GoGlobalContext] (s : MainSt) : Prop where
  listenPeer : s.vals.listenPeer ≠ []
  listenClient : s.vals.listenClient ≠ []
  plain : ∀ u ∈ (embed.urlsSt s.vals.advertisePeer).urls ++ (embed.urlsSt s.vals.advertiseClient).urls, http.urlRootPlain u
  peer : (embed.urlsSt s.vals.advertisePeer).urls.map embed.urlStr ≠ [go!"http://localhost:2380"]
  client : (embed.urlsSt s.vals.advertiseClient).urls.map embed.urlStr ≠ [go!"http://localhost:2379"]
  dir : s.cfg.Dir' ≠ go!""
  level : s.cfg.LogLevel' ≠ go!"debug"

/-- **`c` is the configuration that `startEtcd` gets** for the flags' state `s`: the parsed one, but for the logging's fields, with this member's own
initial cluster if only its name was set. -/
def startCfg [GooseExts] [GoGlobalContext] (s : MainSt) (r : embed.ParsedRefs) (c : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config) : Prop :=
  ∃ c0, embed.sameButLogging (parsedCfg s r) c0 ∧
    c = embed.defaultedCluster c0 go!"default=http://localhost:2380" (embed.urlsSt s.vals.advertisePeer).urls

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The feature gate's law, `newConfig`'s: it is not nil, and once built it is a gate the server reads. -/
def gateLaw (gate : Loc) : IProp GF :=
  iprop(⌜gate ≠ null⌝ ∗ □ (∀ (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) (E : GMap GoString Bool),
    ⌜(∀ f ∈ serverFeatures, (K !! f).isSome) ∧ featureLabelsOk K⌝ -∗ featuregate.isGate gate K E -∗
    isFeatureGate (fgOf gate) ∗ □ ∀ f : GoString, ⌜(K !! f).isSome⌝ -∗
      featureIs (fgOf gate) f (featuregate.gateValue K E f)))

instance gateLaw_persistent (gate : Loc) : Persistent (gateLaw (GF := GF) (hG := hG) gate) := by
  unfold gateLaw; infer_instance

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **What `startEtcdOrProxyV2` holds when it calls `startEtcd(ec)`**, for the flags' state `s` with the names `ws` set and a data directory in the
state `D`: that the state is valid, for `StartEtcd` validates the configuration again (`etcdmain.ownStart_Validate`); the configuration `c` with everything it refers to, its logger, already set up (`embed.isLogged`), and the logger's mutex, the feature gate, the directory, and the program's
package state. -/
def ownStart (s : MainSt) (ws : List GoString) (R : Fs.Roots) (qc : Qp) (D : DataDir) (g : GoString → IProp GF) (σ0 : GMap GoString Bool)
    (ec : Loc) (r : embed.ParsedRefs) (c : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config) : IProp GF :=
  iprop("%Hok" ∷ ⌜startOk s ∧ ∃ r0 : embed.CfgRefs, stateOk r0 s ws ∧ keepsRefs r0 r⌝ ∗ "%Hcfg" ∷ ⌜startCfg s r c⌝ ∗ "Hec" ∷ ec ↦ c ∗ "#Hlg" ∷ zapLoggerOk c.logger' ∗ "Hmu" ∷ embed.ownLoggerMu c.loggerMu' ∗
    "#Hlgd" ∷ embed.isLogged c ∗
    "Hrefs" ∷ ownParsed r s.vals ∗ "Hdisc" ∷ embed.ownDiscovery r.secure r.auth ∗
    "Hset" ∷ (∃ m : GMap GoString Bool, r.flagsSet ↦$ m ∗ ⌜∀ n, m !! n = if n ∈ ws then some true else none⌝) ∗
    "Hgate" ∷ featuregate.isGate r.gate serverGateKnown s.gates ∗ "#HgateLaw" ∷ gateLaw r.gate ∗
    "Hdir" ∷ D.own R c.Dir' qc ∗ "Hown" ∷ ownInitLb g σ0)

end defs

end etcdmain

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`grpc.EnableTracing = false`**, by the holder of the program's package state. **The law is false**: grpc's package fact (`grpcInit`), which it takes, says that
the variable is read-only for good, and a store to such a variable has a triple only with any postcondition at all. So a theorem that takes this law
is not yet meaningful: its hypotheses cannot be met until the `EnableTracing` conversion, the change of the variable to a start cell (`notes/real-startup-plan.md`, section 9). A rule for the store must exclude a goroutine
already inside grpc (`notes/specs-only/ledger.md`, "grpc, no change"; `startFlag` was withdrawn for want of that). -/
abbrev etcdmain.storeTracing.law : Prop :=
  ∀ (g : GoString → IProp GF) (σ0 : GMap GoString Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ ownInitLb g σ0 }}
    (App (Val (GoInstruction (GoStore go.bool))) (Val (PairV #(globalAddr _root_.Perennial.google_golang_org.grpc.EnableTracing) #false)))
  {{ RET #(); ownInitLb g σ0 }}

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **The shape of `startEtcd(ec)`'s spec** (not its statement: the next piece fixes it): called with `ownStart`, it returns the two channels and an
error, with `Q`. `F`: whatever else it needs. -/
abbrev etcdmain.startEtcd.law (F : IProp GF) (Q : Loc → Loc → Loc → GoInterface → IProp GF) (s : etcdmain.MainSt) (ws : List GoString)
    (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir) : Prop :=
  ∀ (g : GoString → IProp GF) (σ0 : GMap GoString Bool) (ec : Loc) (r : embed.ParsedRefs)
    (c : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config),
  {{ etcdmain.ownStart s ws R qc D g σ0 ec r c ∗ F }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.startEtcd)) (Val #ec))
  {{ (stopped errc : Loc) (err : GoInterface), RET (PairV (PairV #stopped #errc) #err); Q ec stopped errc err }}

end laws

section after
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]

open _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain in
/-- **`startEtcdOrProxyV2`'s statements after its `startEtcd`** (`if err != nil` to `osutil.Exit(0)`), a copy of the translation's text with the
variables' addresses for the variables: the proof of `startEtcdOrProxyV2` fails if it differs from the translation. -/
def etcdmain.afterStart (cfg lg err stopped errc : Loc) : Expr :=
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (Val doExecute)
  (Let "$a0" (Val #(W64 0))
  (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.go_etcd_io.etcd.pkg.v3.osutil.Exit []))) (Val #())) (Var "$a0"))))))
  (Let "$ch0" (App (Val (GoInstruction (GoLoad (go.GoType.ChannelType go.ChanDir.recvonly go.error)))) (Val #errc))
  (Let "$ch1" (App (Val (GoInstruction (GoLoad (go.GoType.ChannelType go.ChanDir.recvonly (go.GoType.StructType []))))) (Val #stopped))
  (App (Val (GoInstruction SelectStmt)) (SelectStmtClauses none [(CommClause (RecvCase go.error (Var "$ch0")) (Lam "$recvVal"
  (Let "$r0" (Fst (Var "$recvVal"))
  (Let "lerr" (App (Val (GoInstruction (GoAlloc go.error))) (App (Val (GoInstruction (GoZeroVal go.error))) (Val #())))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (Val doExecute)
  (Let "$a0" (Val #(go!"listener failed"))
  (Let "$a1" (Let "$sl0" (Let "$a0" (App (Val (GoInstruction (GoLoad go.error))) (Var "lerr"))
  (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.go_uber_org.zap.Error []))) (Val #())) (Var "$a0")))
  (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.go_uber_org.zap.Field.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.go_uber_org.zap.Field.ty (Var "$sl0")))])))
  (App (App (App (Val (GoInstruction (MethodResolve (go.GoType.PointerType _root_.Perennial.go_uber_org.zap.Logger.ty) go!"Fatal"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType _root_.Perennial.go_uber_org.zap.Logger.ty)))) (Val #lg))) (Var "$a0")) (Var "$a1")))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.error))) (Pair (Var "lerr") (Var "$r0"))))))))),
  (CommClause (RecvCase (go.GoType.StructType []) (Var "$ch1")) (Lam "$recvVal"
  (App (Val doExecute)
  (Val #()))))])))))))
  (App (Val doExecute)
  (Let "$a0" (App (Val (GoInstruction (GoLoad (go.GoType.PointerType _root_.Perennial.go_uber_org.zap.Logger.ty)))) (Val #lg))
  (App (App (Val (GoInstruction (FuncResolve notifySystemd []))) (Val #())) (Var "$a0")))))))
  (App (Val doExecute)
  (Let "$a0" (App (Val (GoInstruction (GoLoad (go.GoType.PointerType _root_.Perennial.go_uber_org.zap.Logger.ty)))) (Val #lg))
  (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.go_etcd_io.etcd.pkg.v3.osutil.HandleInterrupts []))) (Val #())) (Var "$a0")))))))
  (If (App (Val (GoInstruction (Convert go.untypedBool go.bool))) (App (Val (GoInstruction (GoUnOp GoNot go.bool))) (App (Val (GoInstruction (GoOp GoEquals go.error))) (Pair (App (Val (GoInstruction (GoLoad go.error))) (Val #err)) (App (Val (GoInstruction (Convert go.untypedNil go.error))) (Val UntypedNil))))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (Val doExecute)
  (Let "$a0" (Val #(go!"discovery failed"))
  (Let "$a1" (Let "$sl0" (Let "$a0" (App (Val (GoInstruction (GoLoad go.error))) (Val #err))
  (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.go_uber_org.zap.Error []))) (Val #())) (Var "$a0")))
  (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.go_uber_org.zap.Field.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.go_uber_org.zap.Field.ty (Var "$sl0")))])))
  (App (App (App (Val (GoInstruction (MethodResolve (go.GoType.PointerType _root_.Perennial.go_uber_org.zap.Logger.ty) go!"Fatal"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType _root_.Perennial.go_uber_org.zap.Logger.ty)))) (Val #lg))) (Var "$a0")) (Var "$a1")))))))
  (If (If (Let "$a0" (App (App (Val (GoInstruction (MethodResolve go.error go!"Error"))) (App (Val (GoInstruction (GoLoad go.error))) (Val #err))) (Val #()))
  (Let "$a1" (Val #(go!"include"))
  (App (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.strings.Contains []))) (Val #())) (Var "$a0")) (Var "$a1")))) (Let "$a0" (App (App (Val (GoInstruction (MethodResolve go.error go!"Error"))) (App (Val (GoInstruction (GoLoad go.error))) (Val #err))) (Val #()))
  (Let "$a1" (Val #(go!"--initial-cluster"))
  (App (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.strings.Contains []))) (Val #())) (Var "$a0")) (Var "$a1")))) (Val #false))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (Val doExecute)
  (Let "$a0" (Val #(W64 1))
  (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.os.Exit []))) (Val #())) (Var "$a0"))))))
  (If (App (Val (GoInstruction (Convert go.untypedBool go.bool))) (If (App (Val (GoInstruction (GoOp GoEquals go.string))) (Pair (App (Val (GoInstruction (GoLoad go.string))) (App (Val (GoInstruction (StructFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config.ty go!"InitialCluster"))) (App (Val (GoInstruction (StructFieldRef config.ty go!"ec"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType config.ty)))) (Val #cfg))))) (Let "$a0" (App (Val (GoInstruction (GoLoad go.string))) (App (Val (GoInstruction (StructFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config.ty go!"Name"))) (App (Val (GoInstruction (StructFieldRef config.ty go!"ec"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType config.ty)))) (Val #cfg)))))
  (App (App (Val (GoInstruction (MethodResolve (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config.ty) go!"InitialClusterFromName"))) (App (Val (GoInstruction (StructFieldRef config.ty go!"ec"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType config.ty)))) (Val #cfg)))) (Var "$a0"))))) (App (Val (GoInstruction (GoOp GoEquals go.int))) (Pair (Let "$a0" (App (Val (GoInstruction (GoLoad (go.GoType.SliceType go.string)))) (App (Val (GoInstruction (StructFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.ConfigSpec.ty go!"Endpoints"))) (App (Val (GoInstruction (StructFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.DiscoveryConfig.ty go!"ConfigSpec"))) (App (Val (GoInstruction (StructFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config.ty go!"DiscoveryCfg"))) (App (Val (GoInstruction (StructFieldRef config.ty go!"ec"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType config.ty)))) (Val #cfg)))))))
  (App (App (Val (GoInstruction (FuncResolve go.len [(go.GoType.SliceType go.string)]))) (Val #())) (Var "$a0"))) (Val #(W64 0)))) (Val #false)))
  (App (Val doExecute)
  (Let "$a0" (Val #(go!"V3 discovery settings (i.e., --discovery-token, --discovery-endpoints) are not set"))
  (Let "$a1" (Val #slice.nil)
  (App (App (App (Val (GoInstruction (MethodResolve (go.GoType.PointerType _root_.Perennial.go_uber_org.zap.Logger.ty) go!"Warn"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType _root_.Perennial.go_uber_org.zap.Logger.ty)))) (Val #lg))) (Var "$a0")) (Var "$a1")))))
  (App (Val doExecute)
  (Val #()))))))
  (If (App (Val (GoInstruction (Convert go.untypedBool go.bool))) (App (Val (GoInstruction (GoOp GoEquals go.string))) (Pair (App (App (Val (GoInstruction (MethodResolve _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.types.URLs.ty go!"String"))) (App (Val (GoInstruction (GoLoad (go.GoType.SliceType _root_.Perennial.net.url.URL.ty)))) (App (Val (GoInstruction (StructFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config.ty go!"AdvertisePeerUrls"))) (App (Val (GoInstruction (StructFieldRef config.ty go!"ec"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType config.ty)))) (Val #cfg)))))) (Val #())) (App (Val (GoInstruction (GoLoad go.string))) (App (Val (GoInstruction (GlobalVarAddr _root_.Perennial.go_etcd_io.etcd.server.v3.embed.DefaultInitialAdvertisePeerURLs))) (Val #()))))))
  (App (Val doExecute)
  (Let "$a0" (Val #(go!"forgot to set --initial-advertise-peer-urls?"))
  (Let "$a1" (Val #slice.nil)
  (App (App (App (Val (GoInstruction (MethodResolve (go.GoType.PointerType _root_.Perennial.go_uber_org.zap.Logger.ty) go!"Warn"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType _root_.Perennial.go_uber_org.zap.Logger.ty)))) (Val #lg))) (Var "$a0")) (Var "$a1")))))
  (App (Val doExecute)
  (Val #()))))))
  (If (App (Val (GoInstruction (Convert go.untypedBool go.bool))) (App (Val (GoInstruction (GoOp GoEquals go.string))) (Pair (App (Val (GoInstruction (GoLoad go.string))) (App (Val (GoInstruction (StructFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config.ty go!"InitialCluster"))) (App (Val (GoInstruction (StructFieldRef config.ty go!"ec"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType config.ty)))) (Val #cfg))))) (Let "$a0" (App (Val (GoInstruction (GoLoad go.string))) (App (Val (GoInstruction (StructFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config.ty go!"Name"))) (App (Val (GoInstruction (StructFieldRef config.ty go!"ec"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType config.ty)))) (Val #cfg)))))
  (App (App (Val (GoInstruction (MethodResolve (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config.ty) go!"InitialClusterFromName"))) (App (Val (GoInstruction (StructFieldRef config.ty go!"ec"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType config.ty)))) (Val #cfg)))) (Var "$a0"))))))
  (App (Val doExecute)
  (Let "$a0" (Val #(go!"forgot to set --initial-cluster?"))
  (Let "$a1" (Val #slice.nil)
  (App (App (App (Val (GoInstruction (MethodResolve (go.GoType.PointerType _root_.Perennial.go_uber_org.zap.Logger.ty) go!"Warn"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType _root_.Perennial.go_uber_org.zap.Logger.ty)))) (Val #lg))) (Var "$a0")) (Var "$a1")))))
  (App (Val doExecute)
  (Val #()))))))
  (App (Val doExecute)
  (Let "$a0" (Val #(go!"failed to start"))
  (Let "$a1" (Let "$sl0" (Let "$a0" (App (Val (GoInstruction (GoLoad go.error))) (Val #err))
  (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.go_uber_org.zap.Error []))) (Val #())) (Var "$a0")))
  (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.go_uber_org.zap.Field.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.go_uber_org.zap.Field.ty (Var "$sl0")))])))
  (App (App (App (Val (GoInstruction (MethodResolve (go.GoType.PointerType _root_.Perennial.go_uber_org.zap.Logger.ty) go!"Warn"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType _root_.Perennial.go_uber_org.zap.Logger.ty)))) (Val #lg))) (Var "$a0")) (Var "$a1"))))))
  (App (Val doExecute)
  (Val #()))))))
  (Let "__p" (Let "$a0" (App (Val (GoInstruction (GoLoad go.error))) (Val #err))
  (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.errors.AsType [(go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.errors.DiscoveryError.ty)]))) (Val #())) (Var "$a0")))
  (Let "$ret0" (Fst (Var "__p"))
  (Let "$ret1" (Snd (Var "__p"))
  (Let "$r0" (Var "$ret0")
  (Let "$r1" (Var "$ret1")
  (Let "ok" (App (Val (GoInstruction (GoAlloc go.bool))) (App (Val (GoInstruction (GoZeroVal go.bool))) (Val #())))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (If (App (Val (GoInstruction (GoLoad go.bool))) (Var "ok"))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (Val doExecute)
  (Let "$a0" (Val #(W64 1))
  (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.os.Exit []))) (Val #())) (Var "$a0"))))))
  (App (Val doExecute)
  (Let "$a0" (Val #(go!"do not reuse discovery token; generate a new one to bootstrap a cluster"))
  (Let "$a1" (Val #slice.nil)
  (App (App (App (Val (GoInstruction (MethodResolve (go.GoType.PointerType _root_.Perennial.go_uber_org.zap.Logger.ty) go!"Warn"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType _root_.Perennial.go_uber_org.zap.Logger.ty)))) (Val #lg))) (Var "$a0")) (Var "$a1"))))))))
  (App (Val doExecute)
  (Let "$a0" (Val #(go!"failed to bootstrap; discovery token was already used"))
  (Let "$a1" (Let "$sl0" (Let "$a0" (Val #(go!"discovery-token"))
  (Let "$a1" (App (Val (GoInstruction (GoLoad go.string))) (App (Val (GoInstruction (StructFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.DiscoveryConfig.ty go!"Token"))) (App (Val (GoInstruction (StructFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config.ty go!"DiscoveryCfg"))) (App (Val (GoInstruction (StructFieldRef config.ty go!"ec"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType config.ty)))) (Val #cfg))))))
  (App (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.go_uber_org.zap.String []))) (Val #())) (Var "$a0")) (Var "$a1"))))
  (Let "$sl1" (Let "$a0" (Val #(go!"discovery-endpoints"))
  (Let "$a1" (App (Val (GoInstruction (GoLoad (go.GoType.SliceType go.string)))) (App (Val (GoInstruction (StructFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.ConfigSpec.ty go!"Endpoints"))) (App (Val (GoInstruction (StructFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.DiscoveryConfig.ty go!"ConfigSpec"))) (App (Val (GoInstruction (StructFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config.ty go!"DiscoveryCfg"))) (App (Val (GoInstruction (StructFieldRef config.ty go!"ec"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType config.ty)))) (Val #cfg)))))))
  (App (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.go_uber_org.zap.Strings []))) (Val #())) (Var "$a0")) (Var "$a1"))))
  (Let "$sl2" (Let "$a0" (App (Val (GoInstruction (GoLoad go.error))) (Val #err))
  (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.go_uber_org.zap.Error []))) (Val #())) (Var "$a0")))
  (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.go_uber_org.zap.Field.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.go_uber_org.zap.Field.ty (Var "$sl0"))), (KeyedElement none (ElementExpression _root_.Perennial.go_uber_org.zap.Field.ty (Var "$sl1"))), (KeyedElement none (ElementExpression _root_.Perennial.go_uber_org.zap.Field.ty (Var "$sl2")))])))))
  (App (App (App (Val (GoInstruction (MethodResolve (go.GoType.PointerType _root_.Perennial.go_uber_org.zap.Logger.ty) go!"Warn"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType _root_.Perennial.go_uber_org.zap.Logger.ty)))) (Val #lg))) (Var "$a0")) (Var "$a1"))))))
  (App (Val doExecute)
  (Val #())))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.bool))) (Pair (Var "ok") (Var "$r1")))))))
  (App (Val doExecute)
  (Var "$r0"))))))))))
  (App (Val doExecute)
  (Val #()))))

end after

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The statements after `startEtcd` never return** (they end in `osutil.Exit`, `os.Exit` or `Fatal`), from what `startEtcd` returned. -/
abbrev etcdmain.afterStart.law (Q : Loc → Loc → Loc → GoInterface → IProp GF) : Prop :=
  ∀ (cfgP lgP errP stoppedP errcP p lg stopped errc : Loc) (err : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain ∗ zapLoggerOk lg ∗ cfgP ↦ p ∗ lgP ↦ lg ∗ errP ↦ err ∗ stoppedP ↦ stopped ∗ errcP ↦ errc ∗
      Q (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p) stopped errc err }}
    (etcdmain.afterStart cfgP lgP errP stoppedP errcP)
  {{ (v : val), RET v; False }}

end laws

end EtcdGrove
end Perennial
