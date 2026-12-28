/-
**The parts of an `embed.Etcd` that `StartEtcd` joins** (`server/embed/etcd.go`, `serve.go`; p2-su-start, 2026-12-25; Lean-first, no Rocq counterpart):
what the listeners, the serving contexts and the new `Etcd` are between the pieces of `StartEtcd`, and the rules of three of the pieces (proved: `servePeers.wp_linked`, `serveClients.wp_linked`).

* `isCfgRefs c us` (persistent): what the configuration `c` refers to, once nothing writes it any more: the URL lists `us`, the maps, the records.
* `ownPeerListener`, `ownPeerListeners`: a `peerListener`, not served yet (`configurePeerListeners`'s, for `servePeers`).
* `ownServeCtx`: a serving context, not served yet (`configureClientListeners`'s, for `serveClients`); `isClosedCtx`: one that is never to be served,
  after `sctx.close()`.
* `ownEtcdEarly`: the new `Etcd` at a failure before its server runs: what its `Close` needs.
* The rules `….law`: `configurePeerListeners`, `servePeers`, `serveClients`. The predicates that two of them share are parameters:
  `Lp` what a peer listener gives, `Lc` a client listener, `U`, `V`, `W` what is had of the started server before, between and after the two.
-/
module

public import Code.go_etcd_io.etcd.server.v3.embed
public import Proof.go_etcd_io.etcd.server.v3.embed.Goroutines
public import Proof.go_etcd_io.etcd.server.v3.embed.Defs
public import Proof.go_etcd_io.etcd.server.v3.features.Defs
public import Proof.go_etcd_io.etcd.pkg.v3.flags.Defs
public import Proof.net.ListenerOk
public import Proof.runtime.StartCell
public import Spec.errors.ErrReadable
public import Perennial.Proof.context.Base
public import Proof.go_etcd_io.etcd.server.v3.embed.PkgInit
public import Spec.go_etcd_io.etcd.client.pkg.v3.tlsutil.GetTLSVersion

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (Config Etcd peerListener serveCtx)

/-- The URL lists of a configuration. -/
structure embed.CfgURLs [GooseExts] where
  listenPeer : List _root_.Perennial.net.url.URL
  listenClient : List _root_.Perennial.net.url.URL
  listenMetrics : List _root_.Perennial.net.url.URL
  advertisePeer : List _root_.Perennial.net.url.URL
  advertiseClient : List _root_.Perennial.net.url.URL

/-- **Every URL is plain** (`http.urlRootPlain`): what `url.URL.String`, which the configuration's methods call, is proved for. -/
structure embed.CfgURLs.plain [GooseExts] (us : embed.CfgURLs) : Prop where
  listenPeer : ∀ u ∈ us.listenPeer, http.urlRootPlain u
  listenClient : ∀ u ∈ us.listenClient, http.urlRootPlain u
  listenMetrics : ∀ u ∈ us.listenMetrics, http.urlRootPlain u
  advertisePeer : ∀ u ∈ us.advertisePeer, http.urlRootPlain u
  advertiseClient : ∀ u ∈ us.advertiseClient, http.urlRootPlain u

/-- The configuration after `updateMinMaxVersions` on the peers' TLS record, and on the clients'. -/
def embed.peerVersions [GooseExts] (c : Config) (vn vx : w16) : Config :=
  { c with PeerTLSInfo' := { c.PeerTLSInfo' with MinVersion' := vn, MaxVersion' := vx } }
@[inherit_doc embed.peerVersions]
def embed.clientVersions [GooseExts] (c : Config) (vn vx : w16) : Config :=
  { c with ClientTLSInfo' := { c.ClientTLSInfo' with MinVersion' := vn, MaxVersion' := vx } }

/-- **What `configureClientListeners` needs of the configuration's fields**: no TLS, no socket option, no address for HTTP only, no handler of a
program's own, no debugging handler. -/
structure embed.plainClient [GooseExts] (c : Config) : Prop where
  noCiphers : c.CipherSuites'.len = W64 0
  noAutoTLS : c.ClientAutoTLS' = false
  noSocketOpts : c.SocketOpts'.ReusePort' = false ∧ c.SocketOpts'.ReuseAddress' = false
  noHttpOnly : c.ListenClientHttpUrls'.len = W64 0
  noHandlers : c.UserHandlers' = map.nil ∧ c.ServiceRegister' = zeroValDef
  noDebug : c.EnablePprof' = false ∧ c.LogLevel' ≠ go!"debug"

/-- **What `serveClients` needs of the configuration's fields**: no certificate for clients, no gRPC gateway, no `grpc.ServerOption` of a program's own,
and the flags' defaults for keepalive (other values give `grpc.KeepaliveParams` other parameters, `embed.clientOptOk`). -/
structure embed.clientsCfgOk [GooseExts] (c : Config) : Prop where
  noTLS : c.ClientTLSInfo'.CertFile' = go!"" ∧ c.ClientTLSInfo'.KeyFile' = go!""
  noGateway : c.EnableGRPCGateway' = false
  noOptions : c.GRPCAdditionalServerOptions' = slice.nil
  keepalive : c.GRPCKeepAliveMinTime' = W64 5000000000 ∧ c.GRPCKeepAliveInterval' = W64 7200000000000 ∧ c.GRPCKeepAliveTimeout' = W64 20000000000

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- See the file header. -/
def embed.isCfgRefs (c : Config) (us : embed.CfgURLs) : IProp GF :=
  iprop("%Rplain" ∷ ⌜us.plain⌝ ∗ "#RlistenPeer" ∷ c.ListenPeerUrls' ↦*□ us.listenPeer ∗ "#RlistenClient" ∷ c.ListenClientUrls' ↦*□ us.listenClient ∗
    "#RlistenMetrics" ∷ c.ListenMetricsUrls' ↦*□ us.listenMetrics ∗ "#RadvertisePeer" ∷ c.AdvertisePeerUrls' ↦*□ us.advertisePeer ∗
    "#RadvertiseClient" ∷ c.AdvertiseClientUrls' ↦*□ us.advertiseClient ∗
    "#Rendpoints" ∷ c.DiscoveryCfg'.ConfigSpec'.Endpoints' ↦*□ ([] : List GoString) ∗
    "#Rcors" ∷ (∃ M : GMap GoString Unit, c.CORS' ↦$□ M ∗ ⌜GMap.size M ≤ 2 ^ 62⌝) ∗
    "#Rhosts" ∷ (∃ M : GMap GoString Unit, c.HostWhitelist' ↦$□ M ∗ ⌜GMap.size M ≤ 2 ^ 62⌝) ∗
    "#Rsecure" ∷ (∃ s : go_etcd_io.etcd.client.v3.SecureConfig, c.DiscoveryCfg'.ConfigSpec'.Secure' ↦□ s) ∗
    "#Rauth" ∷ ∃ a : go_etcd_io.etcd.client.v3.AuthConfig, c.DiscoveryCfg'.ConfigSpec'.Auth' ↦□ a)

instance embed.isCfgRefs_persistent (c : Config) (us : embed.CfgURLs) : Persistent (embed.isCfgRefs (GF := GF) (hG := hG) c us) := by
  unfold embed.isCfgRefs; infer_instance

/-- The TLS records' versions are not among them. -/
theorem embed.isCfgRefs_versions (c : Config) (us : embed.CfgURLs) (a b x y : w16) :
    embed.isCfgRefs (GF := GF) (hG := hG) (embed.clientVersions (embed.peerVersions c a b) x y) us = embed.isCfgRefs c us := rfl

theorem embed.isCfgRefs_peerVersions (c : Config) (us : embed.CfgURLs) (a b : w16) :
    embed.isCfgRefs (GF := GF) (hG := hG) (embed.peerVersions c a b) us = embed.isCfgRefs c us := rfl

/-! ### The peer listeners -/

/-- `f` is a peer listener's `close`: it may be called at any time, any number of times. -/
def embed.closeFnOk (f : GoFunc) : IProp GF :=
  iprop(□ ∀ ctx : GoInterface, {{ (True : IProp GF) }} (App (Val #f) (Val #ctx)) {{ (err : GoInterface), RET #err; True }})

instance embed.closeFnOk_persistent (f : GoFunc) : Persistent (embed.closeFnOk (GF := GF) (hG := hG) f) := by
  unfold embed.closeFnOk; infer_instance

/-- **A `peerListener` that listens and is not served**: `servePeers` sets its `serve` and `close`. -/
def embed.ownPeerListener (Lp : GoInterface → IProp GF) (p : Loc) : IProp GF :=
  iprop(∃ (l : GoInterface) (cl : GoFunc),
    "#Pl" ∷ (structFieldRef peerListener go!"Listener" p) ↦□ l ∗ "Pserve" ∷ (structFieldRef peerListener go!"serve" p) ↦ (zeroValDef : GoFunc) ∗
    "Pclose" ∷ (structFieldRef peerListener go!"close" p) ↦ cl ∗ "PL" ∷ Lp l ∗ "#Pc" ∷ lisClosable l ∗ "#Pf" ∷ embed.closeFnOk cl)

/-- **The peer listeners**, `n` of them; a nil slice has none. Nothing writes the slice any more: each `close` reads its listener there. -/
def embed.ownPeerListeners (Lp : GoInterface → IProp GF) (n : Nat) (peers : GoSlice) : IProp GF :=
  iprop(∃ ps : List Loc, "#Hps" ∷ peers ↦*□ ps ∗ "%Hn" ∷ ⌜ps.length = n⌝ ∗ "Hls" ∷ [∗list] p ∈ ps, embed.ownPeerListener Lp p)

/-- No listener. -/
theorem embed.ownPeerListeners_nil (Lp : GoInterface → IProp GF) : ⊢ embed.ownPeerListeners (GF := GF) (hG := hG) Lp 0 slice.nil := by
  unfold embed.ownPeerListeners
  simp only [named]
  iexists []
  isplitl []
  · iapply ownSlice_nil
  isplitl []
  · ipureintro; rfl
  iapply BigSepL.bigSepL_nil.2
  iempintro

/-! ### The serving contexts -/

/-- `f` is a context's cancel function: any number of calls. -/
def embed.cancelOk (f : GoFunc) : IProp GF :=
  iprop(□ ∀ Φ : val → IProp GF, ▷ Φ #() -∗ WP (App (Val #f) (Val #())) {{ Φ }})

instance embed.cancelOk_persistent (f : GoFunc) : Persistent (embed.cancelOk (GF := GF) (hG := hG) f) := by
  unfold embed.cancelOk; infer_instance

/-- **What `newServeCtx(lg)` makes, at any listener and address set since**: the fields that stay, the context that the gateway's connections live
in, and `serversC`, empty and with room for two. -/
def embed.isServeCtxBase (lg : Loc) (sc : Loc) (ch : GoChan) (γ : ChanNames) : IProp GF :=
  iprop("#Slg" ∷ (structFieldRef serveCtx go!"lg" sc) ↦□ lg ∗ "#Slgok" ∷ zapLoggerOk lg ∗
    "#Sctx" ∷ (∃ (ctx : GoInterfaceOk) (γx : context.ContextNames), (structFieldRef serveCtx go!"ctx" sc) ↦□ (GoInterface.ok ctx) ∗
      context.isContext ctx { Values := ∅, Deadline := none, Done_gn := γx, PDone := iprop(True) }) ∗
    "#Scancel" ∷ (∃ cancel : GoFunc, (structFieldRef serveCtx go!"cancel" sc) ↦□ cancel ∗ embed.cancelOk cancel) ∗
    "#Sch" ∷ (structFieldRef serveCtx go!"serversC" sc) ↦□ ch ∗ "#Schan" ∷ isChan ch γ Loc ∗ "%Scap" ∷ ⌜γ.chanCap = W64 2⌝)

instance embed.isServeCtxBase_persistent (lg sc : Loc) (ch : GoChan) (γ : ChanNames) :
    Persistent (embed.isServeCtxBase (GF := GF) (hG := hG) lg sc ch γ) := by
  unfold embed.isServeCtxBase; infer_instance

/-- **A serving context for the URL `u`** (`http`), listening and not served: what `serve` starts from. -/
def embed.ownServeCtx (Lc : GoInterface → IProp GF) (lg : Loc) (u : _root_.Perennial.net.url.URL) (sc : Loc) : IProp GF :=
  iprop(∃ (l : GoInterface) (ch : GoChan) (γ : ChanNames) (mh : Loc),
    "#Sbase" ∷ embed.isServeCtxBase lg sc ch γ ∗ "Sown" ∷ ownChan γ Loc (.Buffered []) ∗
    "#Sl" ∷ (structFieldRef serveCtx go!"l" sc) ↦□ l ∗ "SL" ∷ Lc l ∗ "#Sclosable" ∷ lisClosable l ∗
    "#Sscheme" ∷ (structFieldRef serveCtx go!"scheme" sc) ↦□ u.Scheme' ∗ "#Saddr" ∷ (structFieldRef serveCtx go!"addr" sc) ↦□ u.Host' ∗
    "#Snetwork" ∷ (structFieldRef serveCtx go!"network" sc) ↦□ (go!"tcp" : GoString) ∗
    "#Ssecure" ∷ (structFieldRef serveCtx go!"secure" sc) ↦□ false ∗ "#Sinsecure" ∷ (structFieldRef serveCtx go!"insecure" sc) ↦□ true ∗
    "#ShttpOnly" ∷ (structFieldRef serveCtx go!"httpOnly" sc) ↦□ false ∗
    "#Suser" ∷ (structFieldRef serveCtx go!"userHandlers" sc) ↦□ mh ∗ "#Smh" ∷ mh ↦$□ (∅ : GMap GoString GoInterface) ∗
    "#Sreg" ∷ (structFieldRef serveCtx go!"serviceRegister" sc) ↦□ (zeroValDef : GoFunc) ∗
    "Sonce" ∷ (structFieldRef serveCtx go!"closeOnce" sc) ↦ (zeroValDef : _root_.Perennial.sync.Once) ∗
    "Swg" ∷ (structFieldRef serveCtx go!"wg" sc) ↦ (zeroValDef : _root_.Perennial.sync.WaitGroup))

/-- Its listener. -/
theorem embed.ownServeCtx_lis (Lc : GoInterface → IProp GF) (lg : Loc) (u : _root_.Perennial.net.url.URL) (sc : Loc) :
    embed.ownServeCtx (GF := GF) (hG := hG) Lc lg u sc ⊢
      embed.ownServeCtx Lc lg u sc ∗ ∃ l : GoInterface, (structFieldRef serveCtx go!"l" sc) ↦□ l ∗ lisClosable l := by
  unfold embed.ownServeCtx
  simp only [named]
  iintro ⟨%l, %ch, %γ, %mh, #Hb, Ho, #Hl, HL, #Hc, Hrest⟩
  isplitl [Ho HL Hrest]
  · iexists l, ch, γ, mh
    iframe Hb Ho Hl HL Hc Hrest
  iexists l
  iframe Hl Hc

/-- `serversC` is closed and empty, for good. -/
def embed.isNoServers (γ : ChanNames) : IProp GF := inv (nroot.@"embed.serversC") (ownChan γ Loc (.Closed []))

instance embed.isNoServers_persistent (γ : ChanNames) : Persistent (embed.isNoServers (GF := GF) (hG := hG) γ) := by
  unfold embed.isNoServers; infer_instance

/-- **A serving context after `sctx.close()`**, that nothing served (persistent): a range over `serversC` ends at once. -/
def embed.isClosedCtx (sc : Loc) : IProp GF :=
  iprop(∃ (lg : Loc) (ch : GoChan) (γ : ChanNames), embed.isServeCtxBase lg sc ch γ ∗ embed.isNoServers γ)

instance embed.isClosedCtx_persistent (sc : Loc) : Persistent (embed.isClosedCtx (GF := GF) (hG := hG) sc) := by
  unfold embed.isClosedCtx; infer_instance

/-- **The map `sctxs`** (keyed by the address): of the one client URL `u`, each value with `A`; or nil (`configureClientListeners` failed). -/
def embed.ownSctxs (A : Loc → IProp GF) (u : _root_.Perennial.net.url.URL) (sctxs : Loc) : IProp GF :=
  iprop(⌜sctxs = map.nil⌝ ∨ ∃ sc : Loc, sctxs ↦$ ({[u.Host' := sc]} : GMap GoString Loc) ∗ A sc)

/-! ### The new `Etcd` -/

/-- **The new `Etcd` at `e` when `StartEtcd` fails before its server runs**: no server and no error channel, the listeners that opened, and the
serving context, with `A` (not served, and once closed). -/
def embed.ownEtcdEarly (Lp : GoInterface → IProp GF) (A : Loc → IProp GF) (e : Loc) (c : Config) (us : embed.CfgURLs) (u : _root_.Perennial.net.url.URL) : IProp GF :=
  iprop("Ecfg" ∷ (structFieldRef Etcd go!"cfg" e) ↦ c ∗ "#Erefs" ∷ embed.isCfgRefs c us ∗ "#Elg" ∷ zapLoggerOk c.logger' ∗
    "Emu" ∷ embed.loggerSlot c.loggerMu' ∗
    "Eonce" ∷ (structFieldRef Etcd go!"closeOnce" e) ↦ (zeroValDef : _root_.Perennial.sync.Once) ∗
    "Estop" ∷ (∃ (stopc : Loc) (γ : ChanNames), (structFieldRef Etcd go!"stopc" e) ↦ stopc ∗ ownBroadcastChan stopc γ iprop(True) .Pending) ∗
    "Eserver" ∷ (structFieldRef Etcd go!"Server" e) ↦ null ∗ "Eerrc" ∷ (structFieldRef Etcd go!"errc" e) ↦ null ∗
    "Emetrics" ∷ (structFieldRef Etcd go!"metricsListeners" e) ↦ slice.nil ∗
    "Etracing" ∷ (structFieldRef Etcd go!"tracingExporterShutdown" e) ↦ (zeroValDef : GoFunc) ∗
    "Epeers" ∷ (∃ (n : Nat) (peers : GoSlice), (structFieldRef Etcd go!"Peers" e) ↦ peers ∗ embed.ownPeerListeners Lp n peers) ∗
    "Eclients" ∷ (∃ (clients : GoSlice) (ls : List GoInterface), (structFieldRef Etcd go!"Clients" e) ↦ clients ∗ clients ↦* ls ∗
      [∗list] l ∈ ls, lisClosable l) ∗
    "Esctxs" ∷ ∃ sctxs : Loc, (structFieldRef Etcd go!"sctxs" e) ↦ sctxs ∗ embed.ownSctxs A u sctxs)

/-! ### The rules -/

/-- **`configurePeerListeners(cfg)`** (P3), with no TLS and no socket option: it sets the peers' TLS versions and listens at each URL (`Ap`: the right
to, and the protocols of the addresses), or returns an error that can be read (`errReadable`). It reads `rafthttp.ConnReadTimeout` and
`ConnWriteTimeout`, which a program may set at its start: the start is over (`startOver`). At an error the listeners that opened before stay open and
nobody has them (`issues/etcd-embed-peer-listener-leak.md`). -/
abbrev embed.configurePeerListeners.law (Ap : List _root_.Perennial.net.url.URL → IProp GF) (Lp : GoInterface → IProp GF) : Prop :=
  ∀ (p : Loc) (c : Config) (vn vx : w16) (lus : List _root_.Perennial.net.url.URL),
  tlsutil.versionOf c.TlsMinVersion' = some vn → tlsutil.versionOf c.TlsMaxVersion' = some vx → c.CipherSuites'.len = W64 0 →
  c.PeerAutoTLS' = false → c.PeerTLSInfo'.CertFile' = go!"" ∧ c.PeerTLSInfo'.KeyFile' = go!"" → c.SocketOpts'.ReusePort' = false ∧ c.SocketOpts'.ReuseAddress' = false →
  (∀ u ∈ lus, embed.bindURLOk u) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ∗ startOver ∗ p ↦ c ∗ zapLoggerOk c.logger' ∗
      c.ListenPeerUrls' ↦*□ lus ∗ Ap lus }}
    (App (Val (@! go_etcd_io.etcd.server.v3.embed.configurePeerListeners)) (Val #p))
  {{ (peers : GoSlice) (err : GoInterface), RET (PairV #peers #err); p ↦ embed.peerVersions c vn vx ∗
      ((⌜err = GoInterface.nil⌝ ∗ embed.ownPeerListeners Lp lus.length peers) ∨ (⌜peers = slice.nil⌝ ∗ errReadable err)) }}

/-- **`configureClientListeners(cfg)`** (P4): its spec is `embed.configureClientListeners.spec`, at this shape. -/
abbrev embed.configureClientListeners.law (Ac : _root_.Perennial.net.url.URL → IProp GF) (Lc : GoInterface → IProp GF) : Prop :=
  ∀ (p : Loc) (c : Config) (vn vx : w16) (u : _root_.Perennial.net.url.URL),
  tlsutil.versionOf c.TlsMinVersion' = some vn → tlsutil.versionOf c.TlsMaxVersion' = some vx → embed.plainClient c → embed.bindURLOk u →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ∗ p ↦ c ∗ zapLoggerOk c.logger' ∗ c.ListenClientUrls' ↦*□ [u] ∗ Ac u }}
    (App (Val (@! go_etcd_io.etcd.server.v3.embed.configureClientListeners)) (Val #p))
  {{ (sctxs : Loc) (err : GoInterface), RET (PairV #sctxs #err); p ↦ embed.clientVersions c vn vx ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ sc : Loc, sctxs ↦$ ({[u.Host' := sc]} : GMap GoString Loc) ∗ embed.ownServeCtx Lc c.logger' u sc) ∨
        (⌜sctxs = map.nil⌝ ∗ errReadable err)) }}

/-- **What `servePeers` and `serveClients` read of the running `Etcd` at `e`** (persistent): `etcdShared`, its configuration's lists and its server. -/
def embed.etcdRunning (e : Loc) (c : Config) (us : embed.CfgURLs) (γ : embed.EtcdNames) (srv : Loc) : IProp GF :=
  iprop("#Hshared" ∷ embed.etcdShared e c γ ∗ "#Hrefs" ∷ embed.isCfgRefs c us ∗ "#Hsrv" ∷ (structFieldRef Etcd go!"Server" e) ↦□ srv)

instance embed.etcdRunning_persistent (e : Loc) (c : Config) (us : embed.CfgURLs) (γ : embed.EtcdNames) (srv : Loc) :
    Persistent (embed.etcdRunning (GF := GF) (hG := hG) e c us γ srv) := by
  unfold embed.etcdRunning; infer_instance

/-- **`e.servePeers()`** (P8): from the started server (`U`) and its peer listener, the peer handler is served there and the listener's handler runs.
One listener: the started server has the request resources of one `http.Server.Serve` (`http.httpProcSlots`). The post does not speak of the listener's
new `close` function, which calls `http.Server.Shutdown`: that has no spec, and the contract of `Serve` excludes the call. A proof of `Shutdown`, or of
`Etcd.Close` on a server that serves its peers, needs a row for it here. Proved: `embed.Etcd.servePeers.wp_linked` (`etcdmain/StartEtcdLinked.lean`). -/
abbrev embed.Etcd.servePeers.law (Lp : GoInterface → IProp GF) (U V : Loc → IProp GF) : Prop :=
  ∀ (e : Loc) (c : Config) (us : embed.CfgURLs) (γ : embed.EtcdNames) (srv : Loc) (peers : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ∗ embed.etcdRunning e c us γ srv ∗ embed.ownHandlers e γ ∗
      (structFieldRef Etcd go!"Peers" e) ↦□ peers ∗ embed.ownPeerListeners Lp 1 peers ∗ U srv }}
    (App (Val (e @!! go.GoType.PointerType Etcd.ty @!! go!"servePeers")) (Val #()))
  {{ RET #(); embed.ownHandlers e γ ∗ V srv }}

/-- **`e.serveClients()`** (P9, P10 and P11): the client address is served, for a plain configuration (`clientsCfgOk`). Proved:
`embed.Etcd.serveClients.wp_linked` (`ServeClientsLinked.lean`), over the hypotheses that its header lists. -/
abbrev embed.Etcd.serveClients.law (Lc : GoInterface → IProp GF) (V W : Loc → IProp GF) : Prop :=
  ∀ (e : Loc) (c : Config) (us : embed.CfgURLs) (γ : embed.EtcdNames) (srv sctxs sc : Loc) (u : _root_.Perennial.net.url.URL),
  embed.clientsCfgOk c →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ∗ embed.etcdRunning e c us γ srv ∗ embed.ownHandlers e γ ∗
      (structFieldRef Etcd go!"sctxs" e) ↦□ sctxs ∗ sctxs ↦$□ ({[u.Host' := sc]} : GMap GoString Loc) ∗ embed.ownServeCtx Lc c.logger' u sc ∗ V srv }}
    (App (Val (e @!! go.GoType.PointerType Etcd.ty @!! go!"serveClients")) (Val #()))
  {{ RET #(); embed.ownHandlers e γ ∗ W srv }}

end defs

end EtcdGrove
end Perennial
