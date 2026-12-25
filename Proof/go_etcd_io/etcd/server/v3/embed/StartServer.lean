/-
**`StartEtcd`'s server** (`server/embed/etcd.go:167`, `:262-282`; p2-su-start, 2026-12-24; Lean-first, no Rocq counterpart): the vocabulary of the
two pieces of `StartEtcd` that read the member's directory and start its server, over any contracts of what they call. The contracts for a member of
the deployment are `NewServer`'s member-level law (`examples/etcd/dist/server/EmbedStartServer.lean`).

* `memberAsk lg dir A B`: `isMemberInitialized`'s two reads of the WAL directory, `wal.Exist(dir)` and, at a `true`, `wal.Unsaved(lg, dir)`: `A rb` is
  what the caller has at any answer (`rb` is `Exist`'s), `B` what it may take instead when the member is initialized.
* `newServerOk Er G rb cfg`: `NewServer(cfg)` for one that has the thread token at stake: no server and an error `Er` holds of, or a server with `G`,
  of which the initial corruption check may run first (`srvInitCheckOk`), always unless `Exist` answered `false`.
* `startServer`: `StartEtcd`'s statements from `NewServer` to `e.Server.Start()`, before its other statements `rest`; `startServer.law` is its rule.
-/
module

public import Code.go_etcd_io.etcd.server.v3.embed
public import Proof.go_etcd_io.etcd.server.v3.embed.Goroutines
public import Proof.go_etcd_io.etcd.server.v3.features.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCorruptMonitors

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std
open go_etcd_io.etcd.server.v3.etcdserver (EtcdServer)

section text
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]

open _root_.Perennial.go_etcd_io.etcd.server.v3.embed in
/-- **`StartEtcd`'s statements from `if e.Server, err = etcdserver.NewServer(srvcfg); err != nil` to `e.Server.Start()`**, then `rest`: a copy of the
translation's text (`StartEtcd.impl`) with the variables' addresses for the variables. The proof of `StartEtcd` fails if it differs from the
translation. -/
def embed.startServer (res0 res1 eP errP mi srvcfg : Loc) (rest : Expr) : Expr :=
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (App (App (Val (GoInstruction (FuncResolve go.make2 [(go.GoType.ChannelType go.ChanDir.sendrecv go.error)]))) (Val #())) (App (Val (GoInstruction (GoOp GoPlus go.int))) (Pair (App (Val (GoInstruction (GoOp GoPlus go.int))) (Pair (Let "$a0" (App (Val (GoInstruction (GoLoad (go.GoType.SliceType (go.GoType.PointerType peerListener.ty))))) (App (Val (GoInstruction (StructFieldRef Etcd.ty go!"Peers"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType Etcd.ty)))) (Val #eP))))
  (App (App (Val (GoInstruction (FuncResolve go.len [(go.GoType.SliceType (go.GoType.PointerType peerListener.ty))]))) (Val #())) (Var "$a0"))) (Let "$a0" (App (Val (GoInstruction (GoLoad (go.GoType.SliceType _root_.Perennial.net.Listener.ty)))) (App (Val (GoInstruction (StructFieldRef Etcd.ty go!"Clients"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType Etcd.ty)))) (Val #eP))))
  (App (App (Val (GoInstruction (FuncResolve go.len [(go.GoType.SliceType _root_.Perennial.net.Listener.ty)]))) (Val #())) (Var "$a0"))))) (App (Val (GoInstruction (GoOp GoMul go.int))) (Pair (Val #(W64 2)) (Let "$a0" (App (Val (GoInstruction (GoLoad (go.GoType.MapType go.string (go.GoType.PointerType serveCtx.ty))))) (App (Val (GoInstruction (StructFieldRef Etcd.ty go!"sctxs"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType Etcd.ty)))) (Val #eP))))
  (App (App (Val (GoInstruction (FuncResolve go.len [(go.GoType.MapType go.string (go.GoType.PointerType serveCtx.ty))]))) (Val #())) (Var "$a0"))))))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  rest))
  (App (Val doExecute)
  (App (App (Val (GoInstruction (MethodResolve (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty) go!"Start"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty)))) (App (Val (GoInstruction (StructFieldRef Etcd.ty go!"Server"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType Etcd.ty)))) (Val #eP))))) (Val #()))))))
  (If (If (App (Val (GoInstruction (GoLoad go.bool))) (Val #mi)) (Let "$a0" (Val #(go!"InitialCorruptCheck"))
  (App (App (Val (GoInstruction (MethodResolve _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureGate.ty go!"Enabled"))) (App (Val (GoInstruction (GoLoad _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureGate.ty))) (App (Val (GoInstruction (StructFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.config.ServerConfig.ty go!"ServerFeatureGate"))) (Val #srvcfg)))) (Var "$a0"))) (Val #false))
  (Let "$r0" (App (App (Val (GoInstruction (MethodResolve _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.CorruptionChecker.ty go!"InitialCheck"))) (App (App (Val (GoInstruction (MethodResolve (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty) go!"CorruptionChecker"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty)))) (App (Val (GoInstruction (StructFieldRef Etcd.ty go!"Server"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType Etcd.ty)))) (Val #eP))))) (Val #()))) (Val #()))
  (App (App (Val exceptionSeq) (Lam BAnon
  (If (App (Val (GoInstruction (Convert go.untypedBool go.bool))) (App (Val (GoInstruction (GoUnOp GoNot go.bool))) (App (Val (GoInstruction (GoOp GoEquals go.error))) (Pair (App (Val (GoInstruction (GoLoad go.error))) (Val #errP)) (App (Val (GoInstruction (Convert go.untypedNil go.error))) (Val UntypedNil))))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (App (Val (GoInstruction (Convert go.untypedNil (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty)))) (Val UntypedNil))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (App (Val (GoInstruction (GoLoad (go.GoType.PointerType Etcd.ty)))) (Val #eP))
  (Let "$r1" (App (Val (GoInstruction (GoLoad go.error))) (Val #errP))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (Val doReturn)
  (Val #()))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.error))) (Pair (Val #res1) (Var "$r1")))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore (go.GoType.PointerType Etcd.ty)))) (Pair (Val #res0) (Var "$r0")))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty)))) (Pair (App (Val (GoInstruction (StructFieldRef Etcd.ty go!"Server"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType Etcd.ty)))) (Val #eP))) (Var "$r0"))))))))
  (App (Val doExecute)
  (App (App (Val (GoInstruction (MethodResolve (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty) go!"Cleanup"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty)))) (App (Val (GoInstruction (StructFieldRef Etcd.ty go!"Server"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType Etcd.ty)))) (Val #eP))))) (Val #()))))))
  (App (Val doExecute)
  (Let "$a0" (Val #(go!"checkInitialHashKV failed"))
  (Let "$a1" (Let "$sl0" (Let "$a0" (App (Val (GoInstruction (GoLoad go.error))) (Val #errP))
  (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.go_uber_org.zap.Error []))) (Val #())) (Var "$a0")))
  (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.go_uber_org.zap.Field.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.go_uber_org.zap.Field.ty (Var "$sl0")))])))
  (App (App (App (Val (GoInstruction (MethodResolve (go.GoType.PointerType _root_.Perennial.go_uber_org.zap.Logger.ty) go!"Error"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType _root_.Perennial.go_uber_org.zap.Logger.ty)))) (App (Val (GoInstruction (StructFieldRef Config.ty go!"logger"))) (App (Val (GoInstruction (StructFieldRef Etcd.ty go!"cfg"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType Etcd.ty)))) (Val #eP)))))) (Var "$a0")) (Var "$a1"))))))
  (App (Val doExecute)
  (Val #())))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.error))) (Pair (Val #errP) (Var "$r0"))))))
  (App (Val doExecute)
  (Val #()))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore (go.GoType.ChannelType go.ChanDir.sendrecv go.error)))) (Pair (App (Val (GoInstruction (StructFieldRef Etcd.ty go!"errc"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType Etcd.ty)))) (Val #eP))) (Var "$r0"))))))))
  (Let "$l0" (App (Val (GoInstruction (StructFieldRef Etcd.ty go!"Server"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType Etcd.ty)))) (Val #eP)))
  (Let "__p" (Let "$a0" (App (Val (GoInstruction (GoLoad _root_.Perennial.go_etcd_io.etcd.server.v3.config.ServerConfig.ty))) (Val #srvcfg))
  (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.NewServer []))) (Val #())) (Var "$a0")))
  (Let "$ret0" (Fst (Var "__p"))
  (Let "$ret1" (Snd (Var "__p"))
  (Let "$r0" (Var "$ret0")
  (Let "$r1" (Var "$ret1")
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (If (App (Val (GoInstruction (Convert go.untypedBool go.bool))) (App (Val (GoInstruction (GoUnOp GoNot go.bool))) (App (Val (GoInstruction (GoOp GoEquals go.error))) (Pair (App (Val (GoInstruction (GoLoad go.error))) (Val #errP)) (App (Val (GoInstruction (Convert go.untypedNil go.error))) (Val UntypedNil))))))
  (Let "$r0" (App (Val (GoInstruction (GoLoad (go.GoType.PointerType Etcd.ty)))) (Val #eP))
  (Let "$r1" (App (Val (GoInstruction (GoLoad go.error))) (Val #errP))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (Val doReturn)
  (Val #()))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.error))) (Pair (Val #res1) (Var "$r1")))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore (go.GoType.PointerType Etcd.ty)))) (Pair (Val #res0) (Var "$r0")))))))
  (App (Val doExecute)
  (Val #())))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.error))) (Pair (Val #errP) (Var "$r1")))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty)))) (Pair (Var "$l0") (Var "$r0"))))))))))))

end text

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `isMemberInitialized`'s two reads (see the file header). -/
def embed.memberAsk (lg : Loc) (dir : GoString) (A : Bool → IProp GF) (B : IProp GF) : IProp GF :=
  iprop(∀ Φ : val → IProp GF,
    (∀ rb : Bool, (A rb ∧ (⌜rb = true⌝ -∗ ∀ Φu : val → IProp GF,
        (∀ (u : Bool) (e : GoInterface), (A true ∧ (⌜¬ (u = true ∧ e = GoInterface.nil)⌝ -∗ B)) -∗ Φu (PairV #u #e)) -∗
        WP (App (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #lg)) (Val #dir)) {{ Φu }})) -∗ Φ #rb) -∗
    WP (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #dir)) {{ Φ }})

/-- `NewServer(cfg)` (see the file header). -/
def embed.newServerOk (Er : GoInterface → IProp GF) (G : Loc → IProp GF) (rb : Bool)
    (cfg : _root_.Perennial.go_etcd_io.etcd.server.v3.config.ServerConfig) : IProp GF :=
  iprop(∀ Φ : val → IProp GF,
    (∀ (srv : Loc) (err : GoInterface),
        ((⌜srv = null⌝ ∗ Er err ∗ threadTok) ∨
          (⌜err = GoInterface.nil⌝ ∗ threadTok ∗ ((⌜rb = false⌝ ∗ G srv) ∨ srvInitCheckOk srv (G srv)))) -∗
        Φ (PairV #srv #err)) -∗
    WP (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.NewServer)) (Val #cfg)) {{ Φ }})

/-- **What the statements read and write of the new `Etcd` at `e`**, the server and the error channel `srv` and `errc` so far: its listeners and its
serving contexts, counted by the channel's size `n`. -/
def embed.ownNewEtcd (e : Loc) (peers clients : GoSlice) (sctxs : Loc) (m : GMap GoString Loc) (srv errc : Loc) : IProp GF :=
  iprop("Hpeers" ∷ (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Etcd go!"Peers" e) ↦ peers ∗
    "Hclients" ∷ (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Etcd go!"Clients" e) ↦ clients ∗
    "Hsctxs" ∷ (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Etcd go!"sctxs" e) ↦ sctxs ∗ "Hm" ∷ sctxs ↦$ m ∗
    "Hserver" ∷ (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Etcd go!"Server" e) ↦ srv ∗
    "Herrc" ∷ (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Etcd go!"errc" e) ↦ errc)

/-- The error channel's size, `len(e.Peers)+len(e.Clients)+2*len(e.sctxs)`. -/
def embed.errcCap (peers clients : GoSlice) (m : GMap GoString Loc) : w64 :=
  peers.len + clients.len + W64 2 * W64 (GMap.size m)

/-- **`startServer`'s rule.** `NewServer` fails: `StartEtcd` returns `e` and the error, with nothing of `e` changed (no server and no error channel, which
is what its deferred `Close` tests). It succeeds: the check, if it runs, finds nothing, the server is started (`hStart`), and the other statements run
with the server and the error channel in `e`, and every share of the right to send on it.
`mb` is `memberInitialized`: the check runs only then, and `NewServer`'s contract is at an `Exist` that answered `true` (`hrb`).
`hrest`: `rest` has no use of the variable `$r0`, whose binding encloses it. -/
abbrev embed.startServer.law : Prop :=
  ∀ (Er : GoInterface → IProp GF) (G U : Loc → IProp GF) (rb mb : Bool) (cfg : _root_.Perennial.go_etcd_io.etcd.server.v3.config.ServerConfig)
    (res0 res1 eP errP mi srvcfg e : Loc) (rest : Expr) (peers clients : GoSlice) (sctxs : Loc) (m : GMap GoString Loc) (γl : GName) (Φ : val → IProp GF),
  (hrb : mb = true → rb = true) → (hEr : ∀ err, Er err ⊢ ⌜err ≠ GoInterface.nil⌝) →
  (hcap : 0 ≤ sint.Z (embed.errcCap peers clients m) ∧ sint.Z (embed.errcCap peers clients m) < 2 ^ 32) →
  (hrest : ∀ v : val, subst "$r0" v rest = rest) →
  (hStart : ∀ srv : Loc,
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ G srv ∗ threadTok }}
      (App (Val (srv @!! go.GoType.PointerType EtcdServer.ty @!! go!"Start")) (Val #()))
    {{ RET #(); U srv }}) →
  isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ isFeatureGate cfg.ServerFeatureGate' ∗
    embed.newServerOk Er G rb cfg ∗
    eP ↦ e ∗ (∃ err0 : GoInterface, errP ↦ err0) ∗ mi ↦ mb ∗ srvcfg ↦ cfg ∗ (∃ r : Loc, res0 ↦ r) ∗ (∃ r : GoInterface, res1 ↦ r) ∗
    embed.ownNewEtcd e peers clients sctxs m null null ⊢
  -- `NewServer` failed
  ((∀ err : GoInterface, Er err ∗ threadTok ∗ eP ↦ e ∗ errP ↦ err ∗ mi ↦ mb ∗ srvcfg ↦ cfg ∗ res0 ↦ e ∗ res1 ↦ err ∗
      embed.ownNewEtcd e peers clients sctxs m null null -∗ Φ (returnVal #())) ∧
  -- the server is started
    (∀ (srv errc : Loc) (γ : embed.EtcdNames), ⌜γ.logger = γl⌝ ∗ U srv ∗ embed.isErrc errc γ ∗ embed.errSend γ 1 ∗
      eP ↦ e ∗ errP ↦ GoInterface.nil ∗ mi ↦ mb ∗ srvcfg ↦ cfg ∗ (∃ r : Loc, res0 ↦ r) ∗ (∃ r : GoInterface, res1 ↦ r) ∗
      embed.ownNewEtcd e peers clients sctxs m srv errc -∗ WP rest {{ Φ }})) -∗
  WP (embed.startServer res0 res1 eP errP mi srvcfg rest) {{ Φ }}

end defs

end EtcdGrove
end Perennial
