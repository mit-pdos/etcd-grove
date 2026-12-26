/-
**The laws `etcdmain.Main` rests on, against the package state of a deployed member** (2026-12-25; Lean-first, no Rocq counterpart): a check, by the build, that the
premises of each law can be met there. A law whose premises contradict a package fact would hold of nothing in the program, and what rests on it would say nothing.

One theorem for each law of `etcdmain.MainLaws` (`main`'s store to `grpc.EnableTracing` is no law any more: it is proved), and for the premise of `etcdmain`'s
initializer, `netutil.GetDefaultHost.spec`: from what the two initializers leave (`Stage1.initsGive`, `Stage1.initsGive_of_inits`), the call is safe **by the law itself**. What the call takes besides, the
object it works on, is a premise with a name: the mux, the logger, the slice, the server. Each is made after the initialization, so no package fact speaks of it.

**What it does not say**: that a law is true. Only reading the Go code says so today (`notes/real-startup-plan.md`, "Can the start's statements be met?").

Linking tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.EtcdMainStartLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [go.BasicIntoValInj]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [main_sem : go_etcd_io.etcd.server.v3.etcdmain.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]
variable [π : NetProtoGS]

/-- `runtime.GOMAXPROCS(0)`. -/
theorem Stage1.deployed_GOMAXPROCS (L : GooseLocalGS etcdDistGF) (ig : GoString → IProp etcdDistGF)
    (h : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      runtime.GOMAXPROCS.law (GF := etcdDistGF) (hG := hG)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    Stage1.initsGive L ig ⊢
      WP (App (Val (@! runtime.GOMAXPROCS)) (Val #(W64 0))) {{ _v, True }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨Hown, #Hsrv, #Hmain, Hmet⟩
  iapply h $$ []
  · iPkgInit
  inext
  iintro *
  itrivial

/-- `runtime.NumCPU()`. -/
theorem Stage1.deployed_NumCPU (L : GooseLocalGS etcdDistGF) (ig : GoString → IProp etcdDistGF)
    (h : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      runtime.NumCPU.law (GF := etcdDistGF) (hG := hG)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    Stage1.initsGive L ig ⊢
      WP (App (Val (@! runtime.NumCPU)) (Val #())) {{ _v, True }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨Hown, #Hsrv, #Hmain, Hmet⟩
  iapply h $$ []
  · iPkgInit
  inext
  iintro *
  itrivial

/-- `netutil.GetDefaultHost()`, which `embed`'s initializer calls: its premise is a package fact of this state too. -/
theorem Stage1.deployed_GetDefaultHost (L : GooseLocalGS etcdDistGF) (ig : GoString → IProp etcdDistGF)
    (h : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      netutil.GetDefaultHost.spec (GF := etcdDistGF) (hG := hG)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    Stage1.initsGive L ig ⊢
      WP (App (Val (@! go_etcd_io.etcd.pkg.v3.netutil.GetDefaultHost)) (Val #())) {{ _v, True }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨Hown, #Hsrv, #Hmain, Hmet⟩
  iapply h $$ []
  · iPkgInit
  inext
  iintro *
  itrivial

/-- `osutil.HandleInterrupts(lg)`, on a logger. -/
theorem Stage1.deployed_HandleInterrupts (L : GooseLocalGS etcdDistGF) (ig : GoString → IProp etcdDistGF) (lg : Loc)
    (h : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      osutil.HandleInterrupts.law (GF := etcdDistGF) (hG := hG)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    Stage1.initsGive L ig ∗ zapLoggerOk lg ⊢
      WP (App (Val (@! _root_.Perennial.go_etcd_io.etcd.pkg.v3.osutil.HandleInterrupts)) (Val #lg)) {{ _v, True }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨⟨Hown, #Hsrv, #Hmain, Hmet⟩, Hobj⟩
  iapply h lg $$ [Hobj]
  · iframe Hobj; try iPkgInit
  inext
  iintro *
  itrivial

/-- `notifySystemd(lg)`, on a logger. -/
theorem Stage1.deployed_notifySystemd (L : GooseLocalGS etcdDistGF) (ig : GoString → IProp etcdDistGF) (lg : Loc)
    (h : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      etcdmain.notifySystemd.law (GF := etcdDistGF) (hG := hG)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    Stage1.initsGive L ig ∗ zapLoggerOk lg ⊢
      WP (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.notifySystemd)) (Val #lg)) {{ _v, True }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨⟨Hown, #Hsrv, #Hmain, Hmet⟩, Hobj⟩
  iapply h lg $$ [Hobj]
  · iframe Hobj; try iPkgInit
  inext
  iintro *
  itrivial

/-- `URLs.String()`, on at most one URL, a plain one. -/
theorem Stage1.deployed_URLsString (L : GooseLocalGS etcdDistGF) (ig : GoString → IProp etcdDistGF) (sl : GoSlice) (us : List _root_.Perennial.net.url.URL) (hus : us.length ≤ 1) (hplain : ∀ u ∈ us, http.urlRootPlain u)
    (h : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      types.URLs.String.law (GF := etcdDistGF) (hG := hG)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    Stage1.initsGive L ig ∗ sl ↦*□ us ⊢
      WP (App (Val (sl @!! _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.types.URLs.ty @!! go!"String")) (Val #())) {{ _v, True }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨⟨Hown, #Hsrv, #Hmain, Hmet⟩, Hobj⟩
  iapply h sl us hus hplain $$ [Hobj]
  · iframe Hobj; try iPkgInit
  inext
  iintro *
  itrivial

/-- `transport.NewTimeoutTransport`, with no TLS. -/
theorem Stage1.deployed_NewTimeoutTransport (L : GooseLocalGS etcdDistGF) (ig : GoString → IProp etcdDistGF) (info : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo) (dt rd wr : w64) (hinfo : transport.tlsEmpty info)
    (h : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      transport.NewTimeoutTransport.specReadable (GF := etcdDistGF) (hG := hG)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    Stage1.initsGive L ig ⊢
      WP (App (App (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutTransport))
      (Val #info)) (Val #dt)) (Val #rd)) (Val #wr)) {{ _v, True }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨Hown, #Hsrv, #Hmain, Hmet⟩
  iapply h info dt rd wr hinfo $$ []
  · iPkgInit
  inext
  iintro *
  iintro -
  itrivial

/-- `slices.Compact(s)`, on strings: no package fact. -/
theorem Stage1.deployed_Compact (L : GooseLocalGS etcdDistGF) (ig : GoString → IProp etcdDistGF) (s : GoSlice) (xs : List GoString)
    (h : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      slices.Compact.spec (GF := etcdDistGF) (hG := hG)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    Stage1.initsGive L ig ∗ (s ↦* xs) ⊢
      WP (App (Val #(functions _root_.Perennial.slices.Compact [go.SliceType go.string, go.string])) (Val #s)) {{ _v, True }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨⟨Hown, #Hsrv, #Hmain, Hmet⟩, Hobj⟩
  iapply h s xs $$ [Hobj]
  · iframe Hobj
  inext
  iintro *
  iintro -
  itrivial

/-- `fmt.Sprintf("feature gates: %v", enabled)`, on the gates' map. -/
theorem Stage1.deployed_Sprintf (L : GooseLocalGS etcdDistGF) (ig : GoString → IProp etcdDistGF) (em : Loc) (sl : GoSlice) (E : GMap GoString Bool)
    (h : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      featuregate.sprintfEnabled.law (GF := etcdDistGF) (hG := hG)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    Stage1.initsGive L ig ∗ (em ↦$□ E ∗ sl ↦* [interface.mkOk _root_.Perennial.sync.atomic.Value.ty
        #({ v' := interface.mkOk featuregate.enabledTy #em } : _root_.Perennial.sync.atomic.Value)]) ⊢
      WP (App (App (Val (@! _root_.Perennial.fmt.Sprintf)) (Val #(go!"feature gates: %v"))) (Val #sl)) {{ _v, True }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨⟨Hown, #Hsrv, #Hmain, Hmet⟩, Hobj⟩
  iapply h em sl E $$ [Hobj]
  · iframe Hobj; try iPkgInit
  inext
  iintro *
  itrivial

/-- `etcdhttp.HandleDebug(mux)`, on a mux without the pattern. -/
theorem Stage1.deployed_HandleDebug (L : GooseLocalGS etcdDistGF) (ig : GoString → IProp etcdDistGF) (mux : Loc) (regs : List (GoString × GoInterface)) (hp : go!"/debug/vars" ∉ regs.map Prod.fst)
    (h : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      etcdhttp.HandleDebug.law (GF := etcdDistGF) (hG := hG)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    Stage1.initsGive L ig ∗ http.muxOwn mux regs ⊢
      WP (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleDebug)) (Val #mux)) {{ _v, True }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨⟨Hown, #Hsrv, #Hmain, Hmet⟩, Hobj⟩
  iapply h mux regs hp $$ [Hobj]
  · iframe Hobj; try iPkgInit
  inext
  iintro *
  iintro -
  itrivial

/-- `etcdhttp.HandleVersion(mux, server)`. -/
theorem Stage1.deployed_HandleVersion (L : GooseLocalGS etcdDistGF) (ig : GoString → IProp etcdDistGF) (mux : Loc) (srv : GoInterface) (regs : List (GoString × GoInterface)) (hp : go!"/version" ∉ regs.map Prod.fst)
    (h : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      etcdhttp.HandleVersion.law (GF := etcdDistGF) (hG := hG)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    Stage1.initsGive L ig ∗ http.muxOwn mux regs ⊢
      WP (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleVersion)) (Val #mux)) (Val #srv)) {{ _v, True }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨⟨Hown, #Hsrv, #Hmain, Hmet⟩, Hobj⟩
  iapply h mux srv regs hp $$ [Hobj]
  · iframe Hobj; try iPkgInit
  inext
  iintro *
  iintro -
  itrivial

/-- `etcdhttp.HandleMetrics(mux)`: the right to register promhttp's metrics is what the initializers leave. -/
theorem Stage1.deployed_HandleMetrics (L : GooseLocalGS etcdDistGF) (ig : GoString → IProp etcdDistGF) (mux : Loc) (regs : List (GoString × GoInterface)) (hp : go!"/metrics" ∉ regs.map Prod.fst)
    (h : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      etcdhttp.HandleMetrics.law (GF := etcdDistGF) (hG := hG)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    Stage1.initsGive L ig ∗ http.muxOwn mux regs ⊢
      WP (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleMetrics)) (Val #mux)) {{ _v, True }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨⟨Hown, #Hsrv, #Hmain, Hmet⟩, Hobj⟩
  iapply h mux regs hp $$ [Hmet Hobj]
  · iframe Hobj Hmet; iPkgInit
  inext
  iintro *
  iintro -
  itrivial

/-- `(*grpc.Server).Serve(lis)`, with the right to serve on the listener. -/
theorem Stage1.deployed_grpcServe (L : GooseLocalGS etcdDistGF) (ig : GoString → IProp etcdDistGF) (hthr : @ThreadGS.threadBound etcdDistGF L.goose_threadGS ≤ 2 ^ 30) (gs : Loc) (lis : GoInterface) (a : GoString) (Svc : GrpcSvc etcdDistGF)
    (h : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      embed.grpcServeStop.law (GF := etcdDistGF) (hG := hG)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    Stage1.initsGive L ig ∗ grpcServeTok gs lis a Svc ⊢
      WP (App (Val (gs @!! go.GoType.PointerType google_golang_org.grpc.Server.ty @!! go!"Serve")) (Val #lis)) {{ _v, True }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 30) := ⟨hthr⟩
  iintro ⟨⟨Hown, #Hsrv, #Hmain, Hmet⟩, Hobj⟩
  iapply h gs lis a Svc $$ [Hobj]
  · iframe Hobj; try iPkgInit
  inext
  iintro *
  iintro -
  itrivial

/-- `(*http.Server).Serve(l)`, on a listener that gives no connection: no package fact. -/
theorem Stage1.deployed_httpServe (L : GooseLocalGS etcdDistGF) (ig : GoString → IProp etcdDistGF) (s : Loc) (sv : _root_.Perennial.net.http.Server) (l : GoInterface)
    (h : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      http.ServerServe_noConnSpecOf (GF := etcdDistGF) _root_.Perennial.net.http.Server.Serve.impl) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    Stage1.initsGive L ig ∗ (s ↦ sv ∗ http.httpSrvCfgOk sv ∗ ⌜sv.ErrorLog' ≠ null⌝ ∗ lisServe l (fun _ => iprop(False))) ⊢
      WP (App (App (Val _root_.Perennial.net.http.Server.Serve.impl) (Val #s)) (Val #l)) {{ _v, True }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨⟨Hown, #Hsrv, #Hmain, Hmet⟩, Hobj⟩
  iapply h s sv l $$ [Hobj]
  · iframe Hobj
  inext
  iintro *
  itrivial

/-- The client's preface: a statement about grpc's protocol, with no package fact and no call, so no package state can contradict it. It is the axiom
`grpcCliPI_first` word for word (`InvGrpcDialOk.lean`). -/
theorem Stage1.deployed_grpcPreface (Svc : GrpcSvc etcdDistGF) : embed.grpcPreface.law Svc :=
  fun cn W => grpcCliPI_first Svc cn W

end member

end Perennial.EtcdGrove.etcd_dist.Skel
