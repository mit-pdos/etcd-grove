/- Lean-first (no Rocq counterpart).

**`MainLogger`'s run over an abstract built row** (skeleton batch 3, L8, etcd-grove-d4 hSC, 2026-12-11): the `NewServer`
step `MainLogger.nsStepB` is `MainLogger.nsStepC` (`MainLoggerRun.lean`) with the built member's row `memberBuiltLK K …`
replaced by a parameter `Bt` (I-F, I-R; `examples/etcd/dist/server/server.go` `MainLogger`, `NewServer` then
`s.Start()`, `etcdserver/server.go:531`): a crash-aware first start builds the member at its crash-aware row with the
inputs of the fresh keep's handover at `Start` (the facade's `MemberDiskI.built`, `crash/robust/NewServerFacade.lean`),
which the plain row has no slot for. `MainLogger.wp_runB` is `MainLogger.wp_runC` over `nsStepB`, its split and
`Start` (`memberBuiltLK_split`, `wp_Start_builtLK`) replaced by a start law `hStart` at `Bt` giving what they give.
`nsStepC K … = nsStepB (memberBuiltLK K …) …` definitionally (`nsStepC_eq_B`).
Defs tier (lemmas over specs taken as hypotheses).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLoggerRun
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerStocks

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **The `NewServer` step over a built row `Bt`** (I-F, I-R; `server.go` `MainLogger`'s `NewServer(cfg)`): as
`MainLogger.nsStepC`, the success arm's `memberBuiltLK K srv ρ E₀ lg γn idm (2^48-1) false lm γl` replaced by
`Bt srv ρ E₀ γl` (the member's built row, at the server `srv`, its request names `ρ`, its apply environment `E₀` and
its lessor name `γl`), and the network's payload `N` in place of `γn.N` (#90 R2, 2026-12-12: `N = srvNet
ρ.rd.raft.raft`). -/
def MainLogger.nsStepB (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (Pl : GName → Prop)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config)
    (lg : Loc) (pl : List github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Peer) (N : NetPayload GF)
    (Γ : DistView) (K : Bool := true) : IProp GF :=
  iprop(∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cluster : Loc) (M : GMap GoString GoSlice)
      (pu cu : GoSlice) (fgp : Loc) (Φ : val → IProp GF),
    (⌜cfg = memberCfg cv lg cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) ∧ fgp ≠ null ∧
        ∀ n, (M.lookup n).isSome ↔ n ∈ pl.map (·.Name')⌝ ∗
      cluster ↦$□ M ∗ ([∗map] n ↦ sl ∈ M, sl ↦*□ iuP pl n) ∗
      pu ↦*□ [httpURL cv.Peer'] ∗ cu ↦*□ [httpURL cv.Client'] ∗
      isFeatureGate (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) ∗
      featureIs (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) go!"CompactHashCheck" false ∗
      featureIs (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) go!"LeaseCheckpoint" false ∗
      noProxyEnv (hG := hG) ∗ threadTok) -∗
    (∀ (srv : Loc) (err : GoInterface),
      ((⌜err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
        (⌜err = GoInterface.nil⌝ ∗ threadTok ∗
          ∃ (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl : GName),
            ⌜kvCongr ρ.rd.kv Γ.kv ∧ Pl γl ∧ N = srvNet ρ.rd.raft.raft ∧ (K = false → ρ.rd.raft.raft.lr = true)⌝ ∗ Bt srv ρ E₀ γl)) -∗
        Φ (PairV #srv #err)) -∗
    WP (App (Val (@! NewServer)) (Val #cfg)) {{ Φ }})

/-- `nsStepC` is `nsStepB` at the plain row `memberBuiltLK K …` (definitional). -/
theorem MainLogger.nsStepC_eq_B (K : Bool) (Pl : GName → Prop)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc)
    (pl : List github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Peer) (γn : NetNames GF) (idm : w64)
    (lm : lease.Mode) (Γ : DistView) :
    MainLogger.nsStepC K Pl cv lg pl γn idm lm Γ =
      MainLogger.nsStepB (fun srv ρ E₀ γl => memberBuiltLK K srv ρ E₀ lg γn idm (2 ^ 48 - 1) false lm γl) Pl cv lg
        pl γn.N Γ K := rfl

/-- **The start law at a built row `Bt`** (I-F, I-R; `etcdserver/server.go:531` `EtcdServer.Start`): from `Bt` and the
thread token, `s.Start()` gives the started member `memberUpLK K …` and what `memberBuiltLK_split` gives before `Start`
at the plain row (the ready channel's receiver share, the member's network entry and the peer handler's serving
resources: the HTTP server's `httpProcSlots` stock, named once by its owner, `srvServeSlots`, `NewServerStocks.lean`;
`notes/bounds-plan.md`). At the plain row it is `wp_Start_builtLK` after the split (`MainLogger.startB_builtLK`, the
facade). -/
abbrev MainLogger.startB (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (K : Bool) (lg : Loc)
    (γn : NetNames GF) (idm : w64) (lm : lease.Mode) : Prop :=
  ∀ (srv : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl : GName),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ Bt srv ρ E₀ γl ∗ threadTok }}
      (App (Val (srv @!! go.GoType.PointerType EtcdServer.ty @!! go!"Start")) (Val #()))
    {{ RET #(); memberUpLK K srv ρ E₀ lg γn idm lm γl ∗ srvReadyRecv srv ∗
        ∃ τ : SrvTr GF, srvNetMember γn srv idm τ ∗
          srvServeSlots γn τ }}

/-- **The start law at the plain row** (`memberBuiltLK_split`, then `wp_Start_builtLK` at the served row). -/
theorem MainLogger.startB_builtLK (wp_Start : EtcdServer.Start.spec (GF := GF) (hG := hG)) (K : Bool) (lg : Loc)
    (γn : NetNames GF) (idm : w64) (lm : lease.Mode) (Hrb48 : receiptBound GF ≤ 2 ^ 48) :
    MainLogger.startB (fun srv ρ E₀ γl => memberBuiltLK K srv ρ E₀ lg γn idm (2 ^ 48 - 1) false lm γl) K lg γn idm
      lm := by
  have HrbN : receiptBound GF ≤ (2 ^ 48 - 1) + 1 := by have := Hrb48; omega
  intro srv ρ E₀ γl
  iintro %Φ ⟨#Psrv, Hmb, Htok⟩ HΦ
  icases memberBuiltLK_split K srv ρ E₀ lg γn idm (2 ^ 48 - 1) lm γl $$ Hmb with ⟨Hmb, #Hrr, %τ', #Hnm', Hsr⟩
  wp_apply (wp_Start_builtLK wp_Start K srv ρ E₀ lg γn idm (2 ^ 48 - 1) true HrbN lm γl Hrb48) $$ [Hmb Htok]
    as Hup
  · isplitl [Hmb]
    · iexact Hmb
    iexact Htok
  iapply HΦ
  isplitl [Hup]
  · iexact Hup
  isplitr
  · iexact Hrr
  iexists τ'
  isplitr
  · iexact Hnm'
  unfold srvServeSlots
  iexact Hsr

/-- **The start law at an existential row** (a member built at some names `x`, as a caller's `NewServer` step that opens
the names inside an invariant gives it): from the start law at each `x`. -/
theorem MainLogger.startB_exists {α : Type} (Bt : α → Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (K : Bool)
    (lg : Loc) (γn : NetNames GF) (idm : w64) (lm : lease.Mode)
    (h : ∀ x, MainLogger.startB (GF := GF) (hG := hG) (Bt x) K lg γn idm lm) :
    MainLogger.startB (GF := GF) (hG := hG) (fun s ρ E₀ γl => iprop(∃ x, Bt x s ρ E₀ γl)) K lg γn idm lm := by
  intro srv ρ E₀ γl
  iintro %Φ ⟨#Psrv, ⟨%x, Hb⟩, Htok⟩ HΦ
  iapply (h x srv ρ E₀ γl) $$ [Hb Htok] HΦ
  iframe Psrv
  isplitl [Hb]
  · iexact Hb
  iexact Htok

set_option maxHeartbeats 6400000 in
/-- **`MainLogger`'s run over a built row `Bt`** (`MainLogger.wp_runC` over `nsStepB`; its split and `Start` replaced by
the start law `hStart` at `Bt`). -/
theorem MainLogger.wp_runB
    (wp_proxyEnvSet : proxyEnvSet.spec (GF := GF) (hG := hG))
    (wp_inCluster : inCluster.spec (GF := GF) (hG := hG))
    (wp_serverConfig : serverConfig.spec (GF := GF) (hG := hG))
    (wp_ListenProto : net.Listen.specProto (GF := GF) (hG := hG))
    (wp_NewPeerHandler_dist : NewPeerHandler_dist.spec (GF := GF) (hG := hG))
    (wp_PeerServe_dist : PeerServe_dist.specG (GF := GF) (hG := hG))
    (wp_ReadyNotify : EtcdServer.ReadyNotify.spec (GF := GF) (hG := hG))
    (wp_holdForever : holdForever.spec (GF := GF) (hG := hG))
    [π : NetProtoGS] [ThreadBoundLe GF (2 ^ 28)] (HLv : srvLevels (GF := GF))
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") (K : Bool) (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF)
    (Pl : GName → Prop) (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc)
    (d : Deployment) (i : Nat) (m : Member) (γ : SrvRaft) (γn : NetNames GF) (idm : w64) (lm : lease.Mode)
    (Γ : DistView) (HγnN : γn.N = srvNet γ) (Hγndir : γn.dir = dirD d)
    (Hwf : d.WellFormed) (Hm : d.members[i]? = some m) (Hdir : go!"http://" ++ m.peer ∈ dirD d idm)
    (hStart : MainLogger.startB (GF := GF) (hG := hG) Bt K lg γn idm lm)
    (hServe : ∀ γl, Pl γl → MainLogger.serveStepC (GF := GF) (hG := hG) K γl lg m idm lm Γ) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
        zapLoggerOk lg ∗ threadTok ∗ configRepr cv d i ∗
        http.httpProtoAtG (Gg := hG.goose_globalGS) m.peer (raftProto (netRh γn)) ∗
        etcdAddrAt (Gg := hG.goose_globalGS) m.client Γ idm ∗
        kvWlIs Γ.kv none ∗
        MainLogger.nsStepB Bt Pl cv lg (d.members.map peerOf) γn.N Γ K }}
      (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLogger)) (Val #cv))
        (Val #lg))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hzlg, Htok, #Hcfg, #Hown, #Hat, #Hpin, HNS⟩
  iunfold configRepr at Hcfg
  icases Hcfg with ⟨%m', %Hm', #Hcl⟩
  obtain ⟨Hm'', Hcv⟩ := Hm'
  obtain rfl : m = m' := Option.some.inj (Hm.symm.trans Hm'')
  generalize hcl : cv.Cluster' = cl at Hcv
  subst Hcv
  obtain ⟨-, Hnnd, -, -, -⟩ := Hwf.members
  ihave #Pes : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart $$ []
  · iPkgInit
  ihave #Pesrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  (try wp_auto)
  -- `proxyEnvSet()`: return if set
  ihave #Ptl : isPkgInit (PROP := IProp GF) pkg_id.internal.testlog $$ []
  · iPkgInit
  wp_apply wp_proxyEnvSet $$ [$Ptl] as %bp Hnp
  cases bp
  rotate_left
  · (try wp_auto)
    iapply HΦ; itrivial
  try simp only [Bool.false_eq_true, ↓reduceIte]
  icases Hnp with #Hnp
  (try wp_auto)
  -- `!inCluster(c)`: return
  wp_apply (wp_inCluster _ (d.members.map peerOf)) $$ [] as %bc -
  · iExactEq Hcl; rfl
  cases bc
  · simp only [Bool.not_false]
    (try wp_auto)
    iapply HΦ; itrivial
  simp only [Bool.not_true]
  (try wp_auto)
  -- `serverConfig(c, lg)`
  wp_apply (wp_serverConfig _ (d.members.map peerOf) lg (by rw [peerOf_names]; exact Hnnd)) $$ []
    as %cfg ⟨%cluster, %M, %pu, %cu, %fgp, %Hsc, #Hclm, #Hsls, #Hpu, #Hcu, #Hfg, #Hfgc, #Hflc⟩
  · iExactEq Hcl; rfl
  -- the `NewServer` step
  iunfold MainLogger.nsStepB at HNS
  wp_apply HNS $$ [Htok] as %srv %err Hres
  · isplitr
    · ipureintro; exact Hsc
    iframe
    iframe #
    isplitr
    · iExactEq Hpu; rfl
    iExactEq Hcu; rfl
  icases Hres with (⟨%Herr, Htok⟩ | ⟨%Herr, Htok, %ρ, %E₀, %γl, %Hγn, Hmb⟩)
  · -- `NewServer` failed: return
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    (try wp_auto)
    iapply HΦ; itrivial
  subst Herr
  obtain ⟨Hcg, HPl, HρN, Hρlr⟩ := Hγn
  -- `s.Start()`: the start law `hStart` (at the built row `Bt`), which also gives what `memberBuiltLK_split` gives
  -- before `Start` at the plain row: the ready channel's receiver share, the peer handler's server's resources
  (try wp_auto)
  wp_apply (hStart srv ρ E₀ γl) $$ [Hmb Htok] as ⟨Hup, #Hrr, %τ', #Hnm', Hsr⟩
  · isplitl [Hmb]
    · iexact Hmb
    iexact Htok
  iunfold srvServeSlots at Hsr
  (try wp_auto)
  -- `net.Listen("tcp", c.Peer)`: at the member's own peer address
  ihave #HnetPk : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
  · solve_pkg_init
  wp_apply (wp_Listen_httpProtoAtG wp_ListenProto go!"tcp" m.peer (raftProto (netRh γn))) $$ [] as %pl %lerr Hl
  · (try iframe HnetPk)
    isplitr
    · ipureintro; rfl
    iexact Hown
  icases Hl with (⟨%Hle, Hlo⟩ | %Hle)
  rotate_left
  · cases lerr with
    | nil => exact absurd rfl Hle
    | ok ei => ?_
    (try wp_auto)
    iapply HΦ; itrivial
  subst Hle
  (try wp_auto)
  -- `go http.Serve(pl, etcdhttp.NewPeerHandler(lg, s))`
  icases memberUpLK_req K srv ρ E₀ lg γn idm lm γl $$ Hup with ⟨Hup, Hlg, %onr, %Er, %ρr, %Hρr, #Hreq, #Hpso⟩
  -- (#85 h39) the thread bound `2 ^ 29` from the dist line's `2 ^ 28` (`ThreadBoundLe.pow_succ`), `srvLevels`, and the
  -- directory's distinct hosts (`dirD_ok`)
  wp_apply (wp_NewPeerHandler_dist HLv lg srv γn idm τ' onr Er ρr m.peer (by rw [Hγndir]; exact (dirD_ok Hwf).2.1)
      (by rw [Hγndir]; exact Hdir) Hmux
      (by show γn.N = srvNet ρr.rd.raft.raft; rw [Hρr]; exact HρN)) $$ [Hlg] as %h ⟨Hh, Hlg⟩
  · isplitr
    · iexact Hzlg
    isplitr
    · iexact Hnm'
    isplitr
    · iexact Hreq
    isplitr
    · iexact Hpso
    iexact Hlg
  ihave Hup := Hup $$ Hlg
  (try wp_auto)
  wp_apply wp_fork $$ [Hsr Hlo Hh]
  · (try wp_auto)
    wp_apply (wp_PeerServe_dist pl h m.peer γn τ') $$ [Hsr Hlo Hh] as %perr -
    · isplitr
      · iexact Hown
      isplitl [Hlo]
      · iexact Hlo
      isplitl [Hh]
      · iexact Hh
      iExactEq Hsr; rfl
    ipureintro; exact isPanic_intoVal perr
  (try wp_auto)
  -- `<-s.ReadyNotify()`
  wp_apply (wp_ReadyNotify srv) $$ [] as %rdc ⟨%γrd, #Hbc⟩
  · iexact Hrr
  ihave #Hich := ownBroadcastChan_is_chan _ _ _ _ $$ Hbc
  wp_apply_core chan.wp_receive (V := Unit) rdc γrd $$ Hich
  iintro ⟨-, -, -, -⟩
  iapply broadcast_chan_receive _ _ _ _ _ $$ Hbc
  iintro ⟨-, -⟩
  (try wp_auto)
  -- `etcdstart.Serve(s, c.Client)`: the `Serve` step
  wp_apply (hServe γl HPl srv ρ E₀ γn Hcg Hρlr) $$ [Hup] as %serr -
  · isplitr
    · iexact Hzlg
    isplitl [Hup]
    · iexact Hup
    isplitr
    · iexact Hpin
    iexact Hat
  cases serr with
  | ok ei =>
    (try wp_auto)
    iapply HΦ; itrivial
  | nil =>
  (try wp_auto)
  -- `holdForever()`: it does not return
  wp_apply wp_holdForever as HF
  iexfalso
  iexact HF



end proof

end server
end etcd_dist
end EtcdGrove
end Perennial

end
