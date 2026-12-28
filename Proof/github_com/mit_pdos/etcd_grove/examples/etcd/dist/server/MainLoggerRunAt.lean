/-
**`MainLogger`'s run** (`examples/etcd/dist/server/server.go` `MainLogger`; #102 item 6, 2026-12-24). Lean-first.

`MainLogger.wp_proofRunU` is the one proof of the program's text, over what the member is at each step. Until 2026-12-24
the text was proved three times: over the plain member (`wp_proofRunC`), over `memberUpAt` (`wp_proofRunB`), and, with auth
on, inside `MainLogger.wp_proof`. `wp_proofRunB`, for the crash-aware member, now follows from it; the plain member's two
cases are its instances in `MainLogger.lean`, by the `plainUp` lemmas here.

The member may be stopped with auth off or on: nothing here asks for auth off.
Defs tier (lemmas over specs taken as hypotheses).
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberStop
public import Proof.net.ListenerServeClose
public import Perennial.Spec.time.Sleep
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.ServerConfigPlain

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

set_option maxHeartbeats 6400000 in
/-- **`MainLogger`'s run, over what the member is at each step** (#102 item 6, 2026-12-24): the one proof of the
program's text, for the plain member (`MainLogger.lean`, auth off and on) and the crash-aware one (`wp_proofRunB`).
`Bt`: the member `NewServer` builds. `Up st false`: it is started, not yet ready; `Up st true`: ready. `st`: this start
will stop it (a first start with `StopAfter` set; decided before `Start`, 2026-12-27). The laws are what the program does
with it: it is started (`hStart`), serves its peers (`hReq`) and its health endpoints (`hHealth`), becomes
ready (`hReady`), and then, at a first start with `StopAfter` set, is stopped (`hStop`), or serves clients (`hServe`). -/
theorem MainLogger.wp_proofRunU
    (wp_proxyEnvSet : proxyEnvSet.spec (GF := GF) (hG := hG))
    (wp_inCluster : inCluster.spec (GF := GF) (hG := hG))
    (wp_serverConfig : serverConfig.spec (GF := GF) (hG := hG))
    (wp_WALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (wp_CorruptionChecker : EtcdServer.CorruptionChecker.spec (GF := GF) (hG := hG))
    (wp_ListenProto : net.Listen.specProto (GF := GF) (hG := hG))
    (wp_NewPeerHandler_dist : NewPeerHandler_dist.spec (GF := GF) (hG := hG))
    (wp_PeerServe_dist : PeerServe_dist.specG (GF := GF) (hG := hG))
    (wp_holdForever : holdForever.spec (GF := GF) (hG := hG))
    (wp_HandleHealth : etcdhttp.HandleHealth.spec (GF := GF) (hG := hG))
    (wp_Sleep : time.Sleep.spec (GF := GF) (hG := hG))
    (wp_Close : net.Listener.Close.spec (GF := GF) (hG := hG))
    [π : NetProtoGS] [ThreadBoundLe GF (2 ^ 28)] (HLv : srvLevels (GF := GF))
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") {au : Bool}
    (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF)
    (Up : Bool → Bool → Loc → ReqNames → apply.AEnv GF → GName → IProp GF)
    (Pl : GName → Prop) (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc)
    (d : Deployment) (i : Nat) (m : Member) (γ : SrvRaft) (γn : NetNames GF) (idm : w64)
    (Γ : DistView) (R : IProp GF) (R' : apply.AEnv GF → IProp GF) (HγnN : γn.N = srvNet γ) (Hγndir : γn.dir = dirD d) (Hlans : γ.lans = true)
    (Hwf : d.WellFormed) (Hm : d.members[i]? = some m) (Hdir : go!"http://" ++ m.peer ∈ dirD d idm)
    (Addr Pin : IProp GF) [Persistent Pin] (ReqOK : ReqNames → Prop)
    (hStart : ∀ st : Bool, (st = true → 0 < sint.Z m.stopAfter) → ∀ (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl : GName),
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ Bt s ρ E₀ γl ∗ threadTok }}
        (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Start")) (Val #()))
      {{ RET #(); Up st false s ρ E₀ γl ∗ ∃ τ : SrvTr GF, srvNetMember γn s idm τ ∗ srvServeSlots γn τ }})
    (hReq : ∀ (st : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl : GName),
      Up st false s ρ E₀ γl ⊢ (srvLgReader s -∗ Up st false s ρ E₀ γl) ∗ srvLgReader s ∗
        ∃ (on : Bool) (E : apply.AEnv GF) (ρ' : ReqNames), ⌜ρ'.rd = ρ.rd⌝ ∗ isServerReqM on s E ρ' ∗ srvPeerServeOk s E ρ')
    -- (#102 item 9) before it is ready, the started member serves its health endpoints if it has an address for them,
    -- and the start's `R` becomes what the `Serve` step takes
    (hHealth : ∀ st : Bool, (st = true → 0 < sint.Z m.stopAfter) →
      ∀ (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl : GName), ReqOK ρ → Pl γl →
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ Up st false s ρ E₀ γl ∗ R ⊢ |NC={⊤}=>
        Up st false s ρ E₀ γl ∗ R' E₀ ∗ □ (⌜m.health ≠ []⌝ → etcdhttp.healthServeAt s m.health))
    (hReady : ∀ (st : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl : GName),
      {{ Up st false s ρ E₀ γl }}
        (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"ReadyNotify")) (Val #()))
      {{ (rdc : GoChan), RET #rdc; ∃ (γ : ChanNames) (P : IProp GF),
          ownBroadcastChan rdc γ P .Unknown ∗ (P ={⊤}=∗ Up st true s ρ E₀ γl) }})
    (hStop : 0 < sint.Z m.stopAfter → ∀ (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl : GName),
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ Up true true s ρ E₀ γl ∗ £ 1 }}
        (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Stop")) (Val #()))
      {{ RET #(); True }})
    (hServe : ∀ γl, Pl γl → ∀ (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF), ReqOK ρ →
      {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
          zapLoggerOk lg ∗ Up false true s ρ E₀ γl ∗ R' E₀ ∗
          -- (FIT (A) step 2, #81) with auth off, the cluster's KV workload pinned at no restriction
          Pin ∗ Addr }}
        (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve)) (Val #s)) (Val #m.client))
      {{ (err : GoInterface), RET #err; True }})
    -- (#99, helper "http", 2026-12-19) the peer hashKV route's answer contract `Hk` (default: none), its content
    -- implying the network's `hkv` claim (default: `γn` is `memberNet …`, which claims nothing), and its source at
    -- every started member (default: `hkvAnsSrc_trivial`)
    (Hk : HkvAns GF := fun _ _ => iprop(True))
    (HγnHk : ∀ (R : http.HReq) (w : List w8), hkvBodyOk Hk R w ⊢ γn.hkv R w := by hkv_tie_trivial)
    (hSrc : ∀ (s : Loc) (E : apply.AEnv GF) (ρ ρ0 : ReqNames), ReqOK ρ0 → ρ.rd = ρ0.rd →
      srvPeerServeOk s E ρ ⊢ hkvAnsSrc E.γ Hk := by hkv_src_trivial) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
        zapLoggerOk lg ∗ threadTok ∗ configRepr cv d i ∗
        http.httpProtoAtG (Gg := hG.goose_globalGS) m.peer (raftProto (netRh γn)) ∗
        Addr ∗
        Pin ∗
        -- the program's start is over (2026-12-24)
        startOver ∗ R ∗
        MainLogger.nsStepB Bt Pl cv lg (d.members.map peerOf) Γ au ReqOK }}
      (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLogger)) (Val #cv))
        (Val #lg))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hzlg, Htok, #Hcfg, #Hown, Hat, #Hpin, #Hover, HR, HNS⟩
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
  icases Hnp with #Hnp0
  ihave #Hnp := noProxyEnv_intro $$ [$Hnp0 $Hover]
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
  wp_apply (serverConfig.plain wp_serverConfig _ (d.members.map peerOf) lg (by rw [peerOf_names]; exact Hnnd) rfl) $$ []
    as %cfg ⟨%cluster, %M, %pu, %cu, %fgp, %Hsc, #Hclm, #Hsls, #Hpu, #Hcu, #Hfg, #Hfic, #Hfgc, #Hflc, -⟩
  · isplitr
    · iExactEq Hcl; rfl
    iexact Hzlg
  (try wp_auto)
  -- (#99 boot2) `restart := wal.Exist(cfg.WALDir())`: `WALDir()` the dedicated WAL directory
  ihave #Hpcfg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  have Hwne : cfg.DedicatedWALDir' ≠ [] := by
    rw [Hsc.1]; simp [memberCfg]
  ipersist cfg
  ihave #Hcfgf := cfg
  iStructNamed Hcfgf
  wp_apply (wp_WALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) $$ [] as -
  · iframe #
  -- the `NewServer` step: `wal.Exist`, then `NewServer`
  iunfold MainLogger.nsStepB at HNS
  wp_apply HNS $$ [Htok] as %rb HNSW
  · isplitr
    · ipureintro; exact ⟨Hsc.1, Hsc.2.1, Hsc.2.2, by simpa [configOf] using Hwf.checkPeriods.1⟩
    iframe
    iframe #
    isplitr
    · iExactEq Hpu; rfl
    iExactEq Hcu; rfl
  -- (2026-12-27) whether this start will stop its member: decided before `Start`
  obtain ⟨st, hstD⟩ : ∃ st : Bool, st = (!rb && Decidable.decide (0 < sint.Z m.stopAfter)) := ⟨_, rfl⟩
  have hstM : st = true → 0 < sint.Z m.stopAfter := by
    intro h; rw [hstD] at h; exact of_decide_eq_true (Bool.and_eq_true_iff.1 h).2
  (try wp_auto)
  wp_apply HNSW as %srv %err Hres
  icases Hres with (⟨%Herr, Htok⟩ | ⟨%Herr, Htok, %ρ, %E₀, %γl, %Hγn, Hic⟩)
  · -- `NewServer` failed: return
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    (try wp_auto)
    iapply HΦ; itrivial
  subst Herr
  -- (#99 boot2) `if restart && c.InitialCorruptCheck { if err := s.CorruptionChecker().InitialCheck(); err != nil
  -- { panic } }`
  icases Hic with (⟨%Hrb, Hmb⟩ | Hic)
  focus
    subst Hrb
    (try wp_auto)
  rotate_left
  focus
    iunfold srvInitCheckOk at Hic
    icases Hic with ⟨%cc, %Ric, #Hccf, #Hict, HRic, HQic⟩
    cases rb
    focus
      iapply fupd_wp
      imod HQic $$ HRic with Hmb
      imodintro
      (try wp_auto)
    rotate_left
    focus
      rcases hic : d.cfg.initialCorruptCheck with _ | _
      focus
        iapply fupd_wp
        imod HQic $$ HRic with Hmb
        imodintro
        try simp only [configOf, hic]
        (try wp_auto)
      rotate_left
      focus
        try simp only [configOf, hic]
        (try wp_auto)
        -- the check runs: `s.CorruptionChecker().InitialCheck()` returns `nil`
        wp_apply (wp_CorruptionChecker srv (GoInterface.ok cc)) $$ []
        · iframe #
        (try wp_auto)
        -- (#99 boot7) the check lends the main thread's level 0 (held here: before `Start`, `NewServer` gave
        -- the thread token back), the storage lock's reader slot
        icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨H0, Htf⟩
        wp_apply Hict $$ [H0 HRic] as %e ⟨%He, H0, HRic⟩
        · iframe H0 HRic
        ihave Htok := (threadTok_level0 (GF := GF)).2 $$ [H0 Htf]
        · iframe H0 Htf
        iapply fupd_wp
        imod HQic $$ HRic with Hmb
        imodintro
        subst He
        (try wp_auto)
  all_goals (
  obtain ⟨Hcg, HPl⟩ := Hγn
  -- `s.Start()`, which also gives the peer handler's server's resources
  (try wp_auto)
  wp_apply (hStart st hstM srv ρ E₀ γl) $$ [Hmb Htok] as ⟨Hup, %τ', #Hnm', Hsr⟩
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
  icases hReq st srv ρ E₀ γl $$ Hup with ⟨Hup, Hlg, %onr, %Er, %ρr, %Hρr, #Hreq, #Hpso⟩
  -- (#85 h39) the thread bound `2 ^ 29` from the dist line's `2 ^ 28` (`ThreadBoundLe.pow_succ`), `srvLevels`, and the
  -- directory's distinct hosts (`dirD_ok`)
  ihave #Hsrc := hSrc srv Er ρr ρ Hcg Hρr $$ Hpso
  wp_apply (wp_NewPeerHandler_dist HLv lg srv γn idm τ' onr Er ρr m.peer (by rw [Hγndir]; exact (dirD_ok Hwf).2.1)
      (by rw [Hγndir]; exact Hdir) (by rw [HγnN]; exact Hlans) Hmux Hk HγnHk) $$ [Hlg] as %h ⟨Hh, Hlg⟩
  · isplitr
    · iexact Hzlg
    isplitr
    · iexact Hnm'
    isplitr
    · iexact Hreq
    isplitr
    · iexact Hpso
    isplitl [Hlg]
    · iexact Hlg
    iexact Hsrc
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
  -- the health endpoints, at an address of their own if the member has one
  ipersist c
  ihave #Hcfl := c
  iStructNamed Hcfl
  ipersist lg
  ipersist s
  iapply wp_ncfupd _ _ rfl
  iapply ncfupd_wand
  isplitl [Hup HR]
  · iapply (hHealth st hstM srv ρ E₀ γl Hcg HPl)
    iframe Hup HR
    solve_pkg_init
  iintro ⟨Hup, HR, #Hhv⟩
  -- after it: `hl`, `nil` or a listener the member may close; or the listen failed and the program returns
  wp_join (Q := fun v => iprop((⌜v = executeVal⌝ ∗ ∃ hv ev : GoInterface, hl_ptr ↦ hv ∗ err_ptr ↦ ev ∗
      (⌜hv = GoInterface.nil⌝ ∨ netListenerClosable (hG := hG) hv m.health)) ∨ ⌜v = returnVal #()⌝))
    at (if: _ then _ else _) with [hl err] as Hj
  · by_cases hh : m.health = []
    · simp only [hh, _root_.decide_true, Bool.not_true]
      wp_auto
      ileft
      isplitr
      · ipureintro; rfl
      iexists _, _
      iframe hl err
      ileft; ipureintro; rfl
    simp only [hh, _root_.decide_false, Bool.not_false]
    wp_auto
    ihave #Hsv := Hhv $$ []
    · ipureintro; exact hh
    ihave #Hsv' := Hsv
    iunfold etcdhttp.healthServeAt at Hsv'
    icases Hsv' with ⟨%Ph, %Eh', %ρh', %γrh, %flh, %nvh, %ch, %Frh, -, #Hah, -⟩
    wp_apply (wp_Listen_httpProtoAtG wp_ListenProto go!"tcp" m.health Ph) $$ [] as %hln %hlerr Hl
    · (try iframe HnetPk)
      isplitr
      · ipureintro; rfl
      iexact Hah
    icases Hl with (⟨%Hle, Hlo⟩ | %Hle)
    rotate_left
    · cases hlerr with
      | nil => exact absurd rfl Hle
      | ok ei => ?_
      wp_auto
      iright; ipureintro; rfl
    subst Hle
    wp_auto
    have hNSM := http.NewServeMux_ok (GF := GF)
    unfold http.NewServeMux_spec at hNSM
    wp_apply hNSM $$ [] as %mux Hmx
    wp_apply (etcdhttp.wp_HandleHealth_at wp_HandleHealth HLv Hmux lg mux srv m.health) $$ [Hmx] as Hmx
    · iframe Hmx; iframe #
    (try wp_auto)
    -- the listener shared: the goroutine serves it, this thread may close it
    iapply fupd_wp
    imod (netListenerOpen_share ⊤ hln m.health) $$ Hlo with ⟨Hlo, #Hclo⟩
    imodintro
    wp_apply wp_fork $$ [Hlo Hmx]
    · (try wp_auto)
      wp_apply (etcdhttp.wp_ServeHealth_shared hln mux m.health) $$ [Hlo Hmx] as %herr -
      · iframe Hlo Hmx
      ipureintro; exact isPanic_intoVal herr
    (try wp_auto)
    ileft
    isplitr
    · ipureintro; rfl
    iexists _, _
    iframe hl err
    iright; iexact Hclo
  icases Hj with (⟨%hvh, %hv, %ev, hl, err, #Hclo⟩ | %hvh)
  all_goals subst hvh
  rotate_left
  · wp_auto
    iapply HΦ; itrivial
  (try wp_auto)
  -- `<-s.ReadyNotify()`
  wp_apply (hReady st srv ρ E₀ γl) $$ [Hup] as %rdc ⟨%γrd, %P, #Hbc, Hready⟩
  · iexact Hup
  ihave #Hich := ownBroadcastChan_is_chan _ _ _ _ $$ Hbc
  wp_apply_core chan.wp_receive (V := Unit) rdc γrd $$ Hich
  iintro ⟨-, -, -, -⟩
  iapply broadcast_chan_receive _ _ _ _ _ $$ Hbc
  iintro ⟨Hpub, -⟩
  iapply fupd_wp
  imod Hready $$ Hpub with Hup
  imodintro
  (try wp_auto)
  -- `if !restart && c.StopAfter > 0`: the graceful stop (nothing to do at a restart)
  have hE : decide (sint.Z (W64 0) < sint.Z m.stopAfter) = decide (0 < sint.Z m.stopAfter) := by
    congr 1
  first
  | fail_if_success (simp only [hE])
  | (simp only [hE]
     by_cases hst : 0 < sint.Z m.stopAfter
     focus
       obtain rfl : st = true := by rw [hstD]; simp [hst]
       simp only [hst, _root_.decide_true]
       wp_pure_lc Hlc
       (try wp_auto)
       wp_apply wp_Sleep
       (try wp_auto)
       cases hv with
       | nil =>
         (try wp_auto)
         wp_apply (hStop hst srv ρ E₀ γl) $$ [Hup Hlc]
         · iframe Hup Hlc
         (try wp_auto)
         iapply HΦ; itrivial
       | ok hi =>
         (try wp_auto)
         ihave #Hcl' : netListenerClosable (hG := hG) (GoInterface.ok hi) m.health $$ []
         · icases Hclo with (%h | Hclo)
           · cases h
           iexact Hclo
         wp_apply (wp_Close_closable wp_Close (GoInterface.ok hi) hi rfl m.health) $$ Hcl' as %cerr -
         (try wp_auto)
         wp_apply (hStop hst srv ρ E₀ γl) $$ [Hup Hlc]
         · iframe Hup Hlc
         (try wp_auto)
         iapply HΦ; itrivial
     simp only [hst, _root_.decide_false]
     (try wp_auto))
  -- `etcdstart.Serve(s, c.Client)`: the `Serve` step, of a member that will not be stopped
  obtain rfl : st = false := by rw [hstD]; first | rfl | simp [hst]
  wp_apply (hServe γl HPl srv ρ E₀ Hcg) $$ [Hup HR Hat] as %serr -
  · isplitr
    · iexact Hzlg
    isplitl [Hup]
    · iexact Hup
    iframe HR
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
  iexact HF)

/-- **`MainLogger`'s run over a built row `Bt`** for the crash-aware member `memberUpAt`, started by the
law `hStart` at `Bt`. `stop`: the member's program may stop it (`hstop`), at a start whose stop request does not carry the
WAL's stop claim (`hw`). Whether this start will (`st`) is known before `Start`, whose law is asked at either. -/
theorem MainLogger.wp_proofRunB {au wt : Bool} (stop : Bool)
    (wp_proxyEnvSet : proxyEnvSet.spec (GF := GF) (hG := hG))
    (wp_inCluster : inCluster.spec (GF := GF) (hG := hG))
    (wp_serverConfig : serverConfig.spec (GF := GF) (hG := hG))
    (wp_WALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (wp_CorruptionChecker : EtcdServer.CorruptionChecker.spec (GF := GF) (hG := hG))
    (wp_ListenProto : net.Listen.specProto (GF := GF) (hG := hG))
    (wp_NewPeerHandler_dist : NewPeerHandler_dist.spec (GF := GF) (hG := hG))
    (wp_PeerServe_dist : PeerServe_dist.specG (GF := GF) (hG := hG))
    (wp_holdForever : holdForever.spec (GF := GF) (hG := hG))
    (wp_HandleHealth : etcdhttp.HandleHealth.spec (GF := GF) (hG := hG))
    -- (#102 item 6, 2026-12-24) the graceful stop
    (wp_Sleep : time.Sleep.spec (GF := GF) (hG := hG))
    (wp_Close : net.Listener.Close.spec (GF := GF) (hG := hG))
    (wp_Stop : EtcdServer.Stop.spec (GF := GF) (hG := hG))
    [π : NetProtoGS] [ThreadBoundLe GF (2 ^ 28)] (HLv : srvLevels (GF := GF))
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") (K : Bool) (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF)
    (Pl : GName → Prop) (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc)
    (d : Deployment) (i : Nat) (m : Member) (γ : SrvRaft) (γn : NetNames GF) (idm : w64) (lm : lease.Mode)
    (Γ : DistView) (high : List EntryModel) (R : IProp GF) (R' : apply.AEnv GF → IProp GF) (HγnN : γn.N = srvNet γ) (Hγndir : γn.dir = dirD d) (Hlans : γ.lans = true)
    (Hwf : d.WellFormed) (Hm : d.members[i]? = some m) (Hdir : go!"http://" ++ m.peer ∈ dirD d idm)
    (df : Option (Loc → apply.AEnv GF → IProp GF) := none) (pub : Bool := decide (lm ≠ .none))
    (Addr : IProp GF := etcdAddrAt (Gg := hG.goose_globalGS) m.client Γ idm)
    (ReqOK : ReqNames → Prop := fun ρ => kvServeCongr au ρ Γ)
    (hStart : ∀ st : Bool, (st = true → stop = true) →
      MainLogger.startBAt (GF := GF) (hG := hG) au Bt K lg γn idm lm high df pub wt st)
    (hstop : 0 < sint.Z m.stopAfter → stop = true) (hw : stop = true → (wt && K) = false)
    (hServe : ∀ γl, Pl γl → MainLogger.serveAt (GF := GF) (hG := hG) au K γl lg m idm lm Γ high R' df pub Addr ReqOK wt)
    -- (#102 item 9) before it is ready, the started member serves its health endpoints if it has an address for them,
    -- and the start's `R` becomes what the `Serve` step takes
    (hHealth : ∀ st : Bool, (st = true → stop = true) →
      ∀ (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl : GName), ReqOK ρ → Pl γl →
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ memberUpAt au K s ρ E₀ lg γn idm lm γl false high (df := df) (pub := pub) (wt := wt) (stop := st) ∗ R ⊢ |NC={⊤}=>
        memberUpAt au K s ρ E₀ lg γn idm lm γl false high (df := df) (pub := pub) (wt := wt) (stop := st) ∗ R' E₀ ∗
          □ (⌜m.health ≠ []⌝ → etcdhttp.healthServeAt s m.health))
    -- (#99, helper "http", 2026-12-19) the peer hashKV route's answer contract `Hk` (default: none), its content
    -- implying the network's `hkv` claim (default: `γn` is `memberNet …`, which claims nothing), and its source at
    -- every started member (default: `hkvAnsSrc_trivial`)
    (Hk : HkvAns GF := fun _ _ => iprop(True))
    (HγnHk : ∀ (R : http.HReq) (w : List w8), hkvBodyOk Hk R w ⊢ γn.hkv R w := by hkv_tie_trivial)
    (hSrc : ∀ (s : Loc) (E : apply.AEnv GF) (ρ ρ0 : ReqNames), ReqOK ρ0 → ρ.rd = ρ0.rd →
      srvPeerServeOk s E ρ ⊢ hkvAnsSrc E.γ Hk := by hkv_src_trivial) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
        zapLoggerOk lg ∗ threadTok ∗ configRepr cv d i ∗
        http.httpProtoAtG (Gg := hG.goose_globalGS) m.peer (raftProto (netRh γn)) ∗
        Addr ∗
        kvWlIs Γ.kv none ∗
        -- the program's start is over (2026-12-24)
        startOver ∗ R ∗
        MainLogger.nsStepB Bt Pl cv lg (d.members.map peerOf) Γ au ReqOK }}
      (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLogger)) (Val #cv))
        (Val #lg))
    {{ RET #(); True }} := by
  refine MainLogger.wp_proofRunU wp_proxyEnvSet wp_inCluster wp_serverConfig wp_WALDir wp_CorruptionChecker wp_ListenProto
    wp_NewPeerHandler_dist wp_PeerServe_dist wp_holdForever wp_HandleHealth wp_Sleep wp_Close HLv Hmux Bt
    (fun st r s ρ E₀ γl => iprop(memberUpAt au K s ρ E₀ lg γn idm lm γl r high (df := df) (pub := pub) (wt := wt)
      (stop := st) ∗ bif r then srvBootApplied ρ else srvReadyBoot s ρ))
    Pl cv lg d i m γ γn idm Γ R R' HγnN Hγndir Hlans Hwf Hm Hdir Addr (kvWlIs Γ.kv none) ReqOK ?_ ?_ ?_ ?_ ?_ ?_ Hk HγnHk hSrc
  · intro st hst s ρ E₀ γl
    iintro %Φ ⟨#Hpkg, Hb, Htok⟩ HΦ
    wp_apply (hStart st (fun h => hstop (hst h)) s ρ E₀ γl) $$ [Hb Htok] as ⟨Hup, ⟨-, #Hrboot⟩, Hs⟩
    · iframe Hb Htok
    iapply HΦ
    simp only [Bool.cond_false]
    iframe Hup Hrboot Hs
  · intro st s ρ E₀ γl
    simp only [Bool.cond_false]
    iintro ⟨Hup, #Hb⟩
    icases memberUpAt_reqRd au K s ρ E₀ lg γn idm lm γl high df pub wt $$ Hup with ⟨Hup, Hlg, Hr⟩
    iframe Hlg Hr
    iintro Hlg
    iframe Hb
    iapply Hup $$ Hlg
  · intro st hst s ρ E₀ γl hr hl
    simp only [Bool.cond_false]
    iintro ⟨#Hpkg, ⟨Hup, #Hb⟩, HR⟩
    iapply ncfupd_wand
    isplitl [Hup HR]
    · iapply (hHealth st (fun h => hstop (hst h)) s ρ E₀ γl hr hl)
      iframe Hpkg Hup HR
    iintro ⟨Hup, HR, #Hh⟩
    iframe Hup HR Hb Hh
  · intro st s ρ E₀ γl
    simp only [Bool.cond_false, Bool.cond_true]
    exact readyForServe au K s ρ E₀ lg γn idm lm γl high df pub wt
  · intro hst s ρ E₀ γl
    simp only [Bool.cond_true]
    iintro %Φ ⟨#Hpkg, ⟨Hup, #Hb⟩, Hlc⟩ HΦ
    iapply (memberUpAt_stop wp_Stop HLv au K wt (hw (hstop hst)) s ρ E₀ lg γn idm lm γl high _ df pub) $$ [Hup Hlc] HΦ
    iframe Hpkg Hup Hb Hlc
  · intro γl hl s ρ E₀ hr
    simp only [Bool.cond_true]
    iintro %Φ ⟨#Hpkg, #Hz, ⟨Hup, -⟩, HR, #Hpin, Hat⟩ HΦ
    iapply (hServe γl hl s ρ E₀ γn hr) $$ [Hup HR Hat] HΦ
    iframe Hpkg Hz Hup HR Hpin Hat

/-! ## The plain member (`MainLogger.lean`): `M` is what `Serve_dist` takes of it, with auth off or on -/

/-- The plain member, before (`r = false`) or after it is ready: one that will be stopped (`stopUp`), or `M`. -/
def plainUp (M : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (st r : Bool) (s : Loc) (ρ : ReqNames)
    (E₀ : apply.AEnv GF) (γl : GName) : IProp GF :=
  iprop((bif st then stopUp s ρ else M s ρ E₀ γl) ∗ bif r then srvBootApplied ρ else srvReadyBoot s ρ)

theorem plainUp_serve (M : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (s : Loc) (ρ : ReqNames)
    (E₀ : apply.AEnv GF) (γl : GName) : plainUp M false true s ρ E₀ γl ⊢ M s ρ E₀ γl := by
  unfold plainUp
  simp only [Bool.cond_false]
  iintro ⟨H, -⟩
  iexact H

theorem plainUp_req (M : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (st : Bool) (s : Loc) (ρ : ReqNames)
    (E₀ : apply.AEnv GF) (γl : GName)
    (h : M s ρ E₀ γl ⊢ (srvLgReader s -∗ M s ρ E₀ γl) ∗ srvLgReader s ∗
      ∃ (on : Bool) (E : apply.AEnv GF) (ρ' : ReqNames), ⌜ρ'.rd = ρ.rd⌝ ∗ isServerReqM on s E ρ' ∗ srvPeerServeOk s E ρ') :
    plainUp M st false s ρ E₀ γl ⊢ (srvLgReader s -∗ plainUp M st false s ρ E₀ γl) ∗ srvLgReader s ∗
      ∃ (on : Bool) (E : apply.AEnv GF) (ρ' : ReqNames), ⌜ρ'.rd = ρ.rd⌝ ∗ isServerReqM on s E ρ' ∗ srvPeerServeOk s E ρ' := by
  unfold plainUp
  have h2 : (bif st then stopUp (GF := GF) s ρ else M s ρ E₀ γl) ⊢
      (srvLgReader s -∗ (bif st then stopUp s ρ else M s ρ E₀ γl)) ∗ srvLgReader s ∗
      ∃ (on : Bool) (E : apply.AEnv GF) (ρ' : ReqNames), ⌜ρ'.rd = ρ.rd⌝ ∗ isServerReqM on s E ρ' ∗ srvPeerServeOk s E ρ' := by
    cases st
    · exact h
    · exact stopUp_req s ρ
  iintro ⟨H, Hb⟩
  icases h2 $$ H with ⟨H, Hlg, HP⟩
  iframe Hlg HP
  iintro Hlg
  iframe Hb
  iapply H $$ Hlg

theorem plainUp_ready (M : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (st : Bool) (s : Loc) (ρ : ReqNames)
    (E₀ : apply.AEnv GF) (γl : GName) :
    {{ plainUp M st false s ρ E₀ γl }}
      (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"ReadyNotify")) (Val #()))
    {{ (rdc : GoChan), RET #rdc; ∃ (γ : ChanNames) (P : IProp GF),
        ownBroadcastChan rdc γ P .Unknown ∗ (P ={⊤}=∗ plainUp M st true s ρ E₀ γl) }} := by
  iintro %Φ Hup HΦ
  iunfold plainUp at Hup
  simp only [Bool.cond_false]
  icases Hup with ⟨H, #Hb⟩
  wp_apply (EtcdServer.ReadyNotify.wp_proofBoot s ρ) $$ [] as %rdc ⟨%γ, %P, #Hc, #HP⟩
  · iexact Hb
  iapply HΦ
  iexists γ, P
  iframe Hc
  iintro Hp
  imod HP $$ Hp with #Hboot
  imodintro
  iunfold plainUp
  simp only [Bool.cond_true]
  iframe H Hboot

theorem plainUp_stop (wp_Stop : EtcdServer.Stop.spec (GF := GF) (hG := hG)) (HLv : srvLevels (GF := GF))
    (M : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl : GName) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ plainUp M true true s ρ E₀ γl ∗ £ 1 }}
      (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Stop")) (Val #()))
    {{ RET #(); True }} := by
  iintro %Φ ⟨#Hpkg, Hup, Hlc⟩ HΦ
  iunfold plainUp at Hup
  simp only [Bool.cond_true]
  icases Hup with ⟨H, #Hb⟩
  iunfold stopUp at H
  icases H with ⟨H, -⟩
  iapply (stopKit_stop wp_Stop HLv s ρ) $$ [H Hlc] HΦ
  iframe Hpkg Hb Hlc H

/-- The health endpoints of a plain member, from its facts `hf` where it serves (`fl`: whether a serializable check may
fail, as those of a member that will be stopped may). -/
theorem plainUp_health (hAlarms : EtcdServer.Alarms.spec (GF := GF) (hG := hG)) (st fl : Bool) (hfl : st = true → fl = true)
    (M : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl : GName)
    (hf : M s ρ E₀ γl ⊢ ∃ (E : apply.AEnv GF) (ρ' : ReqNames),
      etcdhttp.healthReadSrv s E ρ' ρ.rd fl ∗ srvRevokeBuilt s E ∗ srvReqPools s E ρ.rd true) (a : GoString) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      plainUp M st false s ρ E₀ γl ∗ healthAddrPlain fl a ⊢ |==>
      (plainUp M st false s ρ E₀ γl ∗ □ (⌜a ≠ []⌝ → etcdhttp.healthServeAt s a)) := by
  unfold plainUp
  have h2 : (bif st then stopUp (GF := GF) s ρ else M s ρ E₀ γl) ⊢ ∃ (E : apply.AEnv GF) (ρ' : ReqNames),
      etcdhttp.healthReadSrv s E ρ' ρ.rd fl ∗ srvRevokeBuilt s E ∗ srvReqPools s E ρ.rd (!st) := by
    cases st
    · exact hf
    · obtain rfl := hfl rfl
      exact stopUp_health s ρ
  iintro ⟨#Hpkg, ⟨H, Hb⟩, #Ha⟩
  ihave #Hf := h2 $$ H
  icases Hf with ⟨%E, %ρ', #Hhr, #Hrv, #Hrp⟩
  iframe H Hb
  by_cases ha : a = []
  · imodintro; iintro !> %h'; exact absurd ha h'
  imod (healthServeAt_plain hAlarms s E ρ' ρ.rd fl (!st)
    (by intro h; cases st
        · rfl
        · rw [hfl rfl] at h; cases h) a ha) $$ [] with #Hs
  · iframe #
  imodintro; iintro !> -; iexact Hs

set_option maxHeartbeats 1600000 in
/-- **The plain member's run, auth off**: `Bt` is `memberBuiltLK false` with the data directory's record, which its stop
needs. -/
theorem MainLogger.wp_proofRunOff
    (wp_proxyEnvSet : proxyEnvSet.spec (GF := GF) (hG := hG))
    (wp_inCluster : inCluster.spec (GF := GF) (hG := hG))
    (wp_serverConfig : serverConfig.spec (GF := GF) (hG := hG))
    (wp_WALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (wp_CorruptionChecker : EtcdServer.CorruptionChecker.spec (GF := GF) (hG := hG))
    (wp_ListenProto : net.Listen.specProto (GF := GF) (hG := hG))
    (wp_NewPeerHandler_dist : NewPeerHandler_dist.spec (GF := GF) (hG := hG))
    (wp_PeerServe_dist : PeerServe_dist.specG (GF := GF) (hG := hG))
    (wp_holdForever : holdForever.spec (GF := GF) (hG := hG))
    (wp_HandleHealth : etcdhttp.HandleHealth.spec (GF := GF) (hG := hG))
    (wp_Sleep : time.Sleep.spec (GF := GF) (hG := hG))
    (wp_Close : net.Listener.Close.spec (GF := GF) (hG := hG))
    (wp_Stop : EtcdServer.Stop.spec (GF := GF) (hG := hG))
    (wp_Alarms : EtcdServer.Alarms.spec (GF := GF) (hG := hG))
    (wp_Start : EtcdServer.Start.spec (GF := GF) (hG := hG) (pool := true))
    (Hrb48 : receiptBound GF ≤ 2 ^ 48)
    [π : NetProtoGS] [ThreadBoundLe GF (2 ^ 28)] (HLv : srvLevels (GF := GF))
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    (Pl : GName → Prop) (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc)
    (d : Deployment) (i : Nat) (m : Member) (γ : SrvRaft) (γn : NetNames GF) (idm : w64) (lm : lease.Mode)
    (Γ : DistView) (HγnN : γn.N = srvNet γ) (Hγndir : γn.dir = dirD d) (Hlans : γ.lans = true)
    (Hwf : d.WellFormed) (Hm : d.members[i]? = some m) (Hdir : go!"http://" ++ m.peer ∈ dirD d idm)
    (ReqOK : ReqNames → Prop)
    (hServe : ∀ γl, Pl γl → ∀ (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF), ReqOK ρ →
      {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
          zapLoggerOk lg ∗ memberUpL s ρ E₀ lg γn idm lm γl ∗ kvWlIs Γ.kv none ∗
          etcdAddrAt (Gg := hG.goose_globalGS) m.client Γ idm }}
        (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve)) (Val #s)) (Val #m.client))
      {{ (err : GoInterface), RET #err; True }})
    (Hk : HkvAns GF) (HγnHk : ∀ (R : http.HReq) (w : List w8), hkvBodyOk Hk R w ⊢ γn.hkv R w)
    (hSrc : ∀ (s : Loc) (E : apply.AEnv GF) (ρ ρ0 : ReqNames), ReqOK ρ0 → ρ.rd = ρ0.rd →
      srvPeerServeOk s E ρ ⊢ hkvAnsSrc E.γ Hk) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
        zapLoggerOk lg ∗ threadTok ∗ configRepr cv d i ∗
        http.httpProtoAtG (Gg := hG.goose_globalGS) m.peer (raftProto (netRh γn)) ∗
        etcdAddrAt (Gg := hG.goose_globalGS) m.client Γ idm ∗
        kvWlIs Γ.kv none ∗
        -- the program's start is over (2026-12-24)
        startOver ∗ healthAddrPlain m.mayStop m.health ∗
        MainLogger.nsStepB (fun s ρ E₀ γl => iprop(memberBuiltLK false s ρ E₀ lg γn idm (2 ^ 48 - 1) false lm γl ∗ ∃ dd : GoString, srvDataDir s dd))
          Pl cv lg (d.members.map peerOf) Γ false ReqOK }}
      (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLogger)) (Val #cv))
        (Val #lg))
    {{ RET #(); True }} := by
  have HrbN : receiptBound GF ≤ (2 ^ 48 - 1) + 1 := by have := Hrb48; omega
  refine MainLogger.wp_proofRunU wp_proxyEnvSet wp_inCluster wp_serverConfig wp_WALDir wp_CorruptionChecker wp_ListenProto
    wp_NewPeerHandler_dist wp_PeerServe_dist wp_holdForever wp_HandleHealth wp_Sleep wp_Close HLv Hmux _
    (plainUp (fun s ρ E₀ γl => memberUpL s ρ E₀ lg γn idm lm γl))
    Pl cv lg d i m γ γn idm Γ _ (fun _ => iprop(True)) HγnN Hγndir Hlans Hwf Hm Hdir _ (kvWlIs Γ.kv none) ReqOK ?_ ?_ ?_ ?_ ?_ ?_ Hk HγnHk hSrc
  · intro st _ s ρ E₀ γl
    iintro %Φ ⟨#Hpkg, ⟨Hb, #Hdd⟩, Htok⟩ HΦ
    icases memberBuiltLK_split false s ρ E₀ lg γn idm (2 ^ 48 - 1) lm γl $$ Hb with ⟨Hb, -, %τ', #Hnm', Hsr⟩
    wp_apply (wp_Start_builtLK wp_Start false s ρ E₀ lg γn idm (2 ^ 48 - 1) true HrbN lm γl Hrb48 st (fun _ => rfl))
      $$ [Hb Htok] as Hup
    · iframe Hb Htok
      iintro -; iexact Hdd
    iapply HΦ
    isplitl [Hup]
    · unfold plainUp
      simp only [Bool.cond_false]
      iexact Hup
    iexists τ'
    iframe Hnm'
    unfold srvServeSlots
    iexact Hsr
  · intro st s ρ E₀ γl
    exact plainUp_req (fun s ρ E₀ γl => memberUpL s ρ E₀ lg γn idm lm γl) st s ρ E₀ γl
      (memberUpL_reqRd s ρ E₀ lg γn idm lm γl)
  · intro st hst s ρ E₀ γl _ _
    iintro ⟨#Hpkg, Hup, #Ha⟩
    iapply ncfupd_of_fupd
    imod (plainUp_health wp_Alarms st m.mayStop (fun h => by simpa [Member.mayStop] using hst h)
      (fun s ρ E₀ γl => memberUpL s ρ E₀ lg γn idm lm γl) s ρ E₀ γl (memberUpL_health s ρ E₀ lg γn idm lm γl m.mayStop)
      m.health) $$ [Hup]
      with ⟨Hup, #Hh⟩
    · iframe Hpkg Hup Ha
    imodintro
    isplitl [Hup]
    · iexact Hup
    isplitr
    · itrivial
    iexact Hh
  · intro st s ρ E₀ γl
    exact plainUp_ready _ st s ρ E₀ γl
  · intro _ s ρ E₀ γl
    exact plainUp_stop wp_Stop HLv _ s ρ E₀ γl
  · intro γl hl s ρ E₀ hr
    iintro %Φ ⟨#Hpkg, #Hz, Hup, -, #Hpin, #Hat⟩ HΦ
    iapply (hServe γl hl s ρ E₀ hr) $$ [Hup] HΦ
    iframe Hpkg Hz Hpin Hat
    iapply (plainUp_serve (fun s ρ E₀ γl => memberUpL s ρ E₀ lg γn idm lm γl) s ρ E₀ γl) $$ Hup

set_option maxHeartbeats 1600000 in
/-- **The plain member's run, auth on**: the same with `memberBuiltOnL`, what its lease expiry worker and its health
checks need of the auth store (`srvRootAuth`, `authExpiryCap`, no client certificates). -/
theorem MainLogger.wp_proofRunOn
    (hWR : auth.authStore.WithRoot.specOn (GF := GF) (hG := hG))
    (wp_proxyEnvSet : proxyEnvSet.spec (GF := GF) (hG := hG))
    (wp_inCluster : inCluster.spec (GF := GF) (hG := hG))
    (wp_serverConfig : serverConfig.spec (GF := GF) (hG := hG))
    (wp_WALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (wp_CorruptionChecker : EtcdServer.CorruptionChecker.spec (GF := GF) (hG := hG))
    (wp_ListenProto : net.Listen.specProto (GF := GF) (hG := hG))
    (wp_NewPeerHandler_dist : NewPeerHandler_dist.spec (GF := GF) (hG := hG))
    (wp_PeerServe_dist : PeerServe_dist.specG (GF := GF) (hG := hG))
    (wp_holdForever : holdForever.spec (GF := GF) (hG := hG))
    (wp_HandleHealth : etcdhttp.HandleHealth.spec (GF := GF) (hG := hG))
    (wp_Sleep : time.Sleep.spec (GF := GF) (hG := hG))
    (wp_Close : net.Listener.Close.spec (GF := GF) (hG := hG))
    (wp_Stop : EtcdServer.Stop.spec (GF := GF) (hG := hG))
    (wp_Alarms : EtcdServer.Alarms.spec (GF := GF) (hG := hG))
    (wp_Start : EtcdServer.Start.spec (GF := GF) (hG := hG) (pool := true))
    (Hrb48 : receiptBound GF ≤ 2 ^ 48)
    [π : NetProtoGS] [ThreadBoundLe GF (2 ^ 28)] (HLv : srvLevels (GF := GF))
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    (Pl : GName → Prop) (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc)
    (d : Deployment) (i : Nat) (m : Member) (γ : SrvRaft) (γn : NetNames GF) (idm : w64) (lm : lease.Mode)
    (Γ : DistView) (HγnN : γn.N = srvNet γ) (Hγndir : γn.dir = dirD d) (Hlans : γ.lans = true)
    (Hwf : d.WellFormed) (Hm : d.members[i]? = some m) (Hdir : go!"http://" ++ m.peer ∈ dirD d idm)
    (ReqOK : ReqNames → Prop)
    (γa : auth.AuthNames)
    (hServe : ∀ γl, Pl γl → ∀ (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF), ReqOK ρ →
      {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
          zapLoggerOk lg ∗ memberUpOnL s ρ E₀ lg γn idm γa lm γl ∗
          etcdAddrAt (Gg := hG.goose_globalGS) m.client Γ idm }}
        (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve)) (Val #s)) (Val #m.client))
      {{ (err : GoInterface), RET #err; True }})
    (Hk : HkvAns GF) (HγnHk : ∀ (R : http.HReq) (w : List w8), hkvBodyOk Hk R w ⊢ γn.hkv R w)
    (hSrc : ∀ (s : Loc) (E : apply.AEnv GF) (ρ ρ0 : ReqNames), ReqOK ρ0 → ρ.rd = ρ0.rd →
      srvPeerServeOk s E ρ ⊢ hkvAnsSrc E.γ Hk) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
        zapLoggerOk lg ∗ threadTok ∗ configRepr cv d i ∗
        http.httpProtoAtG (Gg := hG.goose_globalGS) m.peer (raftProto (netRh γn)) ∗
        etcdAddrAt (Gg := hG.goose_globalGS) m.client Γ idm ∗
        True ∗
        -- the program's start is over (2026-12-24)
        startOver ∗ healthAddrPlain true m.health ∗
        MainLogger.nsStepB (fun s ρ E₀ γl => iprop(memberBuiltOnL s ρ E₀ lg γn idm (2 ^ 48 - 1) false γa lm γl ∗
            srvRootAuth s γa ∗ authExpiryCap true ρ.kv ∗ srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗
            (∃ dd : GoString, srvDataDir s dd) ∗ ⌜ρ.kv.au = true⌝))
          Pl cv lg (d.members.map peerOf) Γ true ReqOK }}
      (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLogger)) (Val #cv))
        (Val #lg))
    {{ RET #(); True }} := by
  have HrbN : receiptBound GF ≤ (2 ^ 48 - 1) + 1 := by have := Hrb48; omega
  refine MainLogger.wp_proofRunU wp_proxyEnvSet wp_inCluster wp_serverConfig wp_WALDir wp_CorruptionChecker wp_ListenProto
    wp_NewPeerHandler_dist wp_PeerServe_dist wp_holdForever wp_HandleHealth wp_Sleep wp_Close HLv Hmux _
    (fun st r s ρ E₀ γl => iprop(plainUp (fun s ρ E₀ γl => memberUpOnL s ρ E₀ lg γn idm γa lm γl) st r s ρ E₀ γl ∗
      srvRootAuth s γa ∗ srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗ ⌜ρ.kv.au = true⌝))
    Pl cv lg d i m γ γn idm Γ _ (fun _ => iprop(True)) HγnN Hγndir Hlans Hwf Hm Hdir _ iprop(True) ReqOK ?_ ?_ ?_ ?_ ?_ ?_ Hk HγnHk hSrc
  · intro st _ s ρ E₀ γl
    iintro %Φ ⟨#Hpkg, ⟨Hb, #Hrt, #Hcap, #Hcca, #Hdd, %hau⟩, Htok⟩ HΦ
    icases memberBuiltOnL_split s ρ E₀ lg γn idm (2 ^ 48 - 1) γa lm γl $$ Hb with ⟨Hb, -, %τ', #Hnm', Hsr⟩
    wp_apply (wp_Start_builtOnL wp_Start s ρ E₀ lg γn idm (2 ^ 48 - 1) true HrbN γa lm γl Hrb48 hWR st) $$ [Hb Htok] as Hup
    · iframe Hb Hrt Hcap Hdd Hcca Htok
    iapply HΦ
    isplitl [Hup]
    · isplitl [Hup]
      · unfold plainUp
        simp only [Bool.cond_false]
        iexact Hup
      iframe Hrt Hcca
      ipureintro; exact hau
    iexists τ'
    iframe Hnm'
    unfold srvServeSlots
    iexact Hsr
  · intro st s ρ E₀ γl
    iintro ⟨Hup, #Hf⟩
    icases (plainUp_req (fun s ρ E₀ γl => memberUpOnL s ρ E₀ lg γn idm γa lm γl) st s ρ E₀ γl
      (memberUpOnL_reqRd s ρ E₀ lg γn idm γa lm γl)) $$ Hup with ⟨Hup, Hlg, Hr⟩
    iframe Hlg Hr
    iintro Hlg
    iframe Hf
    iapply Hup $$ Hlg
  · intro st _ s ρ E₀ γl _ _
    iintro ⟨#Hpkg, ⟨Hup, #Hrt, #Hcca, %hau⟩, #Ha⟩
    iapply ncfupd_of_fupd
    -- (the member's facts, with those its auth store gives beside it)
    have hf := plainUp_health wp_Alarms st true (fun _ => rfl)
      (fun s ρ E₀ γl => iprop(memberUpOnL s ρ E₀ lg γn idm γa lm γl ∗ srvRootAuth s γa ∗
        srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false)) s ρ E₀ γl (memberUpOnL_health s ρ E₀ lg γn idm γa lm γl hau)
      m.health
    imod hf $$ [Hup] with ⟨Hup, #Hh⟩
    · iframe Hpkg Ha
      unfold plainUp
      cases st <;> simp only [Bool.cond_false, Bool.cond_true]
      · icases Hup with ⟨Hup, Hb⟩
        iframe Hup Hb Hrt Hcca
      · iexact Hup
    ihave Hup : plainUp (fun s ρ E₀ γl => memberUpOnL (GF := GF) s ρ E₀ lg γn idm γa lm γl) st false s ρ E₀ γl $$ [Hup]
    · unfold plainUp
      cases st <;> simp only [Bool.cond_false, Bool.cond_true]
      · icases Hup with ⟨⟨Hup, -⟩, Hb⟩
        iframe Hup Hb
      · iexact Hup
    imodintro
    isplitl [Hup]
    · iframe Hup Hrt Hcca
      ipureintro; exact hau
    isplitr
    · itrivial
    iexact Hh
  · intro st s ρ E₀ γl
    iintro %Φ ⟨Hup, #Hf⟩ HΦ
    wp_apply (plainUp_ready (fun s ρ E₀ γl => memberUpOnL s ρ E₀ lg γn idm γa lm γl) st s ρ E₀ γl) $$ Hup
      as %rdc ⟨%γ', %P, #Hc, Hr⟩
    iapply HΦ
    iexists γ', P
    iframe Hc
    iintro Hp
    imod Hr $$ Hp with Hup
    imodintro
    iframe Hup Hf
  · intro _ s ρ E₀ γl
    iintro %Φ ⟨#Hpkg, ⟨Hup, -⟩, Hlc⟩ HΦ
    iapply (plainUp_stop wp_Stop HLv (fun s ρ E₀ γl => memberUpOnL s ρ E₀ lg γn idm γa lm γl) s ρ E₀ γl) $$ [Hup Hlc] HΦ
    iframe Hpkg Hup Hlc
  · intro γl hl s ρ E₀ hr
    iintro %Φ ⟨#Hpkg, #Hz, ⟨Hup, -⟩, -, -, #Hat⟩ HΦ
    iapply (hServe γl hl s ρ E₀ hr) $$ [Hup] HΦ
    iframe Hpkg Hz Hat
    iapply (plainUp_serve (fun s ρ E₀ γl => memberUpOnL s ρ E₀ lg γn idm γa lm γl) s ρ E₀ γl) $$ Hup

end proof

end server
end etcd_dist
end EtcdGrove
end Perennial

end
