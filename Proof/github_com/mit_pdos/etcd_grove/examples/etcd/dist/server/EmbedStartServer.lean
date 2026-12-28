/-
**`StartEtcd`'s server for a member of the deployment** (`embed/StartServer.lean`'s contracts from `NewServer`'s step; p2-su-start, 2026-12-24;
Lean-first, no Rocq counterpart).

* `nsStepE_memberAsk`: `isMemberInitialized`'s reads, from the step `server.nsStepE`: when the member is initialized, `NewServer` may be called without
  the initial cluster, else with it.
* `newServerAt_ok`: `NewServer`'s contract `embed.newServerOk` at a server configuration of the member.
* `srvCfgIs_embed`: the configuration `StartEtcd` builds (`embedSrvCfg`) is one; `srvCfgIs_serverCfg`: so is it once `StartEtcd`
  has filled in the TLS versions (`embed.serverCfg`), as `embed.serverOk` has it.
* `startBAt_start`: `Start`'s, from the start law of the built row.
Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.NewServerStep
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.SrvCfgEmbed
public import Proof.go_etcd_io.etcd.server.v3.embed.StartServer
public import Proof.go_etcd_io.etcd.server.v3.embed.StartReady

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

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- See the file header. -/
theorem nsStepE_memberAsk (Er : GoInterface → IProp GF) (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (Pl : GName → Prop)
    (cv : server.Config) (lg : Loc) (pl : List server.Peer) (ReqOK : ReqNames → Prop) :
    nsStepE (hG := hG) Er Bt Pl cv lg pl ReqOK ∗ noProxyEnv (hG := hG) ∗ threadTok ⊢
      embed.memberAsk lg (memberWalDir cv) (fun rb => newServerAt Er Bt Pl cv lg pl ReqOK true rb)
        (newServerAt Er Bt Pl cv lg pl ReqOK false true) := by
  iintro ⟨H, Hnp, Htok⟩
  iunfold nsStepE at H
  ihave H := H $$ Hnp Htok
  iunfold unsavedStep at H
  iunfold embed.memberAsk
  iexact H

/-- See the file header. `G`: what the caller makes of the built row, with what it has. -/
theorem newServerAt_ok (Er : GoInterface → IProp GF) (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (Pl : GName → Prop)
    (cv : server.Config) (lg : Loc) (pl : List server.Peer) (ReqOK : ReqNames → Prop) (im rb : Bool) (G : Loc → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    newServerAt (hG := hG) Er Bt Pl cv lg pl ReqOK im rb ∗ srvCfgIs cv lg pl im cfg ∗
      (∀ (srv : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl : GName), ⌜ReqOK ρ ∧ Pl γl⌝ -∗ Bt srv ρ E₀ γl ={⊤}=∗ G srv) ⊢
      embed.newServerOk Er G rb cfg := by
  iintro ⟨H, #Hcfg, HG⟩
  iunfold embed.newServerOk
  iintro %Φ HΦ
  iunfold newServerAt at H
  iapply wp_fupd
  iapply H $$ Hcfg
  iintro %srv %err Hr
  icases Hr with (Hr | ⟨%he, Ht, %ρ, %E₀, %γl, %hc, Hb⟩)
  · imodintro
    iapply HΦ
    ileft; iexact Hr
  icases Hb with (⟨%hrb, Hb⟩ | Hb)
  · imod HG $$ %srv %ρ %E₀ %γl %hc Hb with HG
    imodintro
    iapply HΦ
    iright
    iframe Ht
    isplitr
    · ipureintro; exact he
    ileft
    iframe HG
    ipureintro; exact hrb
  imodintro
  iapply HΦ
  iright
  iframe Ht
  isplitr
  · ipureintro; exact he
  iright
  iapply srvInitCheckOk_mono_upd srv _ _
  iframe Hb
  iintro Hb
  iapply HG $$ %srv %ρ %E₀ %γl %hc Hb

/-- **The configuration `StartEtcd` gives `NewServer` is a server configuration of the member** (`embedSrvCfg_at` with its rows): of the validated
configuration `e` that etcd's main builds for `c`, with the initial cluster and its token (`im`), or neither. -/
theorem srvCfgIs_embed (c : server.Config) (ps : List server.Peer) (r : ParsedRefs) (fgp : Loc)
    (e : go_etcd_io.etcd.server.v3.embed.Config)
    (he : embed.sameButLogging { embedCfg c ps r with ServerFeatureGate' := gateI fgp } e) (cluster : Loc) (token freelist : GoString)
    (im bch : Bool) (hf : fgp ≠ null) (hc : 0 ≤ sint.Z c.CorruptCheckTime') (hep : r.endpoints.len = W64 0) :
    srvCfgCluster c ps im cluster token ∗ r.advertisePeer ↦*□ [httpURL c.Peer'] ∗ r.advertiseClient ↦*□ [httpURL c.Client'] ∗
      isFeatureGate (gateI fgp) ∗ featureIs (gateI fgp) go!"CompactHashCheck" bch ∗ featureIs (gateI fgp) go!"LeaseCheckpoint" false ⊢
    srvCfgIs (GF := GF) c e.logger' ps im (embedSrvCfg e cluster token c.Retention' freelist go!"") := by
  iintro ⟨#Hcl, #Hpu, #Hcu, #Hg, #Hh, #Hl⟩
  iunfold srvCfgIs
  iexists SrvCfgOpts.ofEmbed e freelist, cluster, token, r.advertisePeer, r.advertiseClient, fgp, bch
  iframe Hcl Hpu Hcu Hg Hh Hl
  ipureintro
  exact ⟨embedSrvCfg_at c ps r (gateI fgp) e he cluster token freelist, SrvCfgOpts.ofEmbed_ok c ps r (gateI fgp) e he freelist hep, hf, hc⟩

/-- **The configuration of `embed.serverOk` is a server configuration of the member**: `srvCfgIs_embed`'s, with the TLS versions that `StartEtcd` fills
in, which a member without TLS does not read, and the token of `PeerURLsMapAndToken`, or none. -/
theorem srvCfgIs_serverCfg (c : server.Config) (ps : List server.Peer) (r : ParsedRefs) (fgp : Loc)
    (e : go_etcd_io.etcd.server.v3.embed.Config)
    (he : embed.sameButLogging { embedCfg c ps r with ServerFeatureGate' := gateI fgp } e) (d : embed.StartIn) (hret : d.ret = c.Retention')
    (cluster : Loc) (im bch : Bool) (hf : fgp ≠ null) (hc : 0 ≤ sint.Z c.CorruptCheckTime') (hep : r.endpoints.len = W64 0) :
    srvCfgCluster c ps im cluster (if im then e.InitialClusterToken' else go!"") ∗ r.advertisePeer ↦*□ [httpURL c.Peer'] ∗
      r.advertiseClient ↦*□ [httpURL c.Client'] ∗
      isFeatureGate (gateI fgp) ∗ featureIs (gateI fgp) go!"CompactHashCheck" bch ∗ featureIs (gateI fgp) go!"LeaseCheckpoint" false ⊢
    srvCfgIs (GF := GF) c e.logger' ps im (embed.serverCfg d e im cluster) := by
  iintro ⟨#Hcl, #Hpu, #Hcu, #Hg, #Hh, #Hl⟩
  iunfold srvCfgIs
  iexists { SrvCfgOpts.ofEmbed e (if e.BackendFreelistType' = go!"array" then go!"array" else go!"hashmap") with
      peerTLS := { e.PeerTLSInfo' with LocalAddr' := go!"", MinVersion' := d.vn, MaxVersion' := d.vx } },
    cluster, (if im then e.InitialClusterToken' else go!""), r.advertisePeer, r.advertiseClient, fgp, bch
  iframe Hcl Hpu Hcu Hg Hh Hl
  ipureintro
  have h1 := embedSrvCfg_at c ps r (gateI fgp) e he cluster (if im then e.InitialClusterToken' else go!"")
    (if e.BackendFreelistType' = go!"array" then go!"array" else go!"hashmap")
  have h2 := SrvCfgOpts.ofEmbed_ok c ps r (gateI fgp) e he
    (if e.BackendFreelistType' = go!"array" then go!"array" else go!"hashmap") hep
  refine ⟨?_, ⟨h2.noDiscovery, h2.noTLS, h2.mode, ⟨h2.noTLSN.1, h2.noTLSN.2.1, h2.noTLSN.2.2.1, rfl, h2.noTLSN.2.2.2.2⟩⟩, hf, hc⟩
  unfold embed.serverCfg
  rw [hret]
  exact congrArg (fun x : go_etcd_io.etcd.server.v3.config.ServerConfig =>
    { x with PeerTLSInfo' := { x.PeerTLSInfo' with MinVersion' := d.vn, MaxVersion' := d.vx } }) h1

/-- **`e.Server.Start()`**, from the start law at the built row `Bt`: the started member, for `embed.startServer.law`'s `hStart`. -/
theorem startBAt_start (au : Bool) (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (K : Bool) (lg : Loc) (γn : NetNames GF) (idm : w64)
    (lm : lease.Mode) (high : List EntryModel) (df : Option (Loc → apply.AEnv GF → IProp GF)) (pub wt : Bool) (P : ReqNames → GName → Prop)
    (h : MainLogger.startBAt (GF := GF) (hG := hG) au Bt K lg γn idm lm high df pub wt) (srv : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        (∃ (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl : GName), ⌜P ρ γl⌝ ∗ Bt srv ρ E₀ γl) ∗ threadTok }}
      (App (Val (srv @!! go.GoType.PointerType EtcdServer.ty @!! go!"Start")) (Val #()))
    {{ RET #(); ∃ (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl : GName), ⌜P ρ γl⌝ ∗
        memberUpAt au K srv ρ E₀ lg γn idm lm γl false high (df := df) (pub := pub) (wt := wt) ∗ (srvReadyRecv srv ∗ srvReadyBoot srv ρ) ∗
        ∃ τ : SrvTr GF, srvNetMember γn srv idm τ ∗ srvServeSlots γn τ }} := by
  iintro %Φ ⟨#Hpkg, ⟨%ρ, %E₀, %γl, %hP, Hb⟩, Htok⟩ HΦ
  iapply h srv ρ E₀ γl $$ [Hb Htok]
  · iframe Hpkg Hb Htok
  inext
  iintro H
  iapply HΦ
  iexists ρ, E₀, γl
  iframe H
  ipureintro; exact hP

/-- **The thread token is back after `Start`**, in the started member: `startHandler` borrows its level `1` (`embed.Etcd.startHandler.spec`). -/
theorem memberUpAt_tok (au K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF) (idm : w64) (lm : lease.Mode)
    (γl : GName) (ready : Bool) (high : List EntryModel) (df : Option (Loc → apply.AEnv GF → IProp GF)) (pub wt : Bool) :
    memberUpAt au K s ρ E₀ lg γn idm lm γl ready high (df := df) (pub := pub) (wt := wt) ⊢
      threadTok ∗ (threadTok -∗ memberUpAt au K s ρ E₀ lg γn idm lm γl ready high (df := df) (pub := pub) (wt := wt)) := by
  iintro Hup
  iunfold memberUpAt at Hup
  icases Hup with ⟨%E, %cfg, %γw, %HE, #Hpool, #Hvp, #Hrs, #Hcvo, #Hreq, #Hrd, Hauth, Hgo, Hrest⟩
  iunfold srvGoRes at Hgo
  icases Hgo with ⟨Hwg, Htok⟩
  iframe Htok
  iintro Htok
  iunfold memberUpAt
  iexists E, cfg, γw
  isplitr
  · ipureintro; exact HE
  iframe Hpool Hvp Hrs Hcvo Hreq Hrd Hauth Hrest
  iunfold srvGoRes
  iframe Hwg Htok

end server
end etcd_dist
end EtcdGrove
end Perennial
