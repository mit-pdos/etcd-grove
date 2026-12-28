/-
**`StartEtcd`'s member, from the member-level laws** (p2-su-start, 2026-12-25; Lean-first, no Rocq counterpart): `etcdmain.memberStart.law`,
the open law under `etcdmain.startEtcd` (`etcdmain/StartEtcdDefs.lean`), at the command line `mainArgs` of a deployment's member, and the start of
its server. For any realization `I` of the member's disk, over its laws (2) `boot`, (4) `newServer.lawE` and (6) `start`.

* `memberFm`: what the member's proof takes besides what etcd's main gives. Each of its rows says where a deployment has it.
* `MemberDiskI.memberStart_of_lawE`: the law. The data directory goes back to the member's disk, and the member's ghost boot runs, at the first program
  step of `wal.Exist` (`memberGenL_boot`); until then a crash finds the disk with the directory lent (`memberGenL_crash`).
* `memberBuiltRow`, `memberStartedRow`: the `G` and the `U` of `embed.StartEtcd`; `MemberDiskI.start_of_built` is its `hStart`.
* `memberStartedRow_runs`, `serving_runs`: its `hW` and `startEtcd`'s, for a `W` that keeps `serverRuns`; `errReadable_ne_nil`: its `hEr`.
Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeInst
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.DirLend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.EmbedStartServerLaw
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.StartArgs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AddrPlain
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.StartEtcdDefs
public import Spec.errors.ErrReadable

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3200000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section ask
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `isMemberInitialized`'s reads, both answers weakened under a persistent `P`. -/
theorem embed.memberAsk_mono (lg : Loc) (dir : GoString) (P : IProp GF) [Persistent P] (A A' : Bool → IProp GF) (B B' : IProp GF)
    (hA : ∀ rb, P ∗ A rb ⊢ A' rb) (hB : P ∗ B ⊢ B') :
    P ∗ embed.memberAsk lg dir A B ⊢ embed.memberAsk lg dir A' B' := by
  iintro ⟨#HP, H⟩
  iunfold embed.memberAsk at H
  iunfold embed.memberAsk
  iintro %Φ HΦ
  iapply H
  iintro %rb HA
  iapply HΦ
  isplit
  · iapply hA rb
    isplitr
    · iexact HP
    icases HA with ⟨HA, -⟩
    iexact HA
  iintro %hrb %Φu HΦu
  icases HA with ⟨-, HA⟩
  iapply HA $$ %hrb
  iintro %u %e HA
  iapply HΦu
  isplit
  · iapply hA true
    isplitr
    · iexact HP
    icases HA with ⟨HA, -⟩
    iexact HA
  iintro %hu
  iapply hB
  isplitr
  · iexact HP
  icases HA with ⟨-, HA⟩
  iapply HA $$ %hu

/-- An update at `wal.Exist`'s first step, where the machine has not crashed. -/
theorem embed.memberAsk_step (lg : Loc) (dir : GoString) (P : IProp GF) (A : Bool → IProp GF) (B : IProp GF)
    (h : P ∗ notCrashed ⊢ |={⊤}=> notCrashed ∗ embed.memberAsk lg dir A B) : P ⊢ embed.memberAsk lg dir A B := by
  iintro HP
  iunfold embed.memberAsk
  iintro %Φ HΦ
  iapply (wp_notCrashed_acc _ _ rfl)
  iintro Hnc
  imod h $$ [$HP $Hnc] with ⟨Hnc, H⟩
  imodintro
  iframe Hnc
  iunfold embed.memberAsk at H
  iapply H $$ HΦ

/-- An error that can be read is not nil: `embed.StartEtcd`'s `hEr` at `Er := errReadable`. -/
theorem errReadable_ne_nil (err : GoInterface) : errReadable (GF := GF) err ⊢ ⌜err ≠ GoInterface.nil⌝ := by
  cases err with
  | nil => exact false_elim
  | ok e => iintro -; ipureintro; simp

end ask

namespace etcd_dist

open Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

/-! ## The initial cluster and the command line -/

section pure
variable [GooseExts]

/-- The entries of `--initial-cluster` for the peers `ps`. -/
def clusterEntries (ps : List server.Peer) : List (GoString × GoString) := ps.map fun p => (p.Name', go!"http://" ++ p.Addr')

theorem clusterEntries_at (ps : List server.Peer) (hnd : (ps.map (·.Name')).Nodup) (p : server.Peer) (hp : p ∈ ps) :
    types.urlsAt (clusterEntries ps) p.Name' = [go!"http://" ++ p.Addr'] ∧ iuP ps p.Name' = [httpURL p.Addr'] := by
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    unfold types.urlsAt clusterEntries iuP at ih ⊢
    simp only [List.map_cons, List.filter_cons, List.find?_cons]
    rcases List.mem_cons.1 hp with rfl | hq
    · have h0 : (qs.map fun p => (p.Name', go!"http://" ++ p.Addr')).filter (fun e => decide (e.1 = p.Name')) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
        simp only [decide_eq_true_eq]
        intro hc
        exact hnd.1 (hc ▸ List.mem_map_of_mem hx)
      simp only [decide_true, ↓reduceIte, List.map_cons, h0, List.map_nil]
      refine ⟨?_, ?_⟩ <;> first | rfl | trivial
    · have hne : q.Name' ≠ p.Name' := fun hc => hnd.1 (hc ▸ List.mem_map_of_mem hq)
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 hq

/-- No end of `Validate`'s default cluster text is an address of the net extension. -/
theorem defaultCluster_noAddr : ∀ n < 30, Net.addrOk ((go!"default=http://localhost:2380" : GoString).drop n) = false := by
  decide +kernel

/-- The cluster text of peers with valid addresses is not the default one, which `Validate` would replace. -/
theorem clusterText_ne_default (ps : List server.Peer) (hpa : ∀ p ∈ ps, Net.addrOk p.Addr' = true) :
    clusterText ps ≠ go!"default=http://localhost:2380" := by
  intro h
  rcases List.eq_nil_or_concat ps with rfl | ⟨qs, p, rfl⟩
  · exact absurd h.symm (List.cons_ne_nil _ _)
  rw [List.concat_eq_append] at h hpa
  have hsuf : p.Addr' <:+ clusterText (qs ++ [p]) := by
    have hone : ∀ q : server.Peer, q.Addr' <:+ types.entryStr (q.Name', go!"http://" ++ q.Addr') := fun q =>
      ⟨q.Name' ++ go!"=" ++ go!"http://", by simp [types.entryStr, List.append_assoc]⟩
    clear h hpa
    unfold clusterText
    induction qs with
    | nil => simpa [types.clusterStr_single] using hone p
    | cons q qs ih =>
      cases qs with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.map_cons, List.map_nil] at ih ⊢
        rw [types.clusterStr_cons]
        exact ih.trans ((List.suffix_cons _ _).trans (List.suffix_append _ _))
      | cons r rs =>
        simp only [List.cons_append, List.map_cons] at ih ⊢
        rw [types.clusterStr_cons]
        exact ih.trans ((List.suffix_cons _ _).trans (List.suffix_append _ _))
  rw [h] at hsuf
  obtain ⟨a, ha⟩ := hsuf
  have hl : a.length < 30 := by
    have := congrArg List.length ha
    rw [List.length_append] at this
    have h29 : (go!"default=http://localhost:2380" : GoString).length = 29 := rfl
    omega
  have h1 := defaultCluster_noAddr _ hl
  rw [← ha, List.drop_left, hpa p (List.mem_append_right _ (List.mem_singleton.2 rfl))] at h1
  cases h1

variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- **The map `PeerURLsMapAndToken` makes of the flag is the member's initial cluster** (`server.srvCfgCluster`). -/
theorem srvCfgCluster_of_initial (cv : server.Config) (ps : List server.Peer) (im : Bool) (cluster : Loc) (token : GoString)
    (hnd : (ps.map (·.Name')).Nodup) (hpl : ∀ p ∈ ps, types.plainPeerURL (go!"http://" ++ p.Addr'))
    (ht : im = true → token = cv.Token') (hn : im = false → token = go!"") :
    embed.isInitialCluster im (clusterEntries ps) cluster ⊢ server.srvCfgCluster (GF := GF) cv ps im cluster token := by
  unfold embed.isInitialCluster server.srvCfgCluster
  cases im with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    iintro %h; ipureintro; exact ⟨h, hn rfl⟩
  | true =>
    simp only [↓reduceIte]
    iintro ⟨%M, %urls, %h, #Hc, #Hs⟩
    have hdom : ∀ n, (M.lookup n).isSome ↔ n ∈ ps.map (·.Name') := by
      intro n
      rw [h.1 n]
      unfold clusterEntries
      rw [List.map_map]
      exact Iff.rfl
    iexists M
    isplitr
    · ipureintro; exact ⟨ht rfl, hdom⟩
    isplitr
    · iexact Hc
    iapply BigSepM.bigSepM_mono (Φ := fun n (sl : GoSlice) => iprop(sl ↦*□ urls n)) $$ Hs
    intro n sl hsl
    have hsome : (M.lookup n).isSome := by
      have : M.lookup n = some sl := hsl
      rw [this]; rfl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ((hdom n).1 hsome)
    obtain ⟨e1, e2⟩ := clusterEntries_at ps hnd p hp
    obtain ⟨hl, hu⟩ := h.2 _ hsome
    rw [e1] at hl hu
    have hu' : urls p.Name' = [httpURL p.Addr'] := by
      match hq : urls p.Name', hl with
      | [u], _ =>
        obtain ⟨s, hs, hpu⟩ := hu u (by rw [hq]; exact List.mem_singleton.2 rfl)
        rw [List.mem_singleton] at hs
        subst hs
        rw [netutil.parsedPeerURL_unique _ u _ hpu (netutil.peerURLOf_parsed _ (hpl p hp)), peerURLOf_http]
    rw [hu', e2]

end pure

namespace Robust

open Perennial.EtcdGrove.Robust (MemberDur)
open Perennial.EtcdGrove.etcd_dist.Skel (memberNameD)

/-! ## The member -/

section member
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [main_sem : go_etcd_io.etcd.server.v3.etcdmain.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- **What the member's proof takes besides what etcd's main gives** (`memberStart.law`'s `Fm`), member `i` of the deployment `d` in the generation
`L`, its data directory lent (`memberGenL_start`). -/
def memberFm {I : MemberDiskI etcdDistGF} {C : MemberCl} {Q : Fs.OsState → Fs.OsState → Prop} {dd : GoString} (l : MemberDiskI.DirLend I C Q dd)
    (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (lm : lease.Mode) (au : Bool) (Addr : IProp etcdDistGF)
    (L : GooseLocalGS etcdDistGF) (cv : server.Config) (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir) (γb γm : GName) (ds : MemberDur)
    (high : List EntryModel) : IProp etcdDistGF :=
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(
    -- the packages of the deployment's server program, initialized
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
    -- the member's configuration, the start's address facts and the cluster's
    configRepr cv d i ∗ memberDistFacts c d boot i Addr ∗
    etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
      (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen ∗
    -- the log that the clients have seen, and the auth tokens' expiry
    monoListLbOwn (c.view au).kv.rlog high ∗ authExpiryCap au c.γk ∗
    -- the environment names no proxy
    http.noProxyEnv (hG := hG) ∗
    -- the member's disk, the data directory lent
    Fs.osSharedInv R ∗ memberLentRun l L qc D γb γm ds ∗
    -- the thread's token, and the right to revoke leases
    threadTok ∗
    (if lm = .revocable then spenderRun ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i)) else iprop(True)))

/-- **The built server** (`embed.StartEtcd`'s `G`): the interface's built row, at some logger, with what `Start` takes of the start. -/
def memberBuiltRow (I : MemberDiskI etcdDistGF) (c : ClusterNames) (d : Deployment) (i : Nat) (lm : lease.Mode) (au withRaft : Bool)
    (L : GooseLocalGS etcdDistGF) (γm : GName) (ds : MemberDur) (high : List EntryModel) (srv : Loc) : IProp etcdDistGF :=
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(∃ (lg : Loc) (ρ : ReqNames) (E₀ : apply.AEnv etcdDistGF) (γl : GName), ⌜serveMemberAt c au withRaft ρ⌝ ∗ zapLoggerOk lg ∗
    I.built γm L ds srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) lm γl ∗
      monoListLbOwn ρ.kv.rlog high ∗ authExpiryCap au ρ.kv)

/-- **The started server** (`embed.StartEtcd`'s `U`): the started member, not ready yet, and what its listeners' handlers take. -/
def memberStartedRow (c : ClusterNames) (d : Deployment) (i : Nat) (lm : lease.Mode) (au withRaft : Bool)
    (df : Option (Loc → apply.AEnv etcdDistGF → IProp etcdDistGF)) (pub wt : Bool)
    (L : GooseLocalGS etcdDistGF) (high : List EntryModel) (srv : Loc) : IProp etcdDistGF :=
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(∃ (lg : Loc) (ρ : ReqNames) (E₀ : apply.AEnv etcdDistGF) (γl : GName), ⌜serveMemberAt c au withRaft ρ⌝ ∗ zapLoggerOk lg ∗
    server.memberUpAt au true srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) lm γl false high (df := df) (pub := pub) (wt := wt) ∗
    (srvReadyRecv srv ∗ srvReadyBoot srv ρ) ∗
    ∃ τ : SrvTr etcdDistGF, srvNetMember (memberNet c.net (dirD d) c.γ c.γk) srv (memberIdD d i) τ ∗
      srvServeSlots (memberNet c.net (dirD d) c.γ c.γk) τ)

/-- **`etcdmain.memberStart.law` for a deployment's member** (see the file header), at the command line `mainArgs` of its configuration `cv`, whatever its metrics address (`hh`),
over the laws (2) and (4) of its disk. -/
theorem MemberDiskI.memberStart_of_lawE (I : MemberDiskI etcdDistGF) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (lm : lease.Mode) (au : Bool) (Addr : IProp etcdDistGF) [Persistent Addr] (withRaft : Bool) (L : GooseLocalGS etcdDistGF)
    (Er : GoInterface → IProp etcdDistGF)
    (l : MemberDiskI.DirLend I (memberClD c d boot) etcdCQ (memberDataDir (memberNameD d i)))
    (hboot : MemberDiskI.boot.law I (memberClD c d boot) (memberIdD d i))
    (hNS : ∀ ds, MemberDiskI.newServer.lawE I c d boot i lm au Addr withRaft L Er ds)
    (Hd : d.WellFormed) (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (cv : server.Config) (m : Member) (hm : d.members[i]? = some m) (hcv : cv = configOf d m cv.Cluster') (hh : GoString)
    (r00 : embed.CfgRefs) (lvl : GoString) (pk : etcdmain.StartPick) (hes : pk.es = clusterEntries (d.members.map peerOf))
    (hret : pk.ret = cv.Retention')
    (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir) (γb γm : GName) (ds : MemberDur) (high : List EntryModel) :
    letI : GooseLocalGS etcdDistGF := atCtx L;
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    etcdmain.memberStart.law (GF := etcdDistGF) (hG := hG) (memberFm l c d boot i lm au Addr L cv R qc D γb γm ds high)
      (etcdmain.applyArgs (etcdmain.mainSt0 r00 lvl) (mainArgs { cv with Health' := hh } (d.members.map peerOf))) pk R qc D Er
      (memberBuiltRow I c d i lm au withRaft L γm ds high) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro hv g σ0 r0 ws r e hs hkr he
  have hcl : clusterText (d.members.map peerOf) ≠ go!"default=http://localhost:2380" := by
    refine clusterText_ne_default _ fun p hp => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact (Hd.peerAddrs.2 x hx).1
  obtain ⟨ps, hps⟩ : ∃ ps, ps = d.members.map peerOf := ⟨_, rfl⟩
  rw [← hps] at hcl hs he hes ⊢
  -- the configuration `startEtcd` gets is `embedCfg`
  have hkr0 : etcdmain.keepsRefs r00 r := by
    have h0 := parsedCfg_mainArgs { cv with Health' := hh } ps r00 lvl { r with
      flagsSet := r00.flagsSet, loggerMu := r00.loggerMu, secure := r00.secure, auth := r00.auth, gate := r00.gate } ⟨rfl, rfl, rfl, rfl, rfl⟩
    have g1 := (congrArg (·.FlagsExplicitlySet') h0).symm.trans hs.gate.2.1
    have g2 := (congrArg (·.loggerMu') h0).symm.trans hs.gate.2.2
    have g3 := (congrArg (·.DiscoveryCfg'.ConfigSpec'.Secure') h0).symm.trans hs.discovery.1
    have g4 := (congrArg (·.DiscoveryCfg'.ConfigSpec'.Auth') h0).symm.trans hs.discovery.2
    have g5 := (congrArg (·.ServerFeatureGate') h0).symm.trans hs.gate.1
    have g5' : r00.gate = r0.gate := by
      have h := ((interface_mkOk_inj _ _ _ _).1 (show fgOf r00.gate = fgOf r0.gate from g5)).2
      exact go.intoVal_inj h
    exact ⟨hkr.1.trans g1.symm, hkr.2.1.trans g2.symm, hkr.2.2.1.trans g3.symm, hkr.2.2.2.1.trans g4.symm, hkr.2.2.2.2.trans g5'.symm⟩
  have hsame : embed.sameButLogging (embedCfg cv ps r) e := mainArgs_startCfg { cv with Health' := hh } ps r00 lvl r hkr0 hcl e he
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ : e.Dir' = go!"/tmp/etcd-grove-data/" ++ cv.Name' ++ go!".etcd" ∧
      e.WalDir' = go!"/tmp/etcd-grove-wal/" ++ cv.Name' ++ go!".etcd/wal" ∧ e.InitialClusterToken' = cv.Token' ∧
      e.AdvertisePeerUrls' = r.advertisePeer ∧ e.AdvertiseClientUrls' = r.advertiseClient ∧
      e.DiscoveryCfg'.ConfigSpec'.Endpoints' = r.endpoints ∧ e.ServerFeatureGate' = server.gateI r.gate := by
    have h := hsame
    unfold embed.sameButLogging at h
    rw [h]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hname : cv.Name' = memberNameD d i := by
    rw [hcv]
    unfold memberNameD
    rw [List.getD_eq_getElem?_getD, hm]
    rfl
  have hdir : e.Dir' = memberDataDir (memberNameD d i) := by rw [e1, hname]; rfl
  have hwal : e.WalDir' = server.memberWalDir cv := by
    rw [e2]
    unfold server.memberWalDir
    rw [show go!".etcd/wal" = go!".etcd" ++ go!"/wal" from by decide]
    simp only [List.append_assoc]
  obtain ⟨hvals, -, hgates⟩ := applyArgs_mainArgs { cv with Health' := hh } ps r00 lvl
  have hcor : 0 ≤ sint.Z cv.CorruptCheckTime' := by rw [hcv]; exact Hd.checkPeriods.1
  have hnd : (ps.map (·.Name')).Nodup := by
    rw [hps, List.map_map]; exact Hd.members.2.1
  have hpl : ∀ p ∈ ps, types.plainPeerURL (go!"http://" ++ p.Addr') := by
    rw [hps]
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact addrOk_plainPeerURL (Hd.peerAddrs.2 x hx).1
  iintro ⟨#Hlg, #Hrefs, #Hfg, #Hgate, #Hlaw, HD, Hown, Hlc, HFm⟩
  imod (startOver_intro ⊤ g σ0) $$ Hown with #Hover
  iunfold memberFm at HFm
  icases HFm with ⟨#Hpk, #Hcfg, #Hdf, #Hcf, #Hhigh, #Hcap, #Hpx, #Hsi, Hrun, Htok, Hsp⟩
  rw [hdir]
  -- the feature gate's answers
  iunfold etcdmain.gateLaw at Hlaw
  icases Hlaw with ⟨%hgn, #Hlaw⟩
  rw [hgates, show argGates { cv with Health' := hh } = argGates cv from rfl]
  icases Hlaw $$ %serverGateKnown %_ %(⟨serverFeatures_registered, serverGate_featureLabelsOk⟩) Hgate with ⟨#Hfg', #Hfeat⟩
  ihave #Hchk := Hfeat $$ %(go!"CompactHashCheck") %(by simp (config := { decide := true }))
  ihave #Hlchk := Hfeat $$ %(go!"LeaseCheckpoint") %(by simp (config := { decide := true }) [serverFeatureSpecs, featuregate.defaultKnown, GMap.lookup_insert_eq_iff, GMap.lookup_union])
  rw [show featuregate.gateValue serverGateKnown (featuregate.setGates serverGateKnown ∅ (argGates cv)) go!"LeaseCheckpoint" = false from by
    unfold argGates
    rw [gateValue_corruptionGates, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    rfl]
  -- the URLs and the discovery's endpoints
  unfold embed.isCfgRefs
  simp only [named]
  icases Hrefs with ⟨-, -, -, -, #Hpu, #Hcu, #Hep, -⟩
  rw [e4, e5, e6]
  ihave %hep := ownSlice_len _ _ _ $$ Hep
  have hep0 : r.endpoints.len = W64 0 := by have := hep.1; simp only [List.length_nil] at this; word
  rw [show (etcdmain.startURLs (etcdmain.applyArgs (etcdmain.mainSt0 r00 lvl) (mainArgs { cv with Health' := hh } ps))).advertisePeer = [httpURL cv.Peer'] from by
      unfold etcdmain.startURLs; rw [hvals]; exact urlsSt_http _,
    show (etcdmain.startURLs (etcdmain.applyArgs (etcdmain.mainSt0 r00 lvl) (mainArgs { cv with Health' := hh } ps))).advertiseClient = [httpURL cv.Client'] from by
      unfold etcdmain.startURLs; rw [hvals]; exact urlsSt_http _]
  imodintro
  iframe Hover
  iunfold embed.serverAsk
  rw [hwal]
  -- `NewServer`'s contract, at either answer
  have hOk : ∀ im rb : Bool,
      iprop((monoListLbOwn (c.view au).kv.rlog high ∗ authExpiryCap au c.γk ∗ zapLoggerOk e.logger') ∗ r.advertisePeer ↦*□ [httpURL cv.Peer'] ∗
        r.advertiseClient ↦*□ [httpURL cv.Client'] ∗ isFeatureGate (server.gateI r.gate) ∗
        featureIs (server.gateI r.gate) go!"CompactHashCheck"
          (featuregate.gateValue serverGateKnown (featuregate.setGates serverGateKnown ∅ (argGates cv)) go!"CompactHashCheck") ∗
        featureIs (server.gateI r.gate) go!"LeaseCheckpoint" false) ∗
      server.newServerAt Er
        (fun srv ρ E₀ γl => I.built γm L ds srv ρ E₀ e.logger' (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) lm γl)
        (fun _ => True) cv e.logger' ps (serveMemberAt c au withRaft) im rb ⊢
      embed.serverOk (etcdmain.startIn (etcdmain.applyArgs (etcdmain.mainSt0 r00 lvl) (mainArgs { cv with Health' := hh } ps)) r.gate pk) e Er
        (memberBuiltRow I c d i lm au withRaft L γm ds high) rb im := by
    intro im rb
    iintro ⟨⟨⟨#Hhigh, #Hcap, #Hzl⟩, #Hpu, #Hcu, #Hfg, #Hchk, #Hlchk⟩, H⟩
    iunfold embed.serverOk
    iintro %cluster #Hcl
    iapply server.newServerAt_ok (cfg := embed.serverCfg _ e im cluster) (im := im)
    isplitl [H]
    · iexact H
    isplitr
    · iapply server.srvCfgIs_serverCfg cv ps r r.gate e hsame _ hret cluster im _ hgn hcor hep0
      iframe Hpu Hcu Hfg Hchk Hlchk
      iapply srvCfgCluster_of_initial cv ps im cluster _ hnd hpl (fun h => by rw [h]; exact e3) (fun h => by rw [h]; rfl)
      rw [← hes]
      iexact Hcl
    iintro %srv %ρ %E₀ %γl %hc Hb
    imodintro
    iunfold memberBuiltRow
    iexists e.logger', ρ, E₀, γl
    isplitr
    · ipureintro; exact hc.1
    iframe Hb Hzl
    rw [show ρ.kv.rlog = (c.view au).kv.rlog from (serveCongrAt.basic hc.1.1).basic.2.2.2.2.2.2.1]
    isplitr
    · iexact Hhigh
    rw [authExpiryCap_congr au (serveCongrAt.basic hc.1.1).basic]
    iExactEq Hcap; rfl
  iapply embed.memberAsk_mono e.logger' (server.memberWalDir cv) _ _ _ _ _ (hOk true) (hOk false true)
  isplitr
  · iframe Hhigh Hcap Hlg Hpu Hcu Hfg' Hchk Hlchk
  -- `wal.Exist`'s first step: the directory goes back and the member boots
  iapply embed.memberAsk_step e.logger' (server.memberWalDir cv)
    iprop(D.own R (memberDataDir (memberNameD d i)) qc ∗ memberLentRun l L qc D γb γm ds ∗ £ 10 ∗ threadTok ∗
      (if lm = .revocable then spenderRun ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i)) else iprop(True)) ∗
      □ (isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗ zapLoggerOk e.logger' ∗
        configRepr cv d i ∗ memberDistFacts c d boot i Addr ∗
        etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
          (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen ∗
        Fs.osSharedInv R ∗ noProxyEnv (hG := hG)))
  rotate_left
  · iframe HD Hrun Hlc Htok Hsp
    imodintro
    iframe Hpk Hlg Hcfg Hdf Hcf
    isplitr
    · iExactEq Hsi; rfl
    iapply noProxyEnv_intro
    iframe Hpx Hover
  iintro ⟨⟨HD, Hrun, Hlc, Htok, Hsp, ⟨#Hpk, #Hlg, #Hcfg, #Hdf, #Hcf, #Hsi, #Hnp⟩⟩, Hnc⟩
  ihave #Hpp : isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #Hnbg : nodeBootG (memberClD c d boot).γ.cl srvClusterN (memberClD c d boot).ps (memberClD c d boot).ctxs (memberIdD d i)
      (memberClD c d boot).bl $$ []
  · iunfold memberDistFacts at Hdf
    icases Hdf with ⟨-, -, #Hnbg⟩
    iExactEq Hnbg; rfl
  imod memberGenL_boot l (memberIdD d i) hboot L hL R qc D γb γm ds $$ [HD Hrun Hlc Hnc] with ⟨Hnc, Hcode⟩
  · iframe Hpp Hcf Hnbg HD Hrun Hlc Hnc
    iExactEq Hsi; rfl
  imodintro
  iframe Hnc
  rw [hps]
  iapply MemberDiskI.newServer.memberAsk_of_lawE I c d boot i lm au Addr withRaft L Er ds (hNS ds) γm cv e.logger' hL ht hv
  iframe Hpk Hlg Hcfg Hdf Hcf Hnp Htok
  split
  · iframe Hcode Hsp
  iexact Hcode

/-- **`e.Server.Start()`** (`embed.StartEtcd`'s `hStart`): law (6) of the member's disk at the built row, over `EtcdServer.Start`'s two contracts. -/
theorem MemberDiskI.start_of_built (I : MemberDiskI etcdDistGF) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (lm : lease.Mode) (au withRaft : Bool) (df : Option (GooseLocalGS etcdDistGF → Loc → apply.AEnv etcdDistGF → IProp etcdDistGF)) (pub wt : Bool)
    (hSt : MemberDiskI.start.law I c d boot i au lm df pub wt) (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx)
    (hrb : receiptBound etcdDistGF ≤ 2 ^ 48) (γm : GName) (ds : MemberDur) (high : List EntryModel) :
    letI : GooseLocalGS etcdDistGF := atCtx L;
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdServer.Start.spec (GF := etcdDistGF) (hG := hG) (pool := true) →
    (∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] (ℓ : SrvLent etcdDistGF),
      SrvLent.startOk (hG := hG) ℓ → EtcdServer.Start.spec (GF := etcdDistGF) (hG := hG) (some ℓ) srvStopLeft (pool := true)) →
    ∀ srv : Loc,
      {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
          memberBuiltRow I c d i lm au withRaft L γm ds high srv ∗ threadTok }}
        (App (Val (srv @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty @!! go!"Start")) (Val #()))
      {{ RET #(); memberStartedRow c d i lm au withRaft (df.map (· L)) pub wt L high srv }} := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst hL
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lc, nh, gs, th, cr⟩⟩
  intro h1 h2 srv
  obtain ⟨γn, hγn⟩ : ∃ γn : NetNames etcdDistGF, γn = memberNet (hG := hG) c.net (dirD d) c.γ c.γk := ⟨_, rfl⟩
  unfold memberBuiltRow memberStartedRow
  rw [← hγn]
  iintro %Φ ⟨#Hpkg, ⟨%lg, %ρ, %E₀, %γl, %hc, #Hzl, Hb⟩, Htok⟩ HΦ
  have h6 : server.MainLogger.startBAt (GF := etcdDistGF) (hG := hG) au
      (fun srv ρ E₀ γl => iprop(I.built γm ⟨fl, lc, nh, gs, th, cr⟩ ds srv ρ E₀ lg γn (memberIdD d i) lm γl ∗ monoListLbOwn ρ.kv.rlog high ∗
        authExpiryCap au ρ.kv))
      true lg γn (memberIdD d i) lm high (df.map (· (⟨fl, lc, nh, gs, th, cr⟩ : GooseLocalGS etcdDistGF))) pub wt := by
    have h := hSt ⟨fl, lc, nh, gs, th, cr⟩ γm ds lg rfl h1 h2 hrb high false id
    subst hγn
    exact h
  have h7 := server.startBAt_start (GF := etcdDistGF) (hG := hG) au _ true lg γn (memberIdD d i) lm high _ pub wt
    (fun ρ _ => serveMemberAt c au withRaft ρ) h6 srv
  iapply h7 $$ [Hb Htok]
  · iframe Hpkg Htok
    iexists ρ, E₀, γl
    iframe Hb
    ipureintro; exact hc
  inext
  iintro ⟨%ρ', %E₀', %γl', %hc', H⟩
  iapply HΦ
  iexists lg, ρ', E₀', γl'
  iframe H Hzl
  ipureintro; exact hc'

/-- **A started server's ready and done channels and its member's ID**, which `startEtcd` reads (`etcdmain.serverRuns`). -/
theorem memberStartedRow_runs (c : ClusterNames) (d : Deployment) (i : Nat) (lm : lease.Mode) (au withRaft : Bool)
    (df : Option (Loc → apply.AEnv etcdDistGF → IProp etcdDistGF)) (pub wt : Bool) (L : GooseLocalGS etcdDistGF) (high : List EntryModel) (srv : Loc) :
    letI : GooseLocalGS etcdDistGF := atCtx L;
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    memberStartedRow c d i lm au withRaft df pub wt L high srv ⊢
      memberStartedRow c d i lm au withRaft df pub wt L high srv ∗ etcdmain.serverRuns (GF := etcdDistGF) (hG := hG) srv := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  refine (BI.and_intro .rfl ?_).trans persistent_and_sep_mp
  iintro H
  iunfold memberStartedRow at H
  icases H with ⟨%lg, %ρ, %E₀, %γl, -, -, Hup, ⟨#Hrd, -⟩, -⟩
  iunfold server.memberUpAt at Hup
  icases Hup with ⟨%E, %cfg, %γw, -, -, -, -, #Hreq, #Hrdr, -⟩
  iunfold isServerReqM at Hreq
  icases Hreq with ⟨⟨%v, #Hv⟩, -⟩
  iunfold srvReqFieldsAtM at Hv
  icases Hv with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, #Hdn, #Hdc, #Hmid, -⟩
  iunfold etcdmain.serverRuns
  isplitr
  · iexact Hrd
  isplitr
  · iexists v.done
    isplitr
    · iexact Hdn
    iexact Hdc
  iexists v.memberID
  iexact Hmid

/-- **A started server's `stopping` channel**, which `errHandler` reads (`embed.StartEtcd`'s `hU`; #102 item 6). -/
theorem memberStartedRow_stopping (c : ClusterNames) (d : Deployment) (i : Nat) (lm : lease.Mode) (au withRaft : Bool)
    (df : Option (Loc → apply.AEnv etcdDistGF → IProp etcdDistGF)) (pub wt : Bool) (L : GooseLocalGS etcdDistGF) (high : List EntryModel) (srv : Loc) :
    letI : GooseLocalGS etcdDistGF := atCtx L;
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    memberStartedRow c d i lm au withRaft df pub wt L high srv ⊢
      memberStartedRow c d i lm au withRaft df pub wt L high srv ∗ embed.serverStopping (GF := etcdDistGF) (hG := hG) srv := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  refine (BI.and_intro .rfl ?_).trans persistent_and_sep_mp
  iintro H
  iunfold memberStartedRow at H
  icases H with ⟨%lg, %ρ, %E₀, %γl, -, -, Hup, -, -⟩
  iunfold server.memberUpAt at Hup
  icases Hup with ⟨%E, %cfg, %γw, -, -, -, -, #Hreq, #Hrdr, -⟩
  iunfold isServerReadM at Hrdr
  icases Hrdr with ⟨%v, #Hv⟩
  iunfold srvReadFieldsAtM at Hv
  icases Hv with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hst, #Hstc, -⟩
  iunfold embed.serverStopping
  iexists v.stopping
  isplitr
  · iexact Hst
  iexact Hstc

end member

end Robust
end etcd_dist

section serving
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The serving server** (`embed.StartEtcd`'s `W`): what `startEtcd` reads, kept from the started server, and what the serving goroutines leave. -/
def etcdmain.serving (W0 : Loc → IProp GF) (srv : Loc) : IProp GF := iprop(etcdmain.serverRuns srv ∗ W0 srv)

/-- `etcdmain.startEtcd`'s `hW`. -/
theorem etcdmain.serving_runs (W0 : Loc → IProp GF) (srv : Loc) :
    etcdmain.serving W0 srv ⊢ etcdmain.serving W0 srv ∗ etcdmain.serverRuns srv := by
  unfold etcdmain.serving
  iintro ⟨#H, HW⟩
  iframe HW; iframe #

/-- `embed.StartEtcd`'s `hW`. -/
theorem etcdmain.serving_memberID (W0 : Loc → IProp GF) (srv : Loc) :
    etcdmain.serving W0 srv ⊢ etcdmain.serving W0 srv ∗ ∃ id : w64, srvMemberIDAddr srv ↦□ id := by
  unfold etcdmain.serving etcdmain.serverRuns
  iintro ⟨⟨#H1, #H2, #H3⟩, HW⟩
  iframe HW; iframe #

end serving

end EtcdGrove
end Perennial
