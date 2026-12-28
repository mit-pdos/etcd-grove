/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdmain/config__configFromCmdLine.lean`. Every flag is found by its place in
`etcdmain.mainBindings`; `Visit`'s function fills `FlagsExplicitlySet`; the gate is frozen before `validate`.
`logutil.CreateDefaultZapLogger.spec` is a hypothesis. Lean-first (real start-up, 2026-12-24).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdmain.config__configFromCmdLine
public import Spec.go_etcd_io.etcd.server.v3.etcdmain.config__validate
public import Spec.go_etcd_io.etcd.client.pkg.v3.logutil.CreateDefaultZapLogger
public import Spec.go_etcd_io.etcd.pkg.v3.flags.SetFlagsFromEnv
public import Spec.go_etcd_io.etcd.pkg.v3.flags.IsSet
public import Spec.go_etcd_io.etcd.pkg.v3.flags.SelectiveStringValue__String
public import Spec.go_etcd_io.etcd.pkg.v3.flags.UniqueURLsFromFlag
public import Spec.go_etcd_io.etcd.pkg.v3.flags.UniqueURLsMapFromFlag
public import Spec.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsFromFlag
public import Spec.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsMapFromFlag
public import Spec.go_etcd_io.etcd.pkg.v3.flags.StringsFromFlag
public import Spec.go_etcd_io.etcd.pkg.v3.flags.Uint32FromFlag
public import Spec.flag.FlagSet__Visit
public import Spec.os.Getenv
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.Bindings

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

private theorem gate_checkpoint : (serverGateKnown !! go!"LeaseCheckpointPersist").isSome ∧
    (serverGateKnown !! go!"LeaseCheckpoint").isSome := by
  constructor <;>
    simp (config := { decide := true }) [serverFeatureSpecs, featuregate.defaultKnown, GMap.lookup_insert_eq_iff, GMap.lookup_union]

private theorem ptsto_conv (l : Loc) (c c' : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config) :
    (l ↦ c : IProp GF) ⊢ ⌜c = c'⌝ -∗ l ↦ c' := by
  iintro H %h; rw [h]; iexact H

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem etcdmain.config.configFromCmdLine.wp_proof
    (P : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config → IProp GF)
    (wp_CreateLogger : logutil.CreateDefaultZapLogger.spec (GF := GF) (hG := hG))
    (wp_Getenv : os.Getenv.spec (GF := GF) (hG := hG))
    (wp_SetFlagsFromEnv : flags.SetFlagsFromEnv.spec (GF := GF) (hG := hG))
    (wp_UniqueURLsFromFlag : flags.UniqueURLsFromFlag.spec (GF := GF) (hG := hG))
    (wp_UniqueURLsMapFromFlag : flags.UniqueURLsMapFromFlag.spec (GF := GF) (hG := hG))
    (wp_UniqueStringsFromFlag : flags.UniqueStringsFromFlag.spec (GF := GF) (hG := hG))
    (wp_UniqueStringsMapFromFlag : flags.UniqueStringsMapFromFlag.spec (GF := GF) (hG := hG))
    (wp_StringsFromFlag : flags.StringsFromFlag.spec (GF := GF) (hG := hG))
    (wp_Uint32FromFlag : flags.Uint32FromFlag.spec (GF := GF) (hG := hG))
    (wp_SelString : flags.SelectiveStringValue.String.spec (GF := GF) (hG := hG))
    (wp_IsSet : flags.IsSet.spec (GF := GF) (hG := hG))
    (wp_Visit : flag.FlagSet.Visit.spec (GF := GF) (hG := hG))
    (wp_validate : etcdmain.config.validate.spec (GF := GF) (hG := hG) P) :
    etcdmain.config.configFromCmdLine.spec (GF := GF) (hG := hG) P := by
  intro _S _ok _hX p f l m r0 s ws g σ0 hs hver henv hP
  wp_start as ⟨#Hv, #Hmv, #HRT, Hown, Hcmd⟩
  ihave #Hpflags : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags $$ []
  · iframe #
  iunfold etcdmain.ownCmd at Hcmd
  iNamed Hcmd
  iunfold etcdmain.ownMainSt at Hst
  iNamed Hst
  iunfold etcdmain.ownMainRest at Hrest
  iNamed Hrest
  iunfold flag.flagsBound at Hflags
  icases Hflags with ⟨%st, Hfs, %hst⟩
  iunfold embed.ownFlagVals at Hvals
  iNamed Hvals
  iunfold embed.raftTimeouts at HRT
  icases HRT with ⟨#HC1, #HC2⟩
  have hnames : st.flags.map (·.Name') = etcdmain.mainNames := by
    rw [flag.flagsBound_names hst.1, etcdmain.mainBindings_names p r0 l m Hign]
  have hlen : st.flags.length ≤ 2 ^ 62 := by
    have := congrArg List.length hnames
    rw [List.length_map] at this
    rw [this]; decide
  have hreg : ∀ (i : Nat) (n : GoString) (v : GoInterface), (etcdmain.mainBindings p r0 l m)[i]? = some (n, v) →
      ∃ fl ∈ st.flags, fl.Name' = n ∧ fl.Value' = v := fun i n v h =>
    flag.flagsBound_mem hst.1 (List.mem_of_getElem? h)
  wp_auto
  wp_apply wp_CreateLogger as %lg #Hlg
  wp_apply wp_Getenv
  rw [hver]
  wp_auto
  wp_apply wp_SetFlagsFromEnv lg f go!"ETCD" st hlen
    (fun fl hfl => etcdmain.mainNames_env _ (hnames ▸ List.mem_map_of_mem hfl))
    (fun fl hfl hn => henv _ (hnames ▸ List.mem_map_of_mem hfl) (hst.2.1 ▸ hn)) $$ [Hfs] as Hfs
  · iframe Hfs; iframe #
  try wp_auto
  -- `rafthttp`'s two timeouts, not less than their defaults
  wp_apply (wp_startCell_load (V := w64) (t := time.Duration.ty) _ (W64 5000000000) g σ0) $$ [Hown] as Hown
  · iframe Hown; iframe #
  try wp_auto
  wp_apply (wp_startCell_load (V := w64) (t := time.Duration.ty) _ (W64 5000000000) g σ0) $$ [Hown] as Hown
  · iframe Hown; iframe #
  try wp_auto
  -- listen-peer-urls
  obtain ⟨fllistenPeer, hmlistenPeer, hnlistenPeer, hvlistenPeer⟩ := hreg 2 go!"listen-peer-urls" _ rfl
  have hwlistenPeer := wp_UniqueURLsFromFlag f st fllistenPeer l.listenPeer (embed.urlsSt s.vals.listenPeer) hmlistenPeer hvlistenPeer
  rw [hnlistenPeer] at hwlistenPeer
  wp_apply hwlistenPeer $$ [Hfs VlistenPeer] as %qlistenPeer ⟨Hfs, PlistenPeer, -⟩
  · iframe Hfs VlistenPeer
  try wp_auto
  -- initial-advertise-peer-urls
  obtain ⟨fladvertisePeer, hmadvertisePeer, hnadvertisePeer, hvadvertisePeer⟩ := hreg 26 go!"initial-advertise-peer-urls" _ rfl
  have hwadvertisePeer := wp_UniqueURLsFromFlag f st fladvertisePeer l.advertisePeer (embed.urlsSt s.vals.advertisePeer) hmadvertisePeer hvadvertisePeer
  rw [hnadvertisePeer] at hwadvertisePeer
  wp_apply hwadvertisePeer $$ [Hfs VadvertisePeer] as %qadvertisePeer ⟨Hfs, PadvertisePeer, -⟩
  · iframe Hfs VadvertisePeer
  try wp_auto
  -- listen-client-urls
  obtain ⟨fllistenClient, hmlistenClient, hnlistenClient, hvlistenClient⟩ := hreg 3 go!"listen-client-urls" _ rfl
  have hwlistenClient := wp_UniqueURLsFromFlag f st fllistenClient l.listenClient (embed.urlsSt s.vals.listenClient) hmlistenClient hvlistenClient
  rw [hnlistenClient] at hwlistenClient
  wp_apply hwlistenClient $$ [Hfs VlistenClient] as %qlistenClient ⟨Hfs, PlistenClient, -⟩
  · iframe Hfs VlistenClient
  try wp_auto
  -- listen-client-http-urls
  obtain ⟨fllistenClientHttp, hmlistenClientHttp, hnlistenClientHttp, hvlistenClientHttp⟩ := hreg 4 go!"listen-client-http-urls" _ rfl
  have hwlistenClientHttp := wp_UniqueURLsFromFlag f st fllistenClientHttp l.listenClientHttp (embed.urlsSt s.vals.listenClientHttp) hmlistenClientHttp hvlistenClientHttp
  rw [hnlistenClientHttp] at hwlistenClientHttp
  wp_apply hwlistenClientHttp $$ [Hfs VlistenClientHttp] as %qlistenClientHttp ⟨Hfs, PlistenClientHttp, -⟩
  · iframe Hfs VlistenClientHttp
  try wp_auto
  -- advertise-client-urls
  obtain ⟨fladvertiseClient, hmadvertiseClient, hnadvertiseClient, hvadvertiseClient⟩ := hreg 27 go!"advertise-client-urls" _ rfl
  have hwadvertiseClient := wp_UniqueURLsFromFlag f st fladvertiseClient l.advertiseClient (embed.urlsSt s.vals.advertiseClient) hmadvertiseClient hvadvertiseClient
  rw [hnadvertiseClient] at hwadvertiseClient
  wp_apply hwadvertiseClient $$ [Hfs VadvertiseClient] as %qadvertiseClient ⟨Hfs, PadvertiseClient, -⟩
  · iframe Hfs VadvertiseClient
  try wp_auto
  -- listen-metrics-urls
  obtain ⟨fllistenMetrics, hmlistenMetrics, hnlistenMetrics, hvlistenMetrics⟩ := hreg 5 go!"listen-metrics-urls" _ rfl
  have hwlistenMetrics := wp_UniqueURLsFromFlag f st fllistenMetrics l.listenMetrics (embed.urlsSt s.vals.listenMetrics) hmlistenMetrics hvlistenMetrics
  rw [hnlistenMetrics] at hwlistenMetrics
  wp_apply hwlistenMetrics $$ [Hfs VlistenMetrics] as %qlistenMetrics ⟨Hfs, PlistenMetrics, -⟩
  · iframe Hfs VlistenMetrics
  try wp_auto
  -- discovery-endpoints
  obtain ⟨flendpoints, hmendpoints, hnendpoints, hvendpoints⟩ := hreg 28 go!"discovery-endpoints" _ rfl
  have hwendpoints := wp_UniqueStringsFromFlag f st flendpoints l.endpoints [] hmendpoints hvendpoints (by simp)
  rw [hnendpoints] at hwendpoints
  wp_apply hwendpoints $$ [Hfs Vendpoints] as %qendpoints ⟨Pendpoints, Hfs, -⟩
  · iframe Hfs Vendpoints
  try wp_auto
  -- cors
  obtain ⟨flcors, hmcors, hncors, hvcors⟩ := hreg 71 go!"cors" _ rfl
  have hwcors := wp_UniqueURLsMapFromFlag f st flcors l.cors { texts := [go!"*"], allowed := [go!"*"] } hmcors hvcors
  rw [hncors] at hwcors
  wp_apply hwcors $$ [Hfs Vcors] as %qcors ⟨Hfs, Pcors, -⟩
  · iframe Hfs Vcors
  try wp_auto
  -- host-whitelist
  obtain ⟨flhosts, hmhosts, hnhosts, hvhosts⟩ := hreg 72 go!"host-whitelist" _ rfl
  have hwhosts := wp_UniqueStringsMapFromFlag f st flhosts l.hosts [go!"*"] hmhosts hvhosts
  rw [hnhosts] at hwhosts
  wp_apply hwhosts $$ [Hfs Vhosts] as %qhosts ⟨Hfs, Phosts, -⟩
  · iframe Hfs Vhosts
  try wp_auto
  -- client-cert-allowed-hostname
  obtain ⟨flclientHostnames, hmclientHostnames, hnclientHostnames, hvclientHostnames⟩ := hreg 53 go!"client-cert-allowed-hostname" _ rfl
  have hwclientHostnames := wp_StringsFromFlag f st flclientHostnames l.clientHostnames [] hmclientHostnames hvclientHostnames
  rw [hnclientHostnames] at hwclientHostnames
  wp_apply hwclientHostnames $$ [Hfs VclientHostnames] as %qclientHostnames ⟨Hfs, PclientHostnames, -⟩
  · iframe Hfs VclientHostnames
  try wp_auto
  -- peer-cert-allowed-cn
  obtain ⟨flpeerCNs, hmpeerCNs, hnpeerCNs, hvpeerCNs⟩ := hreg 65 go!"peer-cert-allowed-cn" _ rfl
  have hwpeerCNs := wp_StringsFromFlag f st flpeerCNs l.peerCNs [] hmpeerCNs hvpeerCNs
  rw [hnpeerCNs] at hwpeerCNs
  wp_apply hwpeerCNs $$ [Hfs VpeerCNs] as %qpeerCNs ⟨Hfs, PpeerCNs, -⟩
  · iframe Hfs VpeerCNs
  try wp_auto
  -- peer-cert-allowed-hostname
  obtain ⟨flpeerHostnames, hmpeerHostnames, hnpeerHostnames, hvpeerHostnames⟩ := hreg 66 go!"peer-cert-allowed-hostname" _ rfl
  have hwpeerHostnames := wp_StringsFromFlag f st flpeerHostnames l.peerHostnames [] hmpeerHostnames hvpeerHostnames
  rw [hnpeerHostnames] at hwpeerHostnames
  wp_apply hwpeerHostnames $$ [Hfs VpeerHostnames] as %qpeerHostnames ⟨Hfs, PpeerHostnames, -⟩
  · iframe Hfs VpeerHostnames
  try wp_auto
  -- cipher-suites
  obtain ⟨flcipherSuites, hmcipherSuites, hncipherSuites, hvcipherSuites⟩ := hreg 67 go!"cipher-suites" _ rfl
  have hwcipherSuites := wp_StringsFromFlag f st flcipherSuites l.cipherSuites [] hmcipherSuites hvcipherSuites
  rw [hncipherSuites] at hwcipherSuites
  wp_apply hwcipherSuites $$ [Hfs VcipherSuites] as %qcipherSuites ⟨Hfs, PcipherSuites, -⟩
  · iframe Hfs VcipherSuites
  try wp_auto
  -- max-concurrent-streams
  obtain ⟨flmaxStreams, hmmaxStreams, hnmaxStreams, hvmaxStreams⟩ := hreg 23 go!"max-concurrent-streams" _ rfl
  have hwmaxStreams := wp_Uint32FromFlag f st flmaxStreams l.maxStreams (W32 4294967295) hmmaxStreams hvmaxStreams
  rw [hnmaxStreams] at hwmaxStreams
  wp_apply hwmaxStreams $$ [Hfs VmaxStreams] as ⟨Hfs, -⟩
  · iframe Hfs VmaxStreams
  try wp_auto
  -- log-outputs
  obtain ⟨fllogOutputs, hmlogOutputs, hnlogOutputs, hvlogOutputs⟩ := hreg 74 go!"log-outputs" _ rfl
  have hwlogOutputs := wp_UniqueStringsFromFlag f st fllogOutputs l.logOutputs [go!"default"] hmlogOutputs hvlogOutputs (by simp)
  rw [hnlogOutputs] at hwlogOutputs
  wp_apply hwlogOutputs $$ [Hfs VlogOutputs] as %qlogOutputs ⟨PlogOutputs, Hfs, -⟩
  · iframe Hfs VlogOutputs
  try wp_auto
  -- `--initial-cluster-state`
  wp_apply wp_SelString m.clusterState [go!"new", go!"existing"] s.cluster $$ [Hcluster] as Hcluster
  · iframe Hcluster
  try wp_auto
  ihave %Lep := ownSlice_len $$ Pendpoints
  ihave %Lcs := ownSlice_len $$ PcipherSuites
  ihave %Lac := ownSlice_len $$ PadvertiseClient
  have huac : (embed.urlsSt s.vals.advertiseClient).urls = [netutil.peerURLOf s.vals.advertiseClient] := by
    unfold embed.urlsSt; rw [if_neg hs.advertise]
  obtain ⟨r, hr⟩ : ∃ r : embed.ParsedRefs, r = { flagsSet := r0.flagsSet, loggerMu := r0.loggerMu, secure := r0.secure, auth := r0.auth, gate := r0.gate, listenPeer := qlistenPeer, advertisePeer := qadvertisePeer, listenClient := qlistenClient, listenClientHttp := qlistenClientHttp, advertiseClient := qadvertiseClient, listenMetrics := qlistenMetrics, endpoints := qendpoints, cors := qcors, hosts := qhosts, clientHostnames := qclientHostnames, peerCNs := qpeerCNs, peerHostnames := qpeerHostnames, cipherSuites := qcipherSuites, logOutputs := qlogOutputs } := ⟨_, rfl⟩
  have hk : etcdmain.keepsRefs r0 r := by subst hr; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  ihave Hec : (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p) ↦ etcdmain.parsedCfg s r $$ [Hec]
  · iapply ptsto_conv $$ Hec
    ipureintro; subst hr; rfl
  have hep : r.endpoints.len = W64 0 := by
    subst hr; have := Lep.1; simp only [List.length_nil] at this; word
  have hcs : r.cipherSuites.len = W64 0 := by
    subst hr; have := Lcs.1; simp only [List.length_nil] at this; word
  have hac : r.advertiseClient ≠ slice.nil := by
    subst hr; intro h
    have := Lac.1
    simp only at h
    rw [huac, h] at this
    revert this; simp only [List.length_singleton]; decide
  have hvalid := hs.valid r hk hac hep hcs
  obtain ⟨c, hc⟩ : ∃ c, c = etcdmain.parsedCfg s r := ⟨_, rfl⟩
  have hdns : c.DNSCluster' = go!"" ∧ c.DNSClusterServiceName' = go!"" := by subst hc; exact hs.noDNS
  have hcep : c.DiscoveryCfg'.ConfigSpec'.Endpoints'.len = W64 0 := by subst hc; exact hep
  have hcg : c.ServerFeatureGate' = fgOf r0.gate ∧ c.FlagsExplicitlySet' = r0.flagsSet := by
    subst hc; exact ⟨hs.gate.1, hs.gate.2.1⟩
  rw [← hc]
  -- the client URLs advertised are kept: they are set when the ones listened on are
  wp_apply wp_IsSet f st go!"listen-client-urls" hlen $$ [Hfs] as Hfs
  · iframe Hfs
  wp_bind (If _ _ _)
  iapply wp_wand (Φ := fun v => iprop(⌜v = #false⌝ ∗ flag.ownFlagSet f st ∗ cfg_ptr ↦ p ∗
    (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"cf" p) ↦ (_root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.configFlags.mk f m.clusterState m.fallback))) $$ [Hfs cfg Hcf]
  · by_cases h1 : go!"listen-client-urls" ∈ st.wasSet
    · rw [decide_eq_true h1]
      wp_auto
      wp_apply wp_IsSet f st go!"advertise-client-urls" hlen $$ [Hfs] as Hfs
      · iframe Hfs
      rw [decide_eq_true (hst.2.1 ▸ hs.advertised (hst.2.1 ▸ h1))]
      try wp_auto
      iframe
      ipureintro; rfl
    · rw [decide_eq_false h1]
      wp_auto
      iframe
      ipureintro; rfl
  iintro %v ⟨%hv, Hfs, cfg, Hcf⟩
  subst hv
  wp_auto
  -- no discovery: the initial cluster stays
  rw [hdns.1, decide_eq_true rfl]
  wp_auto
  rw [hdns.2, decide_eq_true rfl]
  wp_auto
  rw [hcep, decide_eq_false (by decide : ¬ sint.Z (W64 0) > sint.Z (W64 0))]
  wp_auto
  wp_apply wp_Visit f st _ (fun done => iprop(∃ em : GMap GoString Bool, cfg_ptr ↦ p ∗
    (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p) ↦ c ∗ r0.flagsSet ↦$ em ∗
    ⌜∀ n, em !! n = if n ∈ done.map (·.Name') then some true else none⌝ ∗ flag.ownFlagSet f st)) hlen $$ [Hfs cfg Hec HflagsSet] as %fls ⟨%hord, %em, cfg, Hec, HflagsSet, %hem, Hfs⟩
  · iframe Hfs
    isplitl
    · iintro Hfs
      iexists ∅
      iframe
      ipureintro; intro n; simp
    · iintro !> %done %rest %fl %lf %hvo #Hl !> %Φ ⟨%em, cfg, Hec, HflagsSet, %hem, Hfs⟩ HΦ
      iunfold flag.isFlagPtr at Hl
      iStructNamed Hl
      wp_auto
      rw [hcg.2]
      wp_apply wp_mapInsert $$ HflagsSet as HflagsSet
      iapply HΦ
      iexists _
      iframe
      ipureintro
      intro n
      rw [List.map_append]
      by_cases hn : fl.Name' = n
      · subst hn; rw [GMap.lookup_insert_eq, if_pos (by simp)]
      · rw [GMap.lookup_insert_ne _ _ hn, hem n]
        simp [Ne.symm hn]
  -- `validate`, the gate frozen
  imod featuregate.ownGateAt_freeze r0.gate true serverGateKnown s.gates $$ Hgate with #Hgate
  ihave HP := hP r hk $$ [PlogOutputs HloggerMu]
  · subst hr; iframe
  rw [← hc]
  have h2 : ∀ u ∈ (embed.urlsSt s.vals.listenPeer).urls ++ (embed.urlsSt s.vals.listenClient).urls ++
      (embed.urlsSt s.vals.listenClientHttp).urls ++ (embed.urlsSt s.vals.listenMetrics).urls, embed.bindURLOk u := by
    have hb : ∀ t ∈ [s.vals.listenPeer, s.vals.listenClient, s.vals.listenClientHttp, s.vals.listenMetrics],
        ∀ u ∈ (embed.urlsSt t).urls, embed.bindURLOk u := by
      intro t ht u hu
      unfold embed.urlsSt at hu
      split at hu
      · simp at hu
      · next h0 => rw [List.mem_singleton.1 hu]; exact hs.bind t ht h0
    intro u hu
    simp only [List.mem_append] at hu
    rcases hu with ((hu | hu) | hu) | hu
    · exact hb _ (by simp) u hu
    · exact hb _ (by simp) u hu
    · exact hb _ (by simp) u hu
    · exact hb _ (by simp) u hu
  have h3 : ∀ u ∈ (embed.urlsSt s.vals.advertisePeer).urls ++ (embed.urlsSt s.vals.advertiseClient).urls,
      embed.hostURLOk u := by
    have hb : ∀ t ∈ [s.vals.advertisePeer, s.vals.advertiseClient],
        ∀ u ∈ (embed.urlsSt t).urls, embed.hostURLOk u := by
      intro t ht u hu
      unfold embed.urlsSt at hu
      split at hu
      · simp at hu
      · rw [List.mem_singleton.1 hu]; exact hs.host t ht
    intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · exact hb _ (by simp) u hu
    · exact hb _ (by simp) u hu
  wp_apply wp_validate p r0.gate f m.clusterState m.fallback c _ _ _ _ _ _ serverGateKnown s.gates (hc ▸ hvalid) h2 h3 hcg.1
    gate_checkpoint.1 gate_checkpoint.2 hs.checkpoint
    $$ [HP Hec Hcf Hfallback PlistenPeer PlistenClient PlistenClientHttp PlistenMetrics PadvertisePeer PadvertiseClient]
    as %c' ⟨%hsame, Hec, #Hlg', Hmu', PlistenPeer, PlistenClient, PlistenClientHttp, PlistenMetrics, PadvertisePeer, PadvertiseClient⟩
  · iframe HP Hec Hcf Hfallback
    iframe #
    subst hc hr
    iframe
  try wp_auto
  iapply HΦ $$ %r %c'
  isplitr
  · ipureintro; exact ⟨hk, hc ▸ hsame⟩
  iframe Hec Hlg' Hmu'
  isplitl [PlistenPeer PlistenClient PlistenClientHttp PlistenMetrics PadvertisePeer PadvertiseClient Pendpoints PcipherSuites PclientHostnames PpeerCNs PpeerHostnames Pcors Phosts]
  · subst hc hr
    unfold etcdmain.ownParsed named
    iframe
  iframe Hgate
  isplitl [HflagsSet]
  · iexists em
    iframe HflagsSet
    ipureintro
    intro n
    rw [hem n]
    congr 1
    rw [eq_iff_iff, (hord.1.map (·.Name')).mem_iff, ← hst.2.1]
    unfold flag.FlagSetSt.visited
    rw [List.mem_map]
    constructor
    · rintro ⟨fl, hfl, rfl⟩
      simpa using (List.mem_filter.1 hfl).2
    · intro hn
      have h1 := hs.registered n (hst.2.1 ▸ hn)
      rw [← hnames, List.mem_map] at h1
      obtain ⟨fl, hfl, rfl⟩ := h1
      exact ⟨fl, List.mem_filter.2 ⟨hfl, by simpa using hn⟩, rfl⟩
  · iexact Hown

end proof

end EtcdGrove
end Perennial
