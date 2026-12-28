/-
**The examples' shared start (`examples/lib/etcdstart`): its vocabulary** (2026-10-22, D33). Lean-first (no
Rocq counterpart). What putget's, linkv's, linkvtxn's, watchkv's, cachekv's (one member) and
putget3's, linkv3's, linkv3p's (three members) `Main`s and `startMember`s said each in their own
`Defs.lean`/`Alloc.lean`, once, with what differed among them (the member's name, its addresses, the
cluster's map, token and members) as parameters; each example's named premises (`premises`) stay its
own, at its configuration, and give these (`bootPremise_of`-style conversions in its `Main`'s proof).

**The configuration** (`cfgOk`): the scalar fields `newServer` sets for member `name` of a new
cluster with token `token`: data directory `name.etcd`, raft's clock `100` ms and `10` ticks.

**`bootstrap`'s contract** (`bootPremise`): at every server raft names of the cluster `ps` (static,
the bootstrap log; 2026-10-27, the server port: until then raft's names, with raft's no-snapshot and
no-transfer modes and the conf-change policy `ccOk ps`), at the peers' contexts `ctxs`, for a
configuration with those fields and URLs `U` meeting `Uok` (one member's `urls1`, a three-member
cluster's `urls3`: the member's peer and client URLs, the initial cluster's map of the shape the
caller builds, the initial URLs by name), at the bound `N` and the directory `dir`.

(Until 2026-11-24 **the premises the members share**, `commonPremises`: the raft wrapper's trust-boundary
contracts `rnLoggerZapOk`, `rnTimeoutDetectorOk`; now axioms `newRaftNode`'s proof takes, and the
definition is gone.)

**A member built and started** (`memberBuilt`: `newServer`'s success, what `Start` takes;
`memberUp`: `Start`'s, what serving it needs) and **what `NewServer` takes of the ghost state**
(`memberBoot`, at the stand-in apply environment `env₀`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Start
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvWatch
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvStreamInterceptor
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvGrpcStart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.UnaryChain
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftHandler
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuildGap
public import Proof.net.InvNet
public import Proof.google_golang_org.grpc.InvGrpcRun
public import Spec.google_golang_org.grpc.Server__Serve
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerKV
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerKVOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvAuthServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvLease
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseCheck
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcdstart

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- **The bootstrap log's conf changes, for the cluster `ps`** (2026-10-27, the server port; until
then the conf-change policy `ccOk ps`, raft's `reCCOk`): each entry's bytes are a `ConfChange` of id
`0` that the server's `applyConfChange` takes (`ccBootOk`: an `AddNode` of a member of `ps`, its
context that member), what `srvClusterBoot_alloc` takes of the bootstrap log. -/
def bootCCOk (ps : List w64) (bootLog : List EntryM) : Prop :=
  ∀ e ∈ bootLog, ccIdOf e.Data' = W64 0 ∧ ccBootOk (GMap.listToSet ps) e.Data'

/-- A URL `http://<host>`. -/
def httpURL (host : GoString) : _root_.Perennial.net.url.URL :=
  { Scheme' := go!"http", Opaque' := [], User' := null, Host' := host, Path' := [], Fragment' := [],
    RawQuery' := [], RawPath' := [], RawFragment' := [], ForceQuery' := false, OmitHost' := false }

/-- Every byte of a host of `http.urlHostOk`'s grammar (`host:port`) is one `escape` keeps. -/
theorem hostByteNoEscape_of_urlHostOk (a : GoString) (h : http.urlHostOk a) : ∀ c ∈ a, http.hostByteNoEscape c := by
  obtain ⟨h0, h1, hh, hp⟩ := h
  have hi : a.idxOf (58 : w8) < a.length := by omega
  have hc : a[a.idxOf (58 : w8)] = (58 : w8) := List.getElem_idxOf hi
  intro c hcm
  rw [← List.take_append_drop (a.idxOf (58 : w8)) a, List.mem_append] at hcm
  rcases hcm with hcm | hcm
  · have := hh c hcm
    unfold http.urlHostByte at this; unfold http.hostByteNoEscape; omega
  · rw [List.drop_eq_getElem_cons hi, List.mem_cons] at hcm
    rcases hcm with rfl | hcm
    · rw [hc]; unfold http.hostByteNoEscape; right; right; right; right; right; decide
    · have := hp c hcm
      unfold http.hostByteNoEscape; omega

/-- `http://host` of a host of `http.urlHostOk`'s grammar is a plain URL. -/
theorem urlRootPlain_httpURL_of_hostOk (a : GoString) (h : http.urlHostOk a) : http.urlRootPlain (httpURL a) := by
  have hne : a ≠ [] := by
    intro e; obtain ⟨h0, h1, -⟩ := h; rw [e] at h1; simp at h1
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, rfl, rfl, ?_, hne, hostByteNoEscape_of_urlHostOk a h⟩
  all_goals simp [httpURL, stringToGoString]

/-- **The member advertises `[http://a]` and is configured with it** (`config.advOk`, `bootCfgRO`'s): a canonical
dotted-IPv4 `host:port` (`netutil.ipv4HostPort`). -/
theorem advOk_httpURL (a : GoString) (h : netutil.ipv4HostPort a) : config.advOk [httpURL a] [httpURL a] :=
  config.advOk_single _ (urlRootPlain_httpURL_of_hostOk a (netutil.ipv4HostPort_urlHostOk h)) h

/-- **`[http://host]` is the member's directory URLs** (D22 J-T, W8: `NewServer`'s
`peerURLsDir` premise, from a well-formed directory holding `http://host` for the member). -/
theorem peerURLsDir_httpURL (dir : w64 → List GoString) (id : w64) (host : GoString)
    (hd : netDirOk dir) (hm : go!"http://" ++ host ∈ dir id) :
    peerURLsDir dir id [httpURL host] := by
  refine ⟨by simp, fun u hu => ?_⟩
  rw [List.mem_singleton.1 hu]
  have hpl := (hd.2.2 id _ hm).2
  rw [List.drop_left' (by rfl)] at hpl
  obtain ⟨hne, hb⟩ := types.plainHostPort_noEscape host hpl
  have he : stringToGoString "" = [] := by simp [stringToGoString]
  exact ⟨⟨rfl, he.symm, rfl, he.symm, he.symm, he.symm, he.symm, rfl, rfl, he.symm, hne, hb⟩, hm⟩

/-- **An address within etcd's URL bounds** (fmt stage 1, 2026-11-24, #9's decision 7126397740, 2):
`http://addr` a plain peer URL (`http://host:port`, `types.plainPeerURL`) of at most
`etcdURLLenMax` bytes, so that a member's URL list `[http://addr]` is within `NewServer`'s
`etcdURLsFit` (`etcdURLsFit_httpURL`), and a canonical dotted-IPv4 `host:port` (`netutil.ipv4HostPort`, I-B: what
`config.advOk` takes of the advertised peer URL's host, `normalizeHost`'s premise; m1-adv, 2026-12-12). Decidable: the
examples' literal addresses discharge it by `decide`. -/
def addrFits (a : GoString) : Prop :=
  types.plainPeerURL (go!"http://" ++ a) ∧ (go!"http://" ++ a).length ≤ etcdURLLenMax ∧ netutil.ipv4HostPort a

instance (a : GoString) : Decidable (addrFits a) := by unfold addrFits; infer_instance

/-- An address that fits is a canonical dotted-IPv4 `host:port` (`addrFits`' last clause). -/
theorem ipv4HostPort_of_addrFits (a : GoString) (h : addrFits a) : netutil.ipv4HostPort a := h.2.2

/-- **A member's name is within `NewServer`'s bound** (`cfg.Name'.length < 2 ^ 20`), of a name of at most 200 bytes. -/
theorem nameFits_of (n : GoString) (h : n.length ≤ 200) : n.length < 2 ^ 20 :=
  Nat.lt_of_le_of_lt h (by decide)

/-- **`[http://addr]` is within etcd's URL bounds**, of an address that fits (`NewServer`'s
`etcdURLsFit` premise). -/
theorem etcdURLsFit_httpURL (a : GoString) (h : addrFits a) : etcdURLsFit [httpURL a] := by
  refine ⟨by simp [etcdURLCountMax], fun u hu => ?_⟩
  rw [List.mem_singleton.1 hu]
  have hpl := h.1.2
  rw [List.drop_left' (by rfl)] at hpl
  obtain ⟨hne, hb⟩ := types.plainHostPort_noEscape a hpl
  have he : stringToGoString "" = [] := by simp [stringToGoString]
  exact ⟨⟨rfl, he.symm, rfl, he.symm, he.symm, he.symm, he.symm, rfl, rfl, he.symm, hne, hb⟩, h.2.1⟩

/-- **The URLs of a one-member cluster's member `name`** (`StartServer`'s): its peer URLs
`[http://peerAddr]`, its client URLs `[http://client]`, the initial cluster's map `{name ↦ _}` and
the member's initial URLs its peer URLs. -/
def urls1 (name peerAddr client : GoString) (U : BootURLs) : Prop :=
  U.peer = [httpURL peerAddr] ∧ U.client = [httpURL client] ∧
    (∃ sl : GoSlice, U.initMap = GMap.insert name sl ∅) ∧ U.initURLs name = [httpURL peerAddr]

/-- **The URLs of a three-member cluster's member** (`StartMember`'s, `NewMember`'s): its peer URLs
`[http://peerAddr]`, its client URLs `[http://client]`, the initial cluster's map (the members'
names `n₁ n₂ n₃` to their peer URL slices) and the initial URLs by name `iu`. -/
def urls3 (n₁ n₂ n₃ : GoString) (iu : GoString → List _root_.Perennial.net.url.URL)
    (peerAddr client : GoString) (U : BootURLs) : Prop :=
  U.peer = [httpURL peerAddr] ∧ U.client = [httpURL client] ∧
    (∃ sl₁ sl₂ sl₃ : GoSlice,
      U.initMap = GMap.insert n₃ sl₃ (GMap.insert n₂ sl₂ (GMap.insert n₁ sl₁ ∅))) ∧
    U.initURLs = iu

/-- **A map's keys all valid UTF-8** (2026-11-02, the backend-auth-split stage: `bootPremise`'s
condition on the initial cluster's map, Q8), for the empty map. -/
theorem utf8Keys_empty : ∀ k, ((∅ : GMap GoString GoSlice).lookup k).isSome → utf8Valid k := by
  intro k h; simp at h

/-- **A map's keys all valid UTF-8**, kept by inserting a valid key (2026-11-02, the
backend-auth-split stage). -/
theorem utf8Keys_insert (M : GMap GoString GoSlice) (n : GoString) (sl : GoSlice)
    (hn : utf8Valid n) (hM : ∀ k, (M.lookup k).isSome → utf8Valid k) :
    ∀ k, ((GMap.insert n sl M).lookup k).isSome → utf8Valid k := by
  intro k h
  rcases (GMap.lookup_insert_is_Some M n k sl).1 h with rfl | ⟨-, h'⟩
  · exact hn
  · exact hM k h'

/-- **`bootstrap`'s configuration conditions at either start** (`bootCfgOk`; 2026-11-03, the
whole-`bootOk` review, C) from the fields a configuration literal sets: a quota of at
most 8 GiB (#102 item 16; `bootCfgOk_of`: the default), the default batch limit and bootstrap defragmentation (zero), raft's `10` ticks, peer TLS with no certificate
(the literal leaves `PeerTLSInfo` zero; 2026-11-25) (2026-11-03, the boot premises:
the clock no longer `bootCfgOk`'s; `raftNode.bootCfg_of` takes it; sweep repairs 1, R1-2: the logger
no longer `bootCfgOk`'s, `zapLoggerOk` in `bootstrap`'s contract; claim #34's final stage, 2026-11-25:
the WAL's fsync on, `UnsafeNoFsync` false, the literal's zero value). -/
theorem bootCfgOk_ofQ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hq : sint.Z cfg.QuotaBackendBytes' ≤ 8 * 2 ^ 30)
    (hbl : cfg.BackendBatchLimit' = W64 0)
    (hdf : cfg.BootstrapDefragThresholdMegabytes' = W64 0)
    (het : cfg.ElectionTicks' = W64 10)
    (htls : transport.tlsEmpty cfg.PeerTLSInfo')
    (hnf : cfg.UnsafeNoFsync' = false)
    -- (KC-15, 2026-12-02) `MemoryMlock` off, the literal's zero value (`openMmapOk`'s)
    (hml : cfg.MemoryMlock' = false)
    -- (lease timing S5 stage B, 2026-12-06) the lessor's handover slack unset (the default, one second)
    (hlpe : cfg.LeasePromoteExtension' = W64 0) : bootCfgOk cfg := by
  have hl : storage.openLimit cfg = W64 10000 := by unfold storage.openLimit; rw [if_pos hbl]
  refine ⟨⟨?_, hml⟩, ?_, ?_, hdf, ?_, htls, hnf, Or.inl (by rw [hlpe]; decide)⟩
  · by_cases h0 : sint.Z cfg.QuotaBackendBytes' ≤ 0
    · exact Or.inl h0
    · exact Or.inr (Or.inr (by omega))
  · rw [hl]; decide
  · rw [hl]; decide
  · rw [het]; decide

/-- `bootCfgOk_ofQ` at the default quota, `0`. -/
theorem bootCfgOk_of (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hq : cfg.QuotaBackendBytes' = W64 0)
    (hbl : cfg.BackendBatchLimit' = W64 0)
    (hdf : cfg.BootstrapDefragThresholdMegabytes' = W64 0)
    (het : cfg.ElectionTicks' = W64 10)
    (htls : transport.tlsEmpty cfg.PeerTLSInfo')
    (hnf : cfg.UnsafeNoFsync' = false)
    (hml : cfg.MemoryMlock' = false)
    (hlpe : cfg.LeasePromoteExtension' = W64 0) : bootCfgOk cfg :=
  bootCfgOk_ofQ cfg (by rw [hq]; decide) hbl hdf het htls hnf hml hlpe

/-- The zero discovery configuration has no endpoints (`ShouldDiscover` is false). -/
theorem discoveryZero_len :
    (zero_val go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.DiscoveryConfig).ConfigSpec'.Endpoints'.len =
      W64 0 := rfl

/-- **A member's lease timing constants** (#90, the promise ghost's S3b, pg3): its KV names' handover bound
`D` and minimum lease TTL `mt` are `lt`'s, the cluster's (the boot forms' last pure conjunct, what the member's
configuration's tie `lease.minTTLCfg` reads). The ghost names of `lt` are not stated: members agree on them by
`kvCongr`, and the allocation picks them. -/
def memberLtOk (ρ : ReqNames) (lt : LeaseTimeNames) : Prop :=
  ρ.rd.kv.lt.D = lt.D ∧ ρ.rd.kv.lt.mt = lt.mt

/-- `memberLtOk` reads only `lt`'s constants. -/
theorem memberLtOk_congr {ρ : ReqNames} {lt lt' : LeaseTimeNames} (hD : lt.D = lt'.D) (hmt : lt.mt = lt'.mt)
    (h : memberLtOk ρ lt) : memberLtOk ρ lt' := ⟨h.1.trans hD, h.2.trans hmt⟩

/-- `memberLtOk` at the names' own constants. -/
theorem memberLtOk_self (ρ : ReqNames) : memberLtOk ρ ρ.rd.kv.lt := ⟨rfl, rfl⟩

/-- **The cluster's lease timing constants are `lt`'s** (#90 pg3): the cluster's KV names `γk` at `lt`'s `D`
and `mt`, what a producer of the boot forms takes (from the allocation's post, `kvLtOk_of_eq`; #90 S4: the allocation's names are fresh, its constants `lt`'s). -/
def kvLtOk (γk : KVNames) (lt : LeaseTimeNames) : Prop :=
  γk.lt.D = lt.D ∧ γk.lt.mt = lt.mt

theorem kvLtOk_of_eq {γk : KVNames} {lt : LeaseTimeNames} (h : γk.lt.D = lt.D ∧ γk.lt.mt = lt.mt) :
    kvLtOk γk lt :=
  h

/-- A member's names `kvCongr` to the cluster's `γk` are at the cluster's constants. -/
theorem memberLtOk_of_kvCongr {ρ : ReqNames} {γk : KVNames} {lt : LeaseTimeNames} (h : kvCongr ρ.rd.kv γk)
    (hl : kvLtOk γk lt) : memberLtOk ρ lt := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht, -⟩ := h
  exact ⟨by rw [ht]; exact hl.1, by rw [ht]; exact hl.2⟩

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **The configuration `newServer` passes to `NewServer`**, by its scalar fields (its pointers --
the logger, the feature gate, the URLs, read through `bootCfgRO` -- are the caller's allocations):
member `name` of a new cluster with token `token`, data directory `name.etcd`, raft's clock `100`
ms and `10` ticks, and (2026-11-24, the interim bootstrap axiom: `bootstrap.spec`'s premise) fsync on
(`UnsafeNoFsync` false: `newServer`'s literal leaves it zero). -/
def cfgOk (token name : GoString) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  cfg.Name' = name ∧ cfg.DataDir' = memberDataDir name ∧
    cfg.InitialClusterToken' = token ∧ cfg.NewCluster' = true ∧
    cfg.TickMs' = W64 100 ∧ cfg.ElectionTicks' = W64 10 ∧ cfg.UnsafeNoFsync' = false

/-- **`bootstrap`'s contract for member `name`** (id `id`) of the cluster `ps` with token `token`,
at every server raft names of the cluster (its peers `ps`, static, its bootstrap log `bootLog`; at
the storage registry they name), for its configuration and URLs meeting `Uok`, at the peers'
contexts `ctxs`, the bound `N` and the directory `dir` (see the file header). (2026-11-03, the
whole-`bootOk` review, C: the initial cluster's member names valid UTF-8, a conjunct here since
2026-11-02, Q8, moved into the contract's precondition, `bootCfgFresh`, with the other
configuration conditions `bootstrap` needs.) (2026-12-28) At the read mode `true`, the one a member with auth off uses
(`memberBoot`'s `au = false`), where `bootstrap` is proved (`wp_bootstrap`); until then at every mode. -/
def bootPremise (N : Nat) (ps : List w64) (bootLog : List EntryM) (ctxs : List (List w8))
    (dir : w64 → List GoString) (token name : GoString) (Uok : BootURLs → Prop) (id : w64) :
    IProp GF :=
  iprop(□ ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft),
      ⌜cfgOk token name cfg ∧ Uok U ∧
        γ.vs = ps ∧ γ.rule = srvRule (W64 0) bootLog ∧ γ.boot = bootLog⌝ -∗
      letI : MemStorReg GF := ⟨γ.reg⟩; bootstrapContractFAt true iprop(emp) cfg U γ id ctxs N dir)

instance bootPremise_persistent (N : Nat) (ps : List w64) (bootLog : List EntryM)
    (ctxs : List (List w8)) (dir : w64 → List GoString) (token name : GoString)
    (Uok : BootURLs → Prop) (id : w64) :
    Persistent (bootPremise (GF := GF) N ps bootLog ctxs dir token name Uok id) := by
  unfold bootPremise; infer_instance

/-- **`bootPremise` with a frame `R`** (2026-11-27, restartN's first boots): at every configuration and URLs the
member's (`cfgOk`, `Uok`) and server raft names of the cluster, `bootstrap`'s contract borrowing `R` for the call
(`bootstrapContractFAt`; #34, 2026-12-28: at the read mode `true`, the one a member with auth off uses, `memberBoot`'s
`au = false`); `bootPremise` gives it at any `R` (`bootPremiseF_of`). -/
def bootPremiseF (R : IProp GF) (N : Nat) (ps : List w64) (bootLog : List EntryM) (ctxs : List (List w8))
    (dir : w64 → List GoString) (token name : GoString) (Uok : BootURLs → Prop) (id : w64) :
    IProp GF :=
  iprop(□ ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft),
      ⌜cfgOk token name cfg ∧ Uok U ∧
        γ.vs = ps ∧ γ.rule = srvRule (W64 0) bootLog ∧ γ.boot = bootLog⌝ -∗
      letI : MemStorReg GF := ⟨γ.reg⟩; bootstrapContractFAt true R cfg U γ id ctxs N dir)

instance bootPremiseF_persistent (R : IProp GF) (N : Nat) (ps : List w64) (bootLog : List EntryM)
    (ctxs : List (List w8)) (dir : w64 → List GoString) (token name : GoString)
    (Uok : BootURLs → Prop) (id : w64) :
    Persistent (bootPremiseF (GF := GF) R N ps bootLog ctxs dir token name Uok id) := by
  unfold bootPremiseF; infer_instance

/-- `bootPremise` is `bootPremiseF` at no frame. -/
theorem bootPremise_eq (N : Nat) (ps : List w64) (bootLog : List EntryM)
    (ctxs : List (List w8)) (dir : w64 → List GoString) (token name : GoString)
    (Uok : BootURLs → Prop) (id : w64) :
    bootPremise (GF := GF) N ps bootLog ctxs dir token name Uok id =
      bootPremiseF (GF := GF) iprop(emp) N ps bootLog ctxs dir token name Uok id := rfl

/-- `bootPremise` at any frame (`bootstrapContractFAt_frame`). -/
theorem bootPremiseF_of (R : IProp GF) (N : Nat) (ps : List w64) (bootLog : List EntryM)
    (ctxs : List (List w8)) (dir : w64 → List GoString) (token name : GoString)
    (Uok : BootURLs → Prop) (id : w64) :
    bootPremise (GF := GF) N ps bootLog ctxs dir token name Uok id ⊢
      bootPremiseF (GF := GF) R N ps bootLog ctxs dir token name Uok id := by
  iintro #H
  iunfold bootPremise at H
  iunfold bootPremiseF
  imodintro
  iintro %cfg %U %γ %Hp
  letI : MemStorReg GF := ⟨γ.reg⟩
  iapply (bootstrapContractFAt_frame (GF := GF) true R cfg U γ id ctxs N dir)
  iapply H
  ipureintro; exact Hp

/-- **`bootPremise` from an example's own form of it** (its `premises`' clause, at its configuration
predicate `cfgOk'` and URLs predicate `Uok'`): this one asks less, when the shared start's
configuration meets the example's (`Hc`) and its URLs too (`Hu`). -/
theorem bootPremise_of (N : Nat) (ps : List w64) (bootLog : List EntryM) (ctxs : List (List w8))
    (dir : w64 → List GoString) (token name : GoString) (Uok : BootURLs → Prop) (id : w64)
    (cfgOk' : go_etcd_io.etcd.server.v3.config.ServerConfig → Prop) (Uok' : BootURLs → Prop)
    (Hc : ∀ cfg, cfgOk token name cfg → cfgOk' cfg) (Hu : ∀ U, Uok U → Uok' U) :
    (□ ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft),
      ⌜cfgOk' cfg ∧ Uok' U ∧ γ.vs = ps ∧ γ.rule = srvRule (W64 0) bootLog ∧ γ.boot = bootLog⌝ -∗
      letI : MemStorReg GF := ⟨γ.reg⟩; bootstrapContractFAt true iprop(emp) cfg U γ id ctxs N dir) ⊢
      bootPremise (GF := GF) N ps bootLog ctxs dir token name Uok id := by
  iintro #H
  iunfold bootPremise
  imodintro
  iintro %cfg %U %γ %Hp
  obtain ⟨hc, hu, h1, h2, h3⟩ := Hp
  iapply H
  ipureintro
  exact ⟨Hc cfg hc, Hu U hu, h1, h2, h3⟩

/-- **The stand-in apply environment** (`NewServer.spec`'s `E₀`): the server's names of the store's
state `γs`, the revisions' map `rev` and the store's witness `Nx`; `envAgree` reads nothing
else (until the `cmp` removal's Stage B′ also the member's compaction mode). (R9, 2026-11-07, the `lean` merge: until then the store's index names and certificate map,
`idx`/`cok`, gone with mvcc's internals; the store's name `γm` is any, `envAgree` does not read it.) -/
def env₀ (γm : mvcc.api.MvccName) (γs : srvApi.KVSNames) (rev : GName) (Nx : mvcc.Log → IProp GF) :
    apply.AEnv GF :=
  { kv := GoInterface.nil, γ := γm, γs := γs, Nx := Nx, Pk := fun _ => iprop(True),
    f := func.nil, RD := iprop(True), γrev := rev, authMode := .off,
    FS := iprop(True), ciC := fun _ _ => True, RO := fun _ => iprop(True), RW := iprop(True),
    γbe := 0, Cp := fun _ => iprop(True), BkTie := fun _ => iprop(True) }

/-- **What member `id`'s `NewServer` takes of the ghost state** (its pure facts, the cluster's
resources at its names, its share): `NewServer.spec`'s precondition but the network's and the
premises'; and (the
lease-expiry plan's X2, 2026-11-04, the user's (a)) the member's lease mode `m` (default `none`), the
mode of its lease subsystem's sealed premise (`lease.runCfg`), which each example picks. -/
def memberBoot (γ : SrvRaft) (ctxs : List (List w8))
    (ρ : ReqNames) (E₀ : apply.AEnv GF) (Φs : w64 → w64 → List w8 → GName → IProp GF) (id : w64)
    (m : lease.Mode := .none) (lt : LeaseTimeNames := {}) : IProp GF :=
  iprop(⌜ρ.rd.raft = ⟨γ, [], W64 0⟩ ∧
      ρ.rd.kv.c0 = W64 0 ∧ ρ.rd.kv.ch0 = apply.alarmChain true false false ∧
      ρ.rd.kv.log0 = [[], []] ∧
      ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) ∧ Φs ρ.ids.pfx = srvFloorFact E₀ ∧
      -- (R9, 2026-11-07, the `lean` merge) the stand-in's store witness the server's at the read
      -- names (`NewServer.specG`'s premise)
      E₀.Nx = srvApi.kvNx ρ.rd ∧
      -- (2026-11-02, the lease-grant plan's D2) `NewServer`'s premise on a cluster that grants
      -- leases (the open cases, `srvGrantOpen`): `alloc1`'s names grant none; (2026-11-04, the
      -- lease-expiry plan's Part C) as the lease subsystem's sealed premise, (X2) at the mode `m`
      lease.runCfg (GF := GF) ρ.rd.kv.lm m ∧
      -- (no-mode N3 m5a) the deployment's auth setting off (the server runs at auth on, `NewServer.specG`;
      -- its store stays disabled, the KV invariant's `au = false → noAuthEnable`)
      ρ.rd.kv.au = false ∧
      -- (#90, the promise ghost's S3b, pg3) the KV names' lease timing constants `lt`'s (the cluster's, by
      -- default every deployment's): what the member's configuration's tie reads (`lease.minTTLCfg`); the
      -- names themselves agree between members by `kvCongr`
      memberLtOk ρ lt⌝ ∗
    -- (auth-lease S4, 2026-11-16) the cluster outside raft's no-snapshot mode (`cluster_alloc`'s)
    ⌜¬ clusterNoSnap γ.cl⌝ ∗
    -- (#90, the promise ghost's S6-b (1), pg12) in the revocable mode the member's registration right as
    -- the claims' spender (`NewServer.specG`'s `Hsp`), from the cluster's allocation
    (⌜ρ.rd.kv.lm = .revocable⌝ -∗ spRight ρ.rd.kv id) ∗
    -- (2026-10-27, the server port) the node API's boot token of the member and the server's raft
    -- invariant (until then raft's ghost state, its committed bootstrap log and the term budget)
    (nodeBoot γ.cl srvClusterN γ.vs ctxs id ∗ raftState γ.cl id RaftState.init ∗
      nodeVacant γ.cl id) ∗ srvRaftLogInv ρ.rd.raft ∗
    idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
    -- (etcd-dist D7) the prefix's generators' facts, on the member's machine
    idPfxInv ρ.ids.gen ρ.ids.pfx ∗
    idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ idNoZero ρ.ids ∗
    srvPropMint ρ.rd.raft ρ.ids ∗ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗
    idShare ρ.ids ∗ idWaitTok ρ.ids ∗
    -- (R9, 2026-11-07, the `lean` merge; `NewServer.specG`'s) the server's names of the store's
    -- state fresh (until then mvcc's `idxFresh E₀.γ.idx`) and the read names' certificate map
    -- (until then the store's, `ρ.rd.kv.cok = E₀.γ.cok`)
    srvApi.newServerStoreFreshA E₀.γs ∗
    ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗
    ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
    srvReadNamesFreshNK ρ.rd ∗ srvLateFresh ρ ∗ kvInv ρ.rd.raft ρ.rd.kv ∗
    -- (2026-10-27, the server port) the member's storage registry, empty, at the names' (`SrvRaft.reg`;
    -- until then `newServer` allocated it): a member's `bootstrap` joins its own
    ghostMapAuth γ.reg 1 (∅ : GMap Loc MemStorNamesRec) ∗
    -- (2026-10-26, D22 J2, R-loc) the member's snapshot directory, empty, at the names the
    -- cluster gives it (`SrvRaft.snapLoc`, `NewServer`'s)
    ∃ γd : GName, ⌜γ.snapLoc id = some γd⌝ ∗ ghostMapAuth γd 1 (∅ : GMap w64 Unit))

/-- **The lease subsystem's part of the built server, at the lease mode `m`** (persistent; the
closed lease example, 2026-11-02, `notes/lease-ex-plan.md`): (the lease-expiry plan's X2,
2026-11-04, the user's (a)) `NewServer`'s `lease.srvInv` at `m`, at some auth mode; until then its
reader side only (`srvLessorRd`, `lessorRdPool`), which the served lease reads take
(`raftLeaseRead_server`, `srvLeaseRd_lessorRd`), and which the monotone mode's grant takes whole
(`v3rpc.lessorGrantOkLM_server`). (Restart S7.2', 2026-11-14, the restarted-lessor check of
`notes/restart-s7-probe.md`, P3) Or, in the mode `none` only, the lessor at any first snapshot
(`lease.srvInvAt`): a restarted member's `NewLessor` recovers the image's leases
(`NewServer.specR`'s post), and the mode `none`'s consumers take only the reader side; the modes that
read the first snapshot (`lease.srvInv_first`, the lease-expiry example's `revocable`) keep a first
start's empty one. -/
def srvLeaseRd (s : Loc) (E : apply.AEnv GF) (m : lease.Mode) : IProp GF :=
  iprop(∃ on : Bool, lease.srvInv s E m ∨
    (⌜m = .none⌝ ∗ ∃ σ₀ : lease.LSnap, lease.srvInvAt s E m σ₀))

instance srvLeaseRd_persistent (s : Loc) (E : apply.AEnv GF) (m : lease.Mode) :
    Persistent (srvLeaseRd (GF := GF) s E m) := by
  unfold srvLeaseRd; infer_instance

/-- **The lessor's reader side, from `srvLeaseRd`** (what it was until X2). -/
theorem srvLeaseRd_lessorRd (s : Loc) (E : apply.AEnv GF) (m : lease.Mode) :
    srvLeaseRd (GF := GF) s E m ⊢
      srvLessorRd s (mvcc.api.mvccLeases E.γ) ∗ lease.lessorRdPool (mvcc.api.mvccLeases E.γ) := by
  unfold srvLeaseRd
  iintro ⟨%on, #H | ⟨-, %σ₀, #H⟩⟩
  · iapply lease.srvInv_lessorRd s E m $$ H
  · iapply lease.srvInvAt_lessorRd s E m σ₀ $$ H

/-- **The peers' round tripper, from `srvLeaseRd`** (2026-12-28): what a follower's `leaseTimeToLive` forwards
through. -/
theorem srvLeaseRd_peerRt (s : Loc) (E : apply.AEnv GF) (m : lease.Mode) :
    srvLeaseRd (GF := GF) s E m ⊢ srvPeerRt s := by
  unfold srvLeaseRd
  iintro ⟨%on, #H | ⟨-, %σ₀, #H⟩⟩
  · iapply lease.srvInv_peerRt s E m $$ H
  · iapply lease.srvInvAt_peerRt s E m σ₀ $$ H

/-- **`srvLeaseRd` from a first start's lessor** (`NewServer.spec`'s `lease.srvInv`). -/
theorem srvLeaseRd_of_srvInv (s : Loc) (E : apply.AEnv GF) (m : lease.Mode) (on : Bool) :
    lease.srvInv s E m ⊢ srvLeaseRd (GF := GF) s E m := by
  unfold srvLeaseRd
  iintro #H
  iexists on
  ileft
  iexact H

/-- **`srvLeaseRd` from a restarted lessor, in the mode `none`** (`NewServer.specR`'s
`lease.srvInvAt` at the recovered snapshot). -/
theorem srvLeaseRd_of_srvInvAt (s : Loc) (E : apply.AEnv GF) (on : Bool) (σ₀ : lease.LSnap) :
    lease.srvInvAt s E .none σ₀ ⊢ srvLeaseRd (GF := GF) s E .none := by
  unfold srvLeaseRd
  iintro #H
  iexists on
  iright
  isplitr
  · ipureintro; rfl
  iexists σ₀
  iexact H

/-- **A lease mode other than `none` reads a first start's lessor** (the lease-expiry example's
`lease.srvInv_first`). -/
theorem srvLeaseRd_srvInv (s : Loc) (E : apply.AEnv GF) (m : lease.Mode) (hm : m ≠ .none) :
    srvLeaseRd (GF := GF) s E m ⊢ ∃ on : Bool, lease.srvInv s E m := by
  unfold srvLeaseRd
  iintro ⟨%on, #H | ⟨%h, -⟩⟩
  · iexists on; iexact H
  · exact absurd h hm

/-- **What `http.Serve`'s request goroutines borrow until the peer address is served** (`served`):
nothing once it is, else `http.httpProcSlots` of the transport's serving resources (`srvServeRes`).
Named (restart S7.2', 2026-11-14) so that `memberBuilt` and a restart's `memberBuiltR` share one
count (`etc/bounds-check.py`). -/
def memberPeerServeRes (γn : NetNames GF) (τ : SrvTr GF) (served : Bool) : IProp GF :=
  if served then iprop(True) else iprop([∗list] _x ∈ List.replicate http.httpProcSlots (), srvServeRes γn τ)

/-- **A member built** (`newServer`'s success): the server `s` built by `NewServer` with the
request names `ρ` at an apply environment `E` agreeing with the stand-in `E₀`, auth off, from a
configuration `cfg` with the logger `lg`, no tracer options and no progress-notify interval:
`isServerBuilt` (from `NewServer`'s `srvBuilt` and `srvBuildGap`, at the bound `N`), what `Start` takes besides (the storage version monitor's backend access, the
monitors off, `lgMu`'s reader slot of the downgrade monitor and, rdslot, `adjustTicks`'s transport
slot: `srvMonitorRes`), and what `NewServer` left for serving
(`srvServeBuilt`) and for the member's place in the network `γn`
(`srvNetMember`, with its transport `τ`; 2026-10-24, rafthttp stage 6d: the raft loop's key to the
transport's `Send`, `srvTrKey`, under `γk`, one of the transport's reader tokens, `srvTrTok`, and
what `http.Serve`'s request goroutines borrow, `srvServeRes`, until the peer address is served:
`served`). (2026-11-02, the restart plan) The apply thread's starting state `ai₀ at₀ c₀ x₀`, a
first start's (`0` and the boot store) unless given: a restarted member's (`Restart.lean`). (The
lease-expiry plan's X2, 2026-11-04) The lease subsystem at the member's lease mode `m` (default
`none`; `memberBoot`'s). (2026-11-04, the restart plan's R2b-3d) And what `NewServer` kept for the
stop (its slot, `srvStop.keep`) at the raft wrapper's names, the configuration, the apply
environment and the transport key's name, which `Start` hands `run` (2026-11-05, R2c-3: until then a
parameter `K`, `True` unless given, and `memberBuiltS` the member with the slot). (Per-type stage B2,
2026-11-11) And `NewServer`'s raw serving stocks (`srvServeStock`). (Until per-type stage B3,
2026-11-11, also the watch service's 64 reader tokens, `srvWatchReaders`, and `srvServeBuilt`'s
64-stocks: the gRPC runs borrow the run pools.) -/
def memberBuilt (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (N : Nat) (served : Bool) (ai₀ at₀ c₀ : w64 := W64 0)
    (x₀ : apply.ApplyKV := bootKVOn) (m : lease.Mode := .none) :
    IProp GF :=
  iprop(∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
      (γrn : RNNames GF) (b : GoInterface) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
      (γk : GName) (τ : SrvTr GF) (γa : auth.AuthNames),
    ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧ ρ.rd.kv.au = false ∧ cfg.Logger' = lg ∧
      (cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false) ∧ cfg.WatchProgressNotifyInterval' = 0 ∧
      cfg.MaxTxnOps' = W64 128⌝ ∗
    srvServeStock s E ∗
    srvWatchBuilt s E ∗
    isServerBuiltM s γA ci TM E ρ ρ.rd (srvErM ρ E₀ ai₀ c₀ x₀ id (srvTrKey γn γk) (srvTrStopK γk))
      γrn b ai₀ at₀ c₀ x₀ N ∗
    srvServeBuilt s E cfg ∗ srvSVRes s E ∗ srvMonitorsOff s ∗ srvMonitorRes s ∗
    srvReadyCloser s E ∗ srvNetMember γn s id τ ∗ srvTrTok γn τ ∗
    memberPeerServeRes γn τ served ∗
    srvLeaseRd s E m ∗ srvStop.keep s cfg E γrn γk ∗
    -- (#92, 2026-12-17) the TLS fallback off: `NewServer.spec`'s post at the configuration's
    -- `ClientCertAuthEnabled`, which `newServer`'s literal leaves `false` (what `kv_servedNR` takes)
    srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false)

/-- **What the partitioner takes of a member** (2026-10-24, rafthttp stage 6d): its place in the
network (`srvNetMember`, with its transport `τ`) and one of its transport's reader tokens
(`srvTrTok`), which `CutPeer` and `MendPeer` borrow. -/
def srvPeerCtl (γn : NetNames GF) (s : Loc) (id : w64) : IProp GF :=
  iprop(∃ τ : SrvTr GF, srvNetMember γn s id τ ∗ srvTrTok γn τ)

/-- **The read loop's reader slots a started member keeps** (revoke-open F.1, 2026-11-06): the
server's count, `srvStartReadN` (`start_gives_views`'s; review round 1, S2: until then this body
spelled the server's arithmetic). Named, with its law `one_le_memberReadN`, so that the consumers
of `memberUp`'s and `kvServeStocks`'s stocks do not restate the count. An alias of the server's name,
deliberately (review round 2, N7): the hub's vocabulary, so that `memberUp`'s consumers name nothing
of the server; a change of the server's count is a change of `srvStartReadN` alone. (Per-type stage
B2, 2026-11-11, r5 §3.2's row `readMu`) Less the gRPC run pool's share, `srvRevokePoolN`
(`srvRunReadStock`), which `memberUp` holds apart. -/
def memberReadN : Nat := srvStartReadN - srvRevokePoolN

/-- The read loop's slots are at least one (until per-type stage B3 each consumer split off one gRPC
slot from them; the runs now borrow from the run pool). -/
theorem one_le_memberReadN : 1 ≤ memberReadN := by
  unfold memberReadN srvStartReadN
  rw [sync.rwmutex.actualMaxReaders_unseal]; unfold srvRevokePoolN backend.rdPoolN; omega

/-- `start`'s read-loop slots are the members' and the run pool's (`Start`'s split). -/
theorem srvStartReadN_split : srvStartReadN = memberReadN + srvRevokePoolN := by
  unfold memberReadN srvStartReadN
  rw [sync.rwmutex.actualMaxReaders_unseal]; unfold srvRevokePoolN backend.rdPoolN; omega

open Iris.ProofMode in
/-- **`start`'s read-loop slots, split** (per-type stage B2): the members' (`memberReadN`) and the
gRPC run pool's (`srvRunReadStock`). -/
theorem srvStartReaders_split (s : Loc) (γr : ReadNames) :
    ([∗list] _x ∈ List.replicate srvStartReadN (), srvReadReader (GF := GF) s γr) ⊢
      ([∗list] _x ∈ List.replicate memberReadN (), srvReadReader s γr) ∗ srvRunReadStock s γr := by
  rw [srvStartReadN_split, ← List.replicate_append_replicate]
  iintro H
  icases BigSepL.bigSepL_append.1 $$ H with ⟨H1, H2⟩
  iframe H1
  iunfold srvRunReadStock
  iexact H2

open Iris.ProofMode in
/-- **`Start`'s slots without the pool** (#99 boot4, 2026-12-19): the members' read-loop slots, the gRPC run pool's
raw share (`srvRunReadStock`) and the wait group's slots. -/
theorem srvStartReaders_offM (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) {nv : Bool} :
    srvStartReaders (GF := GF) s E γr false nv ⊢
      srvReadSlots s γr memberReadN ∗ srvRunReadStock s γr ∗
      srvWgSlots s (Int.toNat sync.rwmutex.actualMaxReaders - 3 - 2 * srvRevokePoolN) := by
  unfold srvStartReaders memberReadN
  simp only [Bool.false_eq_true, ↓reduceIte]
  iintro H
  iexact H

open Iris.ProofMode in
/-- **`Start`'s slots with the pool** (#99 boot4, 2026-12-19): the members' read-loop slots, the request pools built
at `Start` (of the member's kind `nv`, with the revocation's built part) and the wait group's slots. -/
theorem srvStartReaders_onM (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) {nv : Bool} :
    srvStartReaders (GF := GF) s E γr true nv ⊢
      srvReadSlots s γr memberReadN ∗
      (srvReqPools s E γr nv ∗ srvRevokeBuilt s E) ∗
      srvWgSlots s (Int.toNat sync.rwmutex.actualMaxReaders - 3 - 2 * srvRevokePoolN) := by
  unfold srvStartReaders memberReadN
  simp only [↓reduceIte]
  iintro H
  iexact H

/-- **A member started** (`Start`'s success from `memberBuilt`): the server `s` started with its
request names `ρ` (the wait registry's `γw`) at an apply environment `E` agreeing with the stand-in
`E₀`, auth off, built from a configuration `cfg` with the logger `lg`, no tracer options and no
progress-notify interval; what `Start` returns (the request and read views, the `GoAttach`
resources with the thread token, a `lgMu` reader slot, the read loop's readers) and what
`NewServer` left for serving (`srvServeBuilt`'s resources, its two `lgMu` slots spent on
`Start`; the watchable store, `srvWatchBuilt`), and its place in the network `γn`; (the lease-expiry
plan's X2, 2026-11-04) the lease subsystem at the member's lease mode `m` (default `none`);
(2026-11-05, the restart plan's R2c-4) and `Start`'s right to stop the server (`srvStopRight`, at
`E`, the member id `id` and the configuration's data directory), at the environment of the
serving stocks a stop request hands back. (Per-type stage B2, 2026-11-11, r5 §3.2-§3.3) And the gRPC
run pool's raw stocks: `NewServer`'s (`srvServeStock`, with the revocation's built part, from which a
run borrows the inner pool `I` at level 2, `srvRevokeBuilt_innerBorrow`, and `raftPool` at level 1)
and the read loop's share (`srvRunReadStock`), from which the serve step builds the run pool at
level 3 (`srvRunPool_init`; raw here, r5's D6, as a member that never serves builds none). The dist line's `memberUpL`/`memberUpAt`/`memberUpOnL`
(`dist/MemberLessor.lean`) hold the pool instead, built at `Start` (#85 S3, 2026-12-05): their peer routes borrow
from it (#102 item 6, 2026-12-27: a member that may stop lends them by `attach`, `srvReqPools`). (Until stage B3 also `srvServeBuilt`'s 64-stocks and the
watch service's 64 reader tokens: the gRPC runs borrow the run pools.) -/
def memberUp (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (m : lease.Mode := .none) : IProp GF :=
  iprop(∃ (E : apply.AEnv GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γw : GName),
    ⌜envAgree E E₀ ∧ ρ.kv.au = false ∧ (∃ γa, E.authMode = .on γa) ∧ cfg.Logger' = lg ∧
      (cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false) ∧ cfg.WatchProgressNotifyInterval' = 0 ∧
      cfg.MaxTxnOps' = W64 128⌝ ∗
    srvServeStock s E ∗ srvRunReadStock s ρ.rd ∗
    isServerReqM ρ.kv.au s E { ρ with wait := γw } ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗
    srvGoRes s ∗ srvLgReader s ∗
    ([∗list] _x ∈ List.replicate memberReadN (), srvReadReader s ρ.rd) ∗
    srvWatchBuilt s E ∗ srvServeFacts s E cfg ∗
    srvBemuReader s ∗
    srvPeerCtl γn s id ∗ srvLeaseRd s E m ∗
    -- (#102 item 6, 2026-12-27) with the requests' tickets, which the serve step makes the request pools from, the
    -- right given up (`memberUp_served`)
    (∃ (γg : GoNames) (dd : GoString), srvServeKit s E γg ∗ srvStopRight s γg E ρ.rd.raft.raft ρ id dd) ∗
    -- (#92, 2026-12-17) the TLS fallback off (`memberBuilt`'s; `memberUp_cca`)
    srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false)

/-- **A started member that will not serve, split for its stop** (R2c review F4, 2026-11-06): the
request view and the `GoAttach` resources (what `AppliedIndex()` and the goroutines need), and what a
stop request takes of it: the right to stop it (`srvStopRight`) at its apply environment `E`, which
has auth off. The rest of `memberUp` (its
serving stocks among it) is dropped. -/
theorem memberUp_stop (s : Loc) (ρ : ReqNames)
    (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF) (id : w64) (m : lease.Mode) :
    memberUp (GF := GF) s ρ E₀ lg γn id m ⊢
      (∃ (E : apply.AEnv GF) (γw : GName), isServerReqM ρ.kv.au s E { ρ with wait := γw } ∗ srvGoRes s) ∗
      ∃ (E : apply.AEnv GF) (γg : GoNames) (dd : GoString), srvStopRight s γg E ρ.rd.raft.raft ρ id dd := by
  iintro Hup
  iunfold memberUp at Hup
  icases Hup with ⟨%E, %cfg, %γw, %HEc, Hstk, -, #Hreq, -, -, Hgo, -, -, -, -, -, -, -, ⟨%γg, %dd, -, Hr⟩, -⟩
  isplitl [Hgo]
  · iexists E, γw
    iframe Hreq Hgo
  iexists E, γg, dd
  iframe Hr

/-- **The Lease service `v3rpc.Server` registered** (persistent; the closed lease example,
2026-11-02): its unary methods among the registrations `regs` (`leaseRegs`), on the
`*quotaLeaseServer` `ql` over the `*LeaseServer` `pl` of the server `s`, its header at the KV answers
`A` (`v3rpc.Server`'s post). -/
def grpcLeaseUp (s : Loc) (A : v3rpc.KVAns GF) (regs : List (GoString × GoFunc × GoInterface)) :
    IProp GF :=
  iprop(∃ (ql pl : Loc) (lcid lmid : w64), ⌜∀ x ∈ v3rpc.leaseRegs ql, x ∈ regs⌝ ∗
    v3rpc.quotaLeaseServerAt ql
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #pl⟩ s ∗
    v3rpc.leaseServerAt pl s A lcid lmid)

instance grpcLeaseUp_persistent (s : Loc) (A : v3rpc.KVAns GF)
    (regs : List (GoString × GoFunc × GoInterface)) : Persistent (grpcLeaseUp (GF := GF) s A regs) := by
  unfold grpcLeaseUp; infer_instance

/-- **etcd's unary interceptors refuse nothing on their own** (persistent; #92, 2026-12-17): the three
interceptors' `srvInterceptorNR`, which `v3rpc.Server.spec`'s post gives (the (ii) lead's S9, as
`grpcUpMAt` carries them), for the never-refusing run contracts of etcd's KV methods
(`client.etcd_kv_startedNR`). -/
def srvUnaryNR (s : Loc) (il im iu : GoFunc) : IProp GF :=
  iprop(srvInterceptorNR iu (levelTok 0) v3rpc.learnerReqOk ∗
    srvInterceptorNR il (srvLgReader s) v3rpc.learnerReqOk ∗
    (□ ∀ Q : GoInterface → IProp GF, srvInterceptorNR im iprop(True) Q))

instance srvUnaryNR_persistent (s : Loc) (il im iu : GoFunc) :
    Persistent (srvUnaryNR (GF := GF) s il im iu) := by
  unfold srvUnaryNR; infer_instance

/-- **What `v3rpc.Server` and `Listen` return** (the ghost step's input): the gRPC server `gs`
being built with etcd's interceptor chains and services (`v3rpc.Server.spec`'s postcondition, at
the configuration `C` `grpcCfgOk_of_started` gives: the KV answers of the server's views at
`E`, `ρ`, `γr`; the watch server's state `R` at `E`; per-type stage B3: no reader stock of the
watchable store any more, the watch runs borrow from the run pools), the
server's resources back, and the listener `lis` at `addr`; the unary chain etcd's by identity
(`v3rpc.etcdUnaryIcs`); (#92, 2026-12-17) the interceptors
refusing nothing on their own (`srvUnaryNR`, from `v3rpc.Server.spec`'s post), for `kv_servedNR`. -/
def grpcUp (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (gs : Loc)
    (lis : GoInterface) (addr : GoString) (cid mid : w64) (R : v3rpc.WSrv GF) : IProp GF :=
  iprop(∃ (C : v3rpc.GrpcCfg GF) (q p pw : Loc) (il im iu ims is : GoFunc) (svcs : List GoString)
      (regs sregs : List (GoString × GoFunc × GoInterface)),
    ⌜C.A = v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none ∧ C.E = E ∧
      (∀ x ∈ v3rpc.kvRegs q, x ∈ regs) ∧ v3rpc.watchSReg pw ∈ sregs ∧
      R.s = s ∧ R.E = E ∧ R.wsl = C.wsl ∧ R.tag = C.tag ∧
      ((regs ++ sregs).map Prod.fst).Nodup ∧ C.n = W64 128⌝ ∗
    v3rpc.grpcCfgOk s C ∗
    (grpcSrvNew gs [il, im, iu] [ims, is] svcs regs sregs ∗ netListenerAt lis addr) ∗
    v3rpc.quotaKVServerAt q
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
    v3rpc.kvServerIs p s C.A cid mid C.n ∗
    v3rpc.isWatchServer pw R ∗
    srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
    (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk im iprop(True) Q) ∗
    srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
    srvStreamInterceptorOk ims iprop(True) ∗ srvStreamInterceptorWOk is (levelTok 0) ∗
    srvLgReader s ∗ srvBemuReader s ∗ srvGoRes s ∗
    netAddrLeft addr ∗ grpcLeaseUp s C.A regs ∗ v3rpc.etcdUnaryIcs s [il, im, iu] ∗
    srvUnaryNR s il im iu)

/-- **What member `id`'s `NewServer` takes of the ghost state, with auth on** (the auth plan's
E3zb, 2026-10-28; `memberBoot`'s, `NewServer.specM true`'s): the start chain with the auth layer
enabled and the KV invariant in the mode `on` from the auth store's start state (`kvInv`, at
`srvAuthSt0`). -/
def memberBootOn (γ : SrvRaft) (ctxs : List (List w8))
    (ρ : ReqNames) (E₀ : apply.AEnv GF) (Φs : w64 → w64 → List w8 → GName → IProp GF) (id : w64)
    (m : lease.Mode := .none) (lt : LeaseTimeNames := {}) : IProp GF :=
  iprop(⌜ρ.rd.raft = ⟨γ, [], W64 0⟩ ∧
      ρ.rd.kv.c0 = W64 0 ∧ ρ.rd.kv.ch0 = apply.alarmChain true false false ∧
      ρ.rd.kv.log0 = [[], []] ∧
      ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) ∧ Φs ρ.ids.pfx = srvFloorFact E₀ ∧
      -- (R9, 2026-11-07, the `lean` merge) the stand-in's store witness the server's at the read
      -- names (`NewServer.specG`'s premise)
      E₀.Nx = srvApi.kvNx ρ.rd ∧
      -- (2026-11-02, the lease-grant plan's D2) `NewServer`'s premise on a cluster that grants
      -- leases (the open cases, `srvGrantOpen`): `alloc1`'s names grant none; (2026-11-04, the
      -- lease-expiry plan's Part C) as the lease subsystem's sealed premise, (auth-lease S4,
      -- 2026-11-16, Draft D8) at the mode `m`
      lease.runCfg (GF := GF) ρ.rd.kv.lm m ∧
      -- (no-mode N3 m5a) an auth-on deployment (`KVNames.au`)
      ρ.rd.kv.au = true ∧
      -- (#90 pg3) the lease timing constants `lt`'s (`memberBoot`'s)
      memberLtOk ρ lt⌝ ∗
    -- (#90 pg12) the spender's registration right (`memberBoot`'s)
    (⌜ρ.rd.kv.lm = .revocable⌝ -∗ spRight ρ.rd.kv id) ∗
    (nodeBoot γ.cl srvClusterN γ.vs ctxs id ∗ raftState γ.cl id RaftState.init ∗
      nodeVacant γ.cl id) ∗ srvRaftLogInv ρ.rd.raft ∗
    idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
    -- (etcd-dist D7) the prefix's generators' facts, on the member's machine
    idPfxInv ρ.ids.gen ρ.ids.pfx ∗
    idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ idNoZero ρ.ids ∗
    srvPropMint ρ.rd.raft ρ.ids ∗ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗
    idShare ρ.ids ∗ idWaitTok ρ.ids ∗
    -- (R9, 2026-11-07, the `lean` merge; `NewServer.specG`'s) the server's names of the store's
    -- state fresh (until then mvcc's `idxFresh E₀.γ.idx`) and the read names' certificate map
    -- (until then the store's, `ρ.rd.kv.cok = E₀.γ.cok`)
    srvApi.newServerStoreFreshA E₀.γs ∗
    ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗
    ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
    srvReadNamesFreshNK ρ.rd ∗ srvLateFresh ρ ∗ kvInv ρ.rd.raft ρ.rd.kv ∗
    ghostMapAuth γ.reg 1 (∅ : GMap Loc MemStorNamesRec) ∗
    ∃ γd : GName, ⌜γ.snapLoc id = some γd⌝ ∗ ghostMapAuth γd 1 (∅ : GMap w64 Unit))

/-- **The boot forms read only the lease timing's constants** (#90 pg3): `memberBoot` at two bundles with
the same `D` and `mt` is the same (a producer states it at the cluster's `γk.lt`, a consumer at the default). -/
theorem memberBoot_lt_congr (γ : SrvRaft) (ctxs : List (List w8)) (ρ : ReqNames) (E₀ : apply.AEnv GF)
    (Φs : w64 → w64 → List w8 → GName → IProp GF) (id : w64) (m : lease.Mode) {lt lt' : LeaseTimeNames}
    (hD : lt.D = lt'.D) (hmt : lt.mt = lt'.mt) :
    memberBoot γ ctxs ρ E₀ Φs id m lt = memberBoot γ ctxs ρ E₀ Φs id m lt' := by
  unfold memberBoot memberLtOk; rw [hD, hmt]

/-- `memberBootOn` reads only the lease timing's constants (`memberBoot_lt_congr`'s). -/
theorem memberBootOn_lt_congr (γ : SrvRaft) (ctxs : List (List w8)) (ρ : ReqNames) (E₀ : apply.AEnv GF)
    (Φs : w64 → w64 → List w8 → GName → IProp GF) (id : w64) (m : lease.Mode) {lt lt' : LeaseTimeNames}
    (hD : lt.D = lt'.D) (hmt : lt.mt = lt'.mt) :
    memberBootOn γ ctxs ρ E₀ Φs id m lt = memberBootOn γ ctxs ρ E₀ Φs id m lt' := by
  unfold memberBootOn memberLtOk; rw [hD, hmt]

/-- (#90 pg13) **The spender's registration right reads only the lease timing's names**: at two `kvCongr` KV
names it is the same (a member's from the cluster's, `memberBoot`'s carried right). -/
theorem spRight_of_kvCongr {γk γk' : KVNames} (id : w64) (h : kvCongr γk γk') :
    spRight (GF := GF) γk id = spRight γk' id := by
  unfold spRight; rw [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]

/-- (#90 pg13) **`memberBoot`'s carried right from the cluster's** (`memberBoot`'s, `memberBootOn`'s wand). -/
theorem spWand_of_kvCongr {γk γk' : KVNames} (id : w64) (h : kvCongr γk γk') :
    spRight (GF := GF) γk' id ⊢ (⌜γk.lm = .revocable⌝ -∗ spRight γk id) := by
  iintro Hs %_
  rw [spRight_of_kvCongr id h]
  iexact Hs

/-- (#90 pg13) **`memberBoot`'s carried right at a member's names, from the cluster's** (the producers'
`memberBoot_ofK`, `memberBootOn_ofMC`: the caller's wand at the cluster's mode `P`). -/
theorem spWand_congr {γk γk' : KVNames} {P : Prop} (id : w64) (h : kvCongr γk γk')
    (hP : γk.lm = .revocable → P) :
    (⌜P⌝ -∗ spRight (GF := GF) γk' id) ⊢ (⌜γk.lm = .revocable⌝ -∗ spRight γk id) := by
  iintro Hs %hr
  rw [spRight_of_kvCongr id h]
  iapply Hs
  ipureintro; exact hP hr

/-- (#90 pg13) **`memberBoot`'s carried right at the cluster's names**, from the right itself. -/
theorem spWand_intro {γk : KVNames} (id : w64) (P : Prop) :
    spRight (GF := GF) γk id ⊢ (⌜P⌝ -∗ spRight γk id) := by
  iintro Hs %_
  iexact Hs

/-- (#90 pg13) **`memberBoot`'s carried right, vacuous outside the revocable mode** (the crash first starts at
`.none`, the members that grant no lease). -/
theorem spWand_of_ne {γk : KVNames} (id : w64) (h : γk.lm ≠ .revocable) :
    ⊢ (⌜γk.lm = .revocable⌝ -∗ spRight (GF := GF) γk id) := by
  iintro %h'
  exact absurd h' h

/-- (#90 pg13) `spWand_of_ne` at a mode given apart from the names (`memberBoot_of_sliceK`'s premise at
`lm := .none`). -/
theorem spWand_vac {γk : KVNames} (id : w64) (P : Prop) (h : ¬ P) :
    ⊢ (⌜P⌝ -∗ spRight (GF := GF) γk id) := by
  iintro %h'
  exact absurd h' h

/-- **A member started with auth on** (the auth plan's E3zb, 2026-10-28; `memberUp`'s, from
`NewServer.specM true` and `Start.spec` at `.on γa`): at an apply environment in the mode `.on γa`, the
request and read views in the mode (`isServerReqM true`, `isServerReadM true`) and the store's range
check at a reader's lower bound (`srvAuthLb`), what `Serve.spec` takes at `E.authOn`; otherwise as
`memberUp` (per-type stage B2: with its raw run-pool stocks too). -/
def memberUpOn (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (γa : auth.AuthNames) (m : lease.Mode := .none) : IProp GF :=
  iprop(∃ (E : apply.AEnv GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γw : GName),
    ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧ cfg.Logger' = lg ∧ (cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false) ∧
      cfg.WatchProgressNotifyInterval' = 0 ∧
      cfg.MaxTxnOps' = W64 128⌝ ∗
    srvServeStock s E ∗ srvRunReadStock s ρ.rd ∗
    isServerReqM true s E { ρ with wait := γw } ∗ isServerReadM true s E ρ.rd ∗ srvAuthLb s E ∗
    srvGoRes s ∗ srvLgReader s ∗
    ([∗list] _x ∈ List.replicate memberReadN (), srvReadReader s ρ.rd) ∗
    srvWatchBuilt s E ∗ srvServeFacts s E cfg ∗
    srvBemuReader s ∗
    srvPeerCtl γn s id ∗
    -- (authkv's Main, 2026-10-30) the TLS fallback off (`ClientCertAuthEnabled` the
    -- configuration's `false`, `srvTLSId_false`) and the auth store's cost field (`BcryptCost()`'s)
    -- and (C1's A4, 2026-10-31) its `Authenticate` side (`srvAuthStoreOn`)
    □ (srvTLSId s -∗ False) ∗ srvAuthStoreOn s E.authMode E.RD ∗
    -- (auth-lease S4, 2026-11-16) the lessor's reader side at the lease mode (`memberUp`'s)
    srvLeaseRd s E m ∗
    -- (#102 item 6, 2026-12-27) the requests' tickets, the stop right given up (no example stops such a member)
    srvServeOpen s E)

/-- **What `v3rpc.Server` and `Listen` return, with auth on** (the auth plan's E3zb; `grpcUp`'s): at
the KV answers with auth on (`srvKVAnsOn … 0 none`), and with the Auth service's registrations on
the `*AuthServer` `pa` over the server (`authRegs`, `authServerIs`) and (auth-lease S3c, Draft §7.3)
the Lease service's (`grpcLeaseUp`, at the on answers: `client.etcd_lease_auth_served_on` serves its
grant and revocation with auth on). -/
def grpcUpOn (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (gs : Loc)
    (lis : GoInterface) (addr : GoString) (cid mid : w64) (R : v3rpc.WSrv GF) : IProp GF :=
  iprop(∃ (C : v3rpc.GrpcCfg GF) (q p pw pa : Loc) (il im iu ims is : GoFunc)
      (svcs : List GoString) (regs sregs : List (GoString × GoFunc × GoInterface)),
    ⌜C.A = v3rpc.srvKVAnsOn s E ρ γr (W64 0) [] .none 0 none ∧ C.E = E ∧
      (∀ x ∈ v3rpc.kvRegs q, x ∈ regs) ∧ (∀ x ∈ v3rpc.authRegs pa, x ∈ regs) ∧
      v3rpc.watchSReg pw ∈ sregs ∧ R.s = s ∧ R.E = E ∧ R.wsl = C.wsl ∧ R.tag = C.tag ∧
      ((regs ++ sregs).map Prod.fst).Nodup ∧ C.n = W64 128⌝ ∗
    v3rpc.grpcCfgOk s C ∗
    grpcSrvNew gs [il, im, iu] [ims, is] svcs regs sregs ∗
    v3rpc.quotaKVServerAt q
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
    v3rpc.kvServerIs p s C.A cid mid C.n ∗
    v3rpc.authServerIs pa s ∗
    v3rpc.isWatchServer pw R ∗
    srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
    (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk im iprop(True) Q) ∗
    srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
    srvStreamInterceptorOk ims iprop(True) ∗ srvStreamInterceptorWOk is (levelTok 0) ∗
    srvLgReader s ∗ srvBemuReader s ∗ srvGoRes s ∗
    netListenerAt lis addr ∗ netAddrLeft addr ∗ grpcLeaseUp s C.A regs)


/-- **What `v3rpc.Server` and `Listen` return, in the auth mode `on`** (the auth component's stage 5;
`grpcUp`'s and `grpcUpOn`'s, what `Serve.spec` gives the caller's ghost step): at the KV answers in
the mode (`srvKVAnsM on … 0 none`), with the Auth service's registrations and the Lease service's
(`grpcLeaseUp`), and (#92) the interceptors refusing nothing on their own (`srvUnaryNR`). `grpcUpM_false`
and `grpcUpM_true` give `grpcUp` and `grpcUpOn`. -/
def grpcUpM (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (gs : Loc)
    (lis : GoInterface) (addr : GoString) (cid mid : w64) (R : v3rpc.WSrv GF) : IProp GF :=
  iprop(∃ (C : v3rpc.GrpcCfg GF) (q p pw pa : Loc) (il im iu ims is : GoFunc)
      (svcs : List GoString) (regs sregs : List (GoString × GoFunc × GoInterface)),
    ⌜C.A = v3rpc.srvKVAnsM on s E ρ γr wl (W64 0) [] .none 0 none ∧ C.E = E ∧
      (∀ x ∈ v3rpc.kvRegs q, x ∈ regs) ∧ (∀ x ∈ v3rpc.authRegs pa, x ∈ regs) ∧
      v3rpc.watchSReg pw ∈ sregs ∧ R.s = s ∧ R.E = E ∧ R.wsl = C.wsl ∧ R.tag = C.tag ∧
      ((regs ++ sregs).map Prod.fst).Nodup ∧ C.n = W64 128⌝ ∗
    v3rpc.grpcCfgOk s C ∗
    grpcSrvNew gs [il, im, iu] [ims, is] svcs regs sregs ∗
    v3rpc.quotaKVServerAt q
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
    v3rpc.kvServerIs p s C.A cid mid C.n ∗
    v3rpc.authServerIs pa s ∗
    v3rpc.isWatchServer pw R ∗
    srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
    (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk im iprop(True) Q) ∗
    srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
    srvStreamInterceptorOk ims iprop(True) ∗ srvStreamInterceptorWOk is (levelTok 0) ∗
    srvLgReader s ∗ srvBemuReader s ∗ srvGoRes s ∗
    netListenerAt lis addr ∗ netAddrLeft addr ∗ grpcLeaseUp s C.A regs ∗
    v3rpc.etcdUnaryIcs s [il, im, iu] ∗ srvUnaryNR s il im iu)

/-- **What `v3rpc.Server` returns, with what the caller has of the listener it will be served on** (`LP`: any resource, of the names of the
services registered; real start-up P11,
2026-12-25): `grpcUpM`'s, and etcd's own unary interceptor refusing nothing on its own (`srvInterceptorNR`, `v3rpc.Server.spec`'s post: the (ii)
lead's S9), which `Serve_dist.servesOff.law` uses for the KV entries (#84 part 2, B follow-up, 2026-12-06). Nothing here depends on the listener.
`embed`'s `serve` serves it on a listener of cmux's, `etcdstart.Serve` on its own (`grpcUpMAt`). -/
abbrev grpcUpMOn (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (gs : Loc)
    (LP : List GoString → IProp GF) (cid mid : w64) (R : v3rpc.WSrv GF)
    (extra : Loc → v3rpc.GrpcCfg GF → Loc → IProp GF := fun _ _ _ => iprop(True)) : IProp GF :=
  iprop(∃ (C : v3rpc.GrpcCfg GF) (q p pw pa : Loc) (il im iu ims is : GoFunc)
      (svcs : List GoString) (regs sregs : List (GoString × GoFunc × GoInterface)),
    ⌜C.A = v3rpc.srvKVAnsM on s E ρ γr wl (W64 0) [] .none 0 none ∧ C.E = E ∧
      (∀ x ∈ v3rpc.kvRegs q, x ∈ regs) ∧ (∀ x ∈ v3rpc.authRegs pa, x ∈ regs) ∧
      v3rpc.watchSReg pw ∈ sregs ∧ R.s = s ∧ R.E = E ∧ R.wsl = C.wsl ∧ R.tag = C.tag ∧ R.mid = C.mid ∧
      ((regs ++ sregs).map Prod.fst).Nodup ∧ C.n = W64 128⌝ ∗
    v3rpc.grpcCfgOk s C ∗
    grpcSrvNew gs [il, im, iu] [ims, is] svcs regs sregs ∗
    v3rpc.quotaKVServerAt q
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
    v3rpc.kvServerIs p s C.A cid mid C.n ∗
    v3rpc.authServerIs pa s ∗
    v3rpc.isWatchServer pw R ∗
    srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
    (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk im iprop(True) Q) ∗
    srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
    srvInterceptorNR iu (levelTok 0) v3rpc.learnerReqOk ∗
    srvInterceptorNR il (srvLgReader s) v3rpc.learnerReqOk ∗
    (□ ∀ Q : GoInterface → IProp GF, srvInterceptorNR im iprop(True) Q) ∗
    srvStreamInterceptorOk ims iprop(True) ∗ srvStreamInterceptorWOk is (levelTok 0) ∗
    srvLgReader s ∗ srvBemuReader s ∗ srvGoRes s ∗
    LP svcs ∗ grpcLeaseUp s C.A regs ∗
    v3rpc.etcdUnaryIcs s [il, im, iu] ∗
    -- Keep the actual registered Maintenance receiver with any evidence
    -- the constructor retained. The other service witnesses are shared.
    ∃ (ql pc pm : Loc), ⌜v3rpc.serverRegsOk q pw ql pc pa pm regs sregs⌝ ∗ extra s C pm)

/-- **What `v3rpc.Server` and `Listen` return at an address whose protocols are set** (#84 part 2,
step C, 2026-12-05; `Serve.specAt`'s ghost step input): `grpcUpMOn` with the listener open at `addr`
(`netListenerOpen`, what `net.Listen.specProto` gives), in place of `grpcUpM`'s `netListenerAt lis addr ∗ netAddrLeft
addr` (an unreserved address's claim and leftover, which a set address does not have). -/
def grpcUpMAt (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (gs : Loc)
    (lis : GoInterface) (addr : GoString) (cid mid : w64) (R : v3rpc.WSrv GF)
    (extra : Loc → v3rpc.GrpcCfg GF → Loc → IProp GF := fun _ _ _ => iprop(True)) : IProp GF :=
  grpcUpMOn on s E ρ γr wl gs (fun _ => netListenerOpen lis addr) cid mid R extra

open Iris.ProofMode in
/-- **`grpcUpM` at the deployment's auth setting is `grpcUp`** (a bridge; no-mode N3 m5a: both at
the KV answers `srvKVAnsM ρ.kv.au`, until then `grpcUpM false` moved to the off answers): the Auth
service dropped. -/
theorem grpcUpM_false (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (gs : Loc)
    (lis : GoInterface) (addr : GoString) (cid mid : w64) (R : v3rpc.WSrv GF) :
    grpcUpM ρ.kv.au s E ρ γr wl gs lis addr cid mid R ⊢ grpcUp s E ρ γr wl gs lis addr cid mid R := by
  iintro H
  iunfold grpcUpM at H
  icases H with ⟨%C, %q, %p, %pw, %pa, %il, %im, %iu, %ims, %is, %svcs, %regs, %sregs, %HC, #Hc,
    Hn, #Hq, #Hk, -, #Hw, #Hil, #Him, #Hiu, #Hims, #His, Hlg, Hbe, Hgo, Hlis, Hleft, #Hlu, #Hics, #Hnr⟩
  obtain ⟨hA, hE, hkv, -, hw, h6, h7, h8, h9⟩ := HC
  iunfold grpcUp
  iexists C, q, p, pw, il, im, iu, ims, is, svcs, regs, sregs
  isplitr
  · ipureintro; exact ⟨hA, hE, hkv, hw, h6, h7, h8, h9⟩
  isplitr
  · iexact Hc
  isplitl [Hn Hlis]
  · iframe Hn Hlis
  iframe; iframe #

open Iris.ProofMode in
/-- **`grpcUpM` with auth on is `grpcUpOn`** (a bridge): the configuration, the `*kvServer` and
the Lease service moved to the on answers (through `raftKV_srvKVAnsM_true`, `leaseServerAt_revR`;
auth-lease S3c: until then the Lease service dropped). -/
theorem grpcUpM_true (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (gs : Loc)
    (lis : GoInterface) (addr : GoString) (cid mid : w64) (R : v3rpc.WSrv GF) :
    grpcUpM true s E ρ γr none gs lis addr cid mid R ⊢ grpcUpOn s E ρ γr gs lis addr cid mid R := by
  iintro H
  iunfold grpcUpM at H
  icases H with ⟨%C, %q, %p, %pw, %pa, %il, %im, %iu, %ims, %is, %svcs, %regs, %sregs, %HC, #Hc,
    Hn, #Hq, #Hk, #Has, #Hw, #Hil, #Him, #Hiu, #Hims, #His, Hlg, Hbe, Hgo, Hlis, Hleft, #Hlu, -, -⟩
  obtain ⟨hA, hE, hkv, hau, hw, h6, h7, h8, h9⟩ := HC
  have hk : v3rpc.raftKV s C.A ⊢
      v3rpc.raftKV s (v3rpc.srvKVAnsOn s E ρ γr (W64 0) [] .none 0 none) := by
    rw [hA]; exact v3rpc.raftKV_srvKVAnsM_true s E ρ γr (W64 0) [] .none 0 none
  have hR : C.A.revR = (v3rpc.srvKVAnsOn (GF := GF) s E ρ γr (W64 0) [] .none 0 none).revR := by
    rw [hA]; rfl
  iunfold grpcUpOn
  iexists { C with A := v3rpc.srvKVAnsOn s E ρ γr (W64 0) [] .none 0 none }, q, p, pw, pa, il, im,
    iu, ims, is, svcs, regs, sregs
  isplitr
  · ipureintro; exact ⟨rfl, hE, hkv, hau, hw, h6, h7, h8, h9⟩
  isplitr
  · iapply v3rpc.grpcCfgOk_A s C _ hk $$ Hc
  ihave #Hk' := v3rpc.kvServerIs_mono p s C.A _ cid mid C.n hR hk $$ Hk
  iframe; iframe #
  have hl : ∀ pl lcid lmid, v3rpc.leaseServerAt (GF := GF) pl s C.A lcid lmid =
      v3rpc.leaseServerAt pl s (v3rpc.srvKVAnsOn s E ρ γr (W64 0) [] .none 0 none) lcid lmid :=
    fun pl lcid lmid => v3rpc.leaseServerAt_revR pl s _ _ lcid lmid hR
  unfold grpcLeaseUp
  simp only [hl]
  iexact Hlu


/-! ### A served address's table, for its bridges (phase 7's switch, SW1, 2026-11-24)

Since the switch a bridge's address serves its target's service table (`bridge.New`), and a
registration is read off the dialed address's own table: there is no law transporting a registration
from one address to another (the protocols are opaque, `notes/phase7-endstate.md` §1.5 item 5). So
what a member serves is given relative to its table: `tableAt c P` is the single-process start's
table term at `c` (`grpcServerAt`) with `P` at every address serving that term, and a bridge set to
the term (`grpcServerAt_bridge`) serves `P`. -/

/-- **`P` at every address serving the table `c` serves** (persistent; see above; since #92,
2026-12-17, the term with its never-refusing flags `nrs`). -/
def tableAt (c : GoString) (P : GoString → IProp GF) : IProp GF :=
  iprop(∃ (ics : List GoFunc) (regs : List (GoString × GoFunc × GoInterface))
      (tys : GoString → Option (ProtoMsgT GF × ProtoMsgT GF)) (sms : List (GrpcStreamMethod GF))
      (nrs : GoString → Bool),
    grpcServerAt c ics regs tys sms nrs ∗ □ ∀ a, grpcServerAt a ics regs tys sms nrs ={⊤}=∗ P a)

instance tableAt_persistent (c : GoString) (P : GoString → IProp GF) :
    Persistent (tableAt (GF := GF) c P) := by
  unfold tableAt; infer_instance

open Iris.ProofMode in
/-- `P` at the table's own address. -/
theorem tableAt_self (c : GoString) (P : GoString → IProp GF) :
    tableAt (GF := GF) c P ⊢ |={⊤}=> P c := by
  iintro #H
  iunfold tableAt at H
  icases H with ⟨%ics, %regs, %tys, %sms, %nrs, #Hc, #Hw⟩
  iapply Hw $$ %c Hc

open Iris.ProofMode in
/-- A table's `P` gives a weaker `Q`. -/
theorem tableAt_mono (c : GoString) (P Q : GoString → IProp GF) :
    tableAt (GF := GF) c P ∗ □ (∀ a, P a ={⊤}=∗ Q a) ⊢ tableAt c Q := by
  iintro ⟨#H, #Hpq⟩
  iunfold tableAt at H
  icases H with ⟨%ics, %regs, %tys, %sms, %nrs, #Hc, #Hw⟩
  iunfold tableAt
  iexists ics, regs, tys, sms, nrs
  iframe Hc
  iintro !> %a #Ha
  try dsimp only
  imod Hw $$ %a Ha with HP
  iapply Hpq $$ %a HP

open Iris.ProofMode Net in
/-- **A bridge's address set to its target's table** (phase 7's switch, SW1): what `Listen` left at
`b` (`netAddrLeft`) sets `b`'s protocols to those of the table term `c` serves, at `c`'s net names
(`grpc_addr_set_tok`, the registry and slot map from `c`'s, `grpcAddrAt_regCtx`, `grpcAddrAt_slots`): `b` serves the term
(`grpcServerAt`), and both addresses serve one table, what `bridge.New` takes. -/
theorem grpcServerAt_bridge (b c : GoString) (ics : List GoFunc)
    (regs : List (GoString × GoFunc × GoInterface))
    (tys : GoString → Option (ProtoMsgT GF × ProtoMsgT GF)) (sms : List (GrpcStreamMethod GF))
    (nrs : GoString → Bool := fun _ => false) :
    netAddrLeft b ∗ grpcServerAt (GF := GF) c ics regs tys sms nrs ⊢
      |={⊤}=> grpcServerAt b ics regs tys sms nrs ∗
        ∃ (_ : HasExt netExt) (π : NetProtoGS) (σ : NetSlotGS),
          grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) b (grpcStartSvc ics regs tys sms nrs) ∗
          grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) c (grpcStartSvc ics regs tys sms nrs) := by
  iintro ⟨Hleft, #Hc⟩
  iunfold grpcServerAt at Hc
  icases Hc with ⟨%hX, %π, %σ, #Ha⟩
  iunfold netAddrLeft at Hleft
  icases Hleft with ⟨%hX', Hp, #Hv, #Hti⟩
  have h : hX' = hX := proof_irrel _ _
  subst h
  ihave #Hreg := grpcAddrAt_regCtx (Gg := hG.goose_globalGS) c _ $$ Ha
  ihave #Hsl := grpcAddrAt_slots (Gg := hG.goose_globalGS) c _ $$ Ha
  imod grpc_addr_set_tok (Gg := hG.goose_globalGS) (π := π) (σ := σ) ⊤ b
    (grpcStartSvc ics regs tys sms nrs) $$ Hreg Hsl Hp Hv Hti with #Hb
  imodintro
  isplitl []
  · unfold grpcServerAt; iexists _, π, σ; iexact Hb
  iexists _, π, σ
  iframe Hb Ha

/-- **The level-0 token of a member's `GoAttach` resources, lent out** (decision 1b, 2026-11-24): the
thread holding `srvGoRes` (its own thread token, given to `Start`) borrows its level 0 for its client
calls; `GoAttach` uses only the levels from 1 (`GoAttachTok.lean`). -/
theorem srvGoRes_level0 (s : Loc) :
    srvGoRes (GF := GF) s ⊢ levelTok 0 ∗ (levelTok 0 -∗ srvGoRes s) := by
  iintro H
  iunfold srvGoRes at H
  icases H with ⟨Hwg, Htok⟩
  icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨H0, Ht1⟩
  iframe H0
  iintro H0
  iunfold srvGoRes
  iframe Hwg
  iapply (threadTok_level0 (GF := GF)).2
  iframe

end defs

end etcdstart
end EtcdGrove
end Perennial
