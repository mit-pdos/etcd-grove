/-
**A deployment's command line meets `startEtcd`'s conditions** (p2-su-start, 2026-12-25; Lean-first, no Rocq counterpart): for member `m` of a
well-formed deployment `d`, with the configuration `memberArgCfg c`, that is `c = configOf d m _` without its metrics address, `mainArgs` leaves a state with `etcdmain.startMore`
(`memberArgs_startMore`), what `startEtcd` needs beyond the flags' own checks. All of it is computed from `Deployment.WellFormed`: at most 1000 members, names of at most
200 bytes, addresses of at most 255.

The metrics address is left out because `--listen-metrics-urls` starts a listener that `embed.StartEtcd`'s proof does not cover (`startMore.metrics`).
Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.MemberStart

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI
open github_com.mit_pdos.etcd_grove.examples.etcd.dist etcdstart etcdmain

/-! ## Lengths -/

theorem sum_le_len_mul (l : List Nat) (B : Nat) (h : ∀ x ∈ l, x ≤ B) : l.sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    rw [List.sum_cons, List.length_cons, Nat.add_mul]
    omega

theorem clusterStr_len_le (es : List (GoString × GoString)) (B : Nat) (h : ∀ e ∈ es, (types.entryStr e).length ≤ B) :
    (types.clusterStr es).length ≤ es.length * (B + 1) := by
  induction es with
  | nil => simp [types.clusterStr_nil]
  | cons e es ih =>
    have h1 := h e (by simp)
    cases es with
    | nil => rw [types.clusterStr_single, List.length_cons, List.length_nil]; omega
    | cons f es =>
      have h2 := ih fun x hx => h x (by simp [hx])
      rw [types.clusterStr_cons, List.length_append, List.length_cons, List.length_cons (a := e), Nat.add_mul]
      omega

theorem urlsAt_len_le (es : List (GoString × GoString)) (n : GoString) : (types.urlsAt es n).length ≤ es.length := by
  unfold types.urlsAt
  rw [List.length_map]
  exact List.length_filter_le _ _

theorem durationText_ne_nil (u : Nat) : time.durationText u ≠ [] := by
  unfold time.durationText
  dsimp only
  repeat' split
  all_goals simp

/-- A member's name has no `,` and no `=`. -/
theorem nameOk_plain {n : GoString} (h : typed.nameOk n = true) : W8 44 ∉ n ∧ W8 61 ∉ n := by
  unfold typed.nameOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  constructor
  · intro hc; have := h.2 _ hc; revert this; decide
  · intro hc; have := h.2 _ hc; revert this; decide

section pure
variable [GooseExts]

/-- A cluster of at most 1000 entries, of names and URLs of at most 1000 bytes, fits. -/
theorem clusterFits_of_le [GoGlobalContext] (es : List (GoString × GoString)) (hn : es.length ≤ 1000)
    (he : ∀ e ∈ es, e.1.length ≤ 1000 ∧ e.2.length ≤ 1000) : embed.clusterFits es := by
  intro M urls ⟨hdom, hurls⟩
  have hd : M.domList.length ≤ 1000 := by
    have h1 := (GMap.nodup_dom_list M).length_le_of_subset (l₂ := es.map (·.1)) fun k hk =>
      (hdom k).1 ((GMap.mem_dom_list M k).1 hk)
    rw [List.length_map] at h1; omega
  have hlen : ∀ k ∈ M.domList, (urls k).length ≤ 1000 := fun k hk => by
    have h1 := (hurls k ((GMap.mem_dom_list M k).1 hk)).1
    have h2 := urlsAt_len_le es k
    omega
  constructor
  · have h1 := sum_le_len_mul (M.domList.map fun k => (urls k).length) 1000 fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      exact hlen k hk
    rw [List.length_map] at h1
    have h2 : M.domList.length * 1000 ≤ 1000 * 1000 := Nat.mul_le_mul_right _ hd
    omega
  · unfold types.urlsMapStrLen
    have h1 := sum_le_len_mul (M.domList.map fun k => ((urls k).map (types.urlPieceLen k)).sum) (1000 * 2002) fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      have hk' := (GMap.mem_dom_list M k).1 hk
      have h2 := sum_le_len_mul ((urls k).map (types.urlPieceLen k)) 2002 fun y hy => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
        obtain ⟨s, hs, hsu⟩ := (hurls k hk').2 u hu
        have h3 := he _ (types.urlsAt_mem es k s hs)
        have h4 : s = go!"http://" ++ u.Host' := hsu.2.2.2.2.2.2.2.2.2.2.2
        unfold types.urlPieceLen
        rw [← h4]
        have h5 : k.length ≤ 1000 := h3.1
        have h6 : s.length ≤ 1000 := h3.2
        omega
      rw [List.length_map] at h2
      have h7 : (urls k).length * 2002 ≤ 1000 * 2002 := Nat.mul_le_mul_right _ (hlen k hk)
      exact Nat.le_trans h2 h7
    rw [List.length_map] at h1
    have h2 : M.domList.length * (1000 * 2002) ≤ 1000 * (1000 * 2002) := Nat.mul_le_mul_right _ hd
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (by decide)

/-- The gate that the flag sets holds the flag's three features. -/
theorem setGates_corruptionGates (b1 b2 b3 : Bool) :
    featuregate.setGates serverGateKnown ∅ (corruptionGates b1 b2 b3) = corruptionGates b1 b2 b3 := by
  unfold corruptionGates
  rw [featuregate.setGates_insert _ _ _ _ _ (by decide) (by decide), featuregate.setGates_insert _ _ _ _ _ (by decide) (by decide),
    featuregate.setGates_insert _ _ _ _ _ (by decide) (by decide), featuregate.setGates_empty]

omit [GooseExts] in
theorem gateLines_corruptionGates_len (b1 b2 b3 : Bool) :
    (go!",".intercalate (featuregate.gateLines (corruptionGates b1 b2 b3))).length < 2 ^ 61 := by
  have h0 : featuregate.gateLines (corruptionGates b1 b2 b3) =
      (corruptionGates b1 b2 b3).toList.filterMap fun kv => some (featuregate.gateLine kv.1 kv.2) := by
    unfold featuregate.gateLines
    rw [← List.filterMap_eq_map]; rfl
  rw [h0, featuregate.length_intercalate_perm _ (featuregate.toList_perm_keys (corruptionGates b1 b2 b3)
    [go!"NonBlockingDefrag", go!"CompactHashCheck", go!"InitialCorruptCheck"] (fun k v => some (featuregate.gateLine k v))
    (fun k => by
      unfold corruptionGates
      simp only [GMap.lookup_insert_eq_iff]
      by_cases h1 : go!"NonBlockingDefrag" = k
      · subst h1; simp
      by_cases h2 : go!"CompactHashCheck" = k
      · subst h2; simp
      by_cases h3 : go!"InitialCorruptCheck" = k
      · subst h3; simp
      simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3])
    (by decide))]
  cases b1 <;> cases b2 <;> cases b3 <;> decide

/-! ## The deployment's command line -/

/-- `c` without its metrics address. -/
abbrev memberArgCfg (c : server.Config) : server.Config := { c with Health' := go!"" }

/-- **A well-formed deployment's configurations are accepted** by `Args`' flags. -/
theorem configOf_argsOk {d : Deployment} (Hd : d.WellFormed) {m : Member} (hm : m ∈ d.members) (cl : GoSlice) :
    cfgArgsOk (memberArgCfg (configOf d m cl)) ∧ 0 ≤ sint.Z d.cfg.retention := by
  obtain ⟨hp, hc⟩ := Hd.peerAddrs.2 m hm
  have hck := Hd.checkPeriods
  obtain ⟨⟨t, he, hw⟩, -⟩ := Hd
  have henc := he.2.2.1.1
  have hsup : t.cfg.Supported := hw.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcomp := hsup.1
  have hmode : 0 ≤ sint.Z d.cfg.retention ∧
      (d.cfg.retention ≠ W64 0 → d.cfg.compactorMode = go!"revision" ∨ d.cfg.compactorMode = go!"periodic") := by
    cases hk : t.cfg.compactor with
    | off =>
      rw [hk] at henc
      have henc' : sint.Z d.cfg.retention = 0 := henc
      exact ⟨by omega, fun h => absurd (by word) h⟩
    | revision r =>
      rw [hk] at henc hcomp
      have h1 : sint.Z d.cfg.retention = r := henc.2.1
      have h2 : 1 ≤ r := hcomp.1
      exact ⟨by omega, fun _ => .inl henc.1⟩
    | periodic p =>
      rw [hk] at henc hcomp
      have h1 : sint.Z d.cfg.retention = p := henc.2.1
      have h2 : 10 ≤ p := hcomp.1
      exact ⟨by omega, fun _ => .inr henc.1⟩
  have hq : sint.Z d.cfg.quota = t.cfg.quota := he.2.2.1.2.2.2.2.2.2
  have hq0 : 0 ≤ sint.Z d.cfg.quota := by omega
  exact ⟨{ peer := addrOk_ipv4HostPort hp, client := addrOk_ipv4HostPort hc, health := .inl rfl, corrupt := hck.1, quota := hq0, mode := hmode.2 }, hmode.1⟩

/-- What the proof picks for the deployment's command line. -/
abbrev memberPick (d : Deployment) : StartPick :=
  { es := clusterEntries (d.members.map peerOf), vn := W16 771, vx := W16 0, ret := d.cfg.retention }

/-- **The command line of member `m` meets `startEtcd`'s conditions.** -/
theorem memberArgs_startMore [GoGlobalContext] {d : Deployment} (Hd : d.WellFormed) {m : Member} (hm : m ∈ d.members) (cl : GoSlice)
    (r0 : embed.CfgRefs) (lvl : GoString) :
    startMore (applyArgs (mainSt0 r0 lvl) (mainArgs (memberArgCfg (configOf d m cl)) (d.members.map peerOf))) (memberPick d) := by
  obtain ⟨hok, hret0⟩ := configOf_argsOk Hd hm cl
  obtain ⟨-, -, hnames, hmax, hnl⟩ := Hd.members
  have hpa := Hd.peerAddrs.2
  have hub := Hd.urlBounds
  obtain ⟨hv, -, hg⟩ := applyArgs_mainArgs (memberArgCfg (configOf d m cl)) (d.members.map peerOf) r0 lvl
  have hc := parsedCfg_mainArgs (memberArgCfg (configOf d m cl)) (d.members.map peerOf) r0 lvl { r0 with
    listenClientHttp := slice.nil, listenMetrics := slice.nil, endpoints := slice.nil, cipherSuites := slice.nil,
    clientHostnames := slice.nil, peerCNs := slice.nil, peerHostnames := slice.nil } ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hent : ∀ e ∈ clusterEntries (d.members.map peerOf), W8 44 ∉ e.1 ∧ W8 61 ∉ e.1 ∧ types.plainPeerURL e.2 ∧
      e.1.length ≤ 200 ∧ e.2.length ≤ 1000 := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, h2⟩ := nameOk_plain (hnames m' hm')
    refine ⟨h1, h2, addrOk_plainPeerURL (hpa m' hm').1, hnl m' hm', ?_⟩
    obtain ⟨⟨t, het, hw⟩, -⟩ := Hd
    have e := typed.Deployment.addrs_encodes het
    have hlen : ∀ a ∈ t.addrs, a.length ≤ typed.maxLen := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h3 := hlen m'.peer (by rw [e]; exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m', hm', by simp⟩))
    change (go!"http://" ++ m'.peer).length ≤ 1000
    rw [List.length_append]
    have h4 : (go!"http://" : GoString).length = 7 := rfl
    have h5 : typed.maxLen ≤ 900 := by decide
    omega
  have hcnt : (clusterEntries (d.members.map peerOf)).length ≤ 1000 := by
    unfold clusterEntries; rw [List.length_map, List.length_map]; exact hmax
  have hrt := embedCfg_retention (memberArgCfg (configOf d m cl)) (d.members.map peerOf) { r0 with
    listenClientHttp := slice.nil, listenMetrics := slice.nil, endpoints := slice.nil, cipherSuites := slice.nil,
    clientHostnames := slice.nil, peerCNs := slice.nil, peerHostnames := slice.nil } hret0 hok.mode
  rw [← hc] at hrt
  have hname := congrArg (·.Name') hc
  refine
    { metrics := ?_, httpUrls := ?_, minVersion := ?_, maxVersion := ?_, noAutoTLS := ?_, noPeerTLS := ?_, clients := ?_, noSocketOpts := ?_, noHandlers := ?_, noPprof := ?_,
      basicMetrics := ?_, noTracing := ?_, walDir := ?_, cluster := ?_, entries := fun e he => ⟨(hent e he).1, (hent e he).2.1, (hent e he).2.2.1⟩
      clusterLen := ?_, clusterFits := ?_, hasRetention := ?_, retention := hrt, tick := ?_, dirLen := ?_, gateLen := ?_, noLocalAddr := ?_ }
  · rw [hv]; rfl
  · rw [hv]; rfl
  · exact (congrArg (fun e => tlsutil.versionOf e.TlsMinVersion') hc).trans (show tlsutil.versionOf go!"TLS1.2" = some (W16 771) by decide)
  · exact (congrArg (fun e => tlsutil.versionOf e.TlsMaxVersion') hc).trans (show tlsutil.versionOf go!"" = some (W16 0) by decide)
  · exact ⟨congrArg (·.ClientAutoTLS') hc, congrArg (·.PeerAutoTLS') hc⟩
  · exact ⟨congrArg (·.PeerTLSInfo'.CertFile') hc, congrArg (·.PeerTLSInfo'.KeyFile') hc⟩
  · exact ⟨⟨congrArg (·.ClientTLSInfo'.CertFile') hc, congrArg (·.ClientTLSInfo'.KeyFile') hc⟩, congrArg (·.EnableGRPCGateway') hc,
      congrArg (·.GRPCAdditionalServerOptions') hc, congrArg (·.GRPCKeepAliveMinTime') hc, congrArg (·.GRPCKeepAliveInterval') hc,
      congrArg (·.GRPCKeepAliveTimeout') hc⟩
  · exact ⟨congrArg (·.SocketOpts'.ReusePort') hc, congrArg (·.SocketOpts'.ReuseAddress') hc⟩
  · exact ⟨congrArg (·.UserHandlers') hc, congrArg (·.ServiceRegister') hc⟩
  · exact congrArg (·.EnablePprof') hc
  · exact fun h => absurd ((congrArg (·.Metrics') hc).symm.trans h) (show (go!"basic" : GoString) ≠ _ by decide)
  · exact congrArg (·.EnableDistributedTracing') hc
  · exact fun h => absurd ((congrArg (·.WalDir') hc).symm.trans h) (List.cons_ne_nil _ _)
  · have hcl : (applyArgs (mainSt0 r0 lvl) (mainArgs (memberArgCfg (configOf d m cl)) (d.members.map peerOf))).cfg.InitialCluster' =
        etcd_dist.clusterText (d.members.map peerOf) := congrArg (·.InitialCluster') hc
    unfold etcdmain.clusterText embed.defaultedCluster
    dsimp only
    rw [hcl, ite_eq_right fun h => clusterText_ne_default (d.members.map peerOf) (fun p hp => by
      obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hp
      exact (hpa m' hm').1) h.2]
    rfl
  · have h1 := clusterStr_len_le _ 1300 fun e he => by
      have h2 := hent e he
      have h3 : (go!"=" : GoString).length = 1 := rfl
      unfold types.entryStr
      rw [List.length_append, List.length_append]
      omega
    have h4 : (clusterEntries (d.members.map peerOf)).length * (1300 + 1) ≤ 1000 * (1300 + 1) := Nat.mul_le_mul_right _ hcnt
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h4) (by decide)
  · exact clusterFits_of_le _ hcnt fun e he => ⟨by have := (hent e he).2.2.2.1; omega, (hent e he).2.2.2.2⟩
  · intro h
    rcases hrt with ⟨n, hn, -⟩ | ⟨-, hn⟩
    · have hn' := (congrArg (fun s => internal.strconv.parseInt s 10 0) h).symm.trans hn
      revert hn'
      rw [show internal.strconv.parseInt (go!"" : GoString) 10 0 = .errSyntax from by decide]
      exact fun h => nomatch h
    · exact durationText_ne_nil _ (hn.symm.trans h)
  · exact fun h => absurd ((congrArg (·.TickMs') hc).symm.trans h) (show W64 100 ≠ W64 0 by decide)
  · rw [mainArgs_dir]
    have h1 : m.name.length ≤ 200 := hnl m hm
    change (go!"/tmp/etcd-grove-data/" ++ m.name ++ go!".etcd").length < _
    rw [List.length_append, List.length_append]
    have h2 : (go!"/tmp/etcd-grove-data/" : GoString).length = 21 := rfl
    have h3 : (go!".etcd" : GoString).length = 5 := rfl
    omega
  · rw [hg]
    unfold argGates
    rw [setGates_corruptionGates]
    exact gateLines_corruptionGates_len _ _ _
  · rw [hg]
    unfold argGates
    rw [gateValue_corruptionGates]
    simp (config := { decide := true }) [featuregate.gateValue, serverFeatureSpecs, GMap.lookup_insert_eq_iff, featuregate.spec]

end pure

end etcd_dist
end EtcdGrove
end Perennial
