/-
**`Args(c)` and the rest of etcd's start** (p2-su-main, 2026-12-24; Lean-first, no Rocq counterpart), for a member's configuration `c` with
`cfgArgsOk`: what `startEtcdOrProxyV2` needs of the command line beyond `parse` (`mainArgs_startOk`, `mainArgs_dir`), and the initial cluster is
unchanged by `UpdateDefaultClusterFromName` (`mainArgs_startCfg`). `mainArgs_startPremises`: the premises of `startEtcdOrProxyV2`'s spec.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.ParseArgs
public import Spec.go_etcd_io.etcd.server.v3.etcdmain.startEtcdOrProxyV2

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI
open github_com.mit_pdos.etcd_grove.examples.etcd.dist etcdstart etcdmain

section pure
variable [GooseExts]

/-- A deployment's address is not etcd's default one. -/
theorem urlStr_ne_localhost {a : GoString} (h : netutil.ipv4HostPort a) (t : GoString)
    (ht : t = go!"http://localhost:2380" ∨ t = go!"http://localhost:2379") : [httpURL a].map embed.urlStr ≠ [t] := by
  intro e
  have e1 : go!"http://" ++ a = t := by simpa [embed.urlStr, httpURL] using e
  have e2 : a = go!"localhost:2380" ∨ a = go!"localhost:2379" := by
    rcases ht with rfl | rfl
    · exact .inl (List.append_cancel_left (show go!"http://" ++ a = go!"http://" ++ go!"localhost:2380" from e1))
    · exact .inr (List.append_cancel_left (show go!"http://" ++ a = go!"http://" ++ go!"localhost:2379" from e1))
  obtain ⟨-, x, p, h1, h2, h3⟩ := bindURLOk_httpURL h
  have hx : x ++ W8 58 :: p = a := h1.symm
  have hxt : a.takeWhile (fun c => decide (c ≠ W8 58)) = x := by
    rw [← hx, List.takeWhile_append_of_pos (by intro c hc; simpa using (h3 c (List.mem_append_left _ hc)).1)]
    simp
  exact embed.ipv4Host_ne_localhost h2 (hxt.symm.trans (by rcases e2 with rfl | rfl <;> decide))

theorem urlsSt_http [GoGlobalContext] (a : GoString) : (embed.urlsSt (go!"http://" ++ a)).urls = [httpURL a] := by
  unfold embed.urlsSt
  rw [ite_eq_right (by simp)]
  exact congrArg (· :: []) (peerURLOf_http a)

theorem mainArgs_dir [GoGlobalContext] (c : server.Config) (ps : List server.Peer) (r0 : embed.CfgRefs) (lvl : GoString) :
    (applyArgs (mainSt0 r0 lvl) (mainArgs c ps)).cfg.Dir' = go!"/tmp/etcd-grove-data/" ++ c.Name' ++ go!".etcd" := by
  unfold mainArgs
  rw [applyArgs_append, applyArgs_append, applyArgs_append]
  by_cases c1 : 0 < sint.Z c.CompactHashCheckTime' <;> by_cases c2 : c.Retention' = W64 0 <;>
    by_cases c3 : c.Health' = go!"" <;>
    · simp only [c1, c2, c3, ↓reduceIte]
      rfl

theorem mainArgs_level [GoGlobalContext] (c : server.Config) (ps : List server.Peer) (r0 : embed.CfgRefs) (lvl : GoString) :
    (applyArgs (mainSt0 r0 lvl) (mainArgs c ps)).cfg.LogLevel' = go!"error" := by
  unfold mainArgs
  rw [applyArgs_append, applyArgs_append, applyArgs_append]
  by_cases c1 : 0 < sint.Z c.CompactHashCheckTime' <;> by_cases c2 : c.Retention' = W64 0 <;>
    by_cases c3 : c.Health' = go!"" <;>
    · simp only [c1, c2, c3, ↓reduceIte]
      rfl

/-- **`Args(c)` meets what the calls between `parse` and `startEtcd` need.** -/
theorem mainArgs_startOk [GoGlobalContext] {c : server.Config} (ps : List server.Peer) (h : cfgArgsOk c) (r0 : embed.CfgRefs)
    (lvl : GoString) : startOk (applyArgs (mainSt0 r0 lvl) (mainArgs c ps)) := by
  obtain ⟨hv, -, -⟩ := applyArgs_mainArgs c ps r0 lvl
  refine { listenPeer := ?_, listenClient := ?_, plain := ?_, peer := ?_, client := ?_, dir := ?_, level := ?_ }
  · rw [hv]; simp [argVals]
  · rw [hv]; simp [argVals]
  · rw [hv]
    change ∀ u ∈ (embed.urlsSt (go!"http://" ++ c.Peer')).urls ++ (embed.urlsSt (go!"http://" ++ c.Client')).urls, _
    rw [urlsSt_http, urlsSt_http]
    intro u hu
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact urlRootPlain_httpURL_of_hostOk _ (netutil.ipv4HostPort_urlHostOk h.peer)
    · exact urlRootPlain_httpURL_of_hostOk _ (netutil.ipv4HostPort_urlHostOk h.client)
  · rw [hv]
    change (embed.urlsSt (go!"http://" ++ c.Peer')).urls.map _ ≠ _
    rw [urlsSt_http]; exact urlStr_ne_localhost h.peer _ (.inl rfl)
  · rw [hv]
    change (embed.urlsSt (go!"http://" ++ c.Client')).urls.map _ ≠ _
    rw [urlsSt_http]; exact urlStr_ne_localhost h.client _ (.inr rfl)
  · rw [mainArgs_dir]; simp
  · rw [mainArgs_level]; decide

/-- **`UpdateDefaultClusterFromName` leaves a deployment's configuration as it is**, when its initial cluster is not the text of etcd's default one: `startEtcd`
gets `embedCfg c ps r`, but for the logging's fields. -/
theorem mainArgs_startCfg [GoGlobalContext] (c : server.Config) (ps : List server.Peer) (r0 : embed.CfgRefs) (lvl : GoString)
    (r : ParsedRefs) (hr : keepsRefs r0 r) (hcl : clusterText ps ≠ go!"default=http://localhost:2380")
    (e : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config)
    (he : startCfg (applyArgs (mainSt0 r0 lvl) (mainArgs c ps)) r e) : embed.sameButLogging (embedCfg c ps r) e := by
  obtain ⟨c0, h0, rfl⟩ := he
  rw [parsedCfg_mainArgs c ps r0 lvl r hr] at h0
  have hi : c0.InitialCluster' = clusterText ps := by rw [h0]; rfl
  have hd : embed.defaultedCluster c0 go!"default=http://localhost:2380"
      (embed.urlsSt (applyArgs (mainSt0 r0 lvl) (mainArgs c ps)).vals.advertisePeer).urls = c0 := by
    unfold embed.defaultedCluster
    rw [ite_eq_right (fun hx => hcl (hi ▸ hx.2))]
  rw [hd]; exact h0

end pure

section law
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The premises of `etcdmain.startEtcdOrProxyV2.spec` on the command line**, for `Args(c)` (the rest are on the machine's environment and on the
data directory). -/
theorem mainArgs_startPremises {c : server.Config} (ps : List server.Peer) (h : cfgArgsOk c) (lvl : GoString) :
    (∀ a ∈ mainArgs c ps, a.ok) ∧
    (∀ r0 : embed.CfgRefs, stateOk r0 (applyArgs (mainSt0 r0 lvl) (mainArgs c ps)) ((mainArgs c ps).map (·.name)) ∧
      startOk (applyArgs (mainSt0 r0 lvl) (mainArgs c ps)) ∧
      (applyArgs (mainSt0 r0 lvl) (mainArgs c ps)).cfg.Dir' = go!"/tmp/etcd-grove-data/" ++ c.Name' ++ go!".etcd") ∧
    (∀ (r0 : embed.CfgRefs) (r : embed.ParsedRefs), keepsRefs r0 r → (r.logOutputs ↦* [go!"default"] ∗
      r.loggerMu ↦ (zeroValDef : _root_.Perennial.sync.RWMutex) : IProp GF) ⊢
        embed.defaultLogging (parsedCfg (applyArgs (mainSt0 r0 lvl) (mainArgs c ps)) r)) :=
  ⟨mainArgs_ok ps h, fun r0 => ⟨mainArgs_stateOk ps h r0 lvl, mainArgs_startOk ps h r0 lvl, mainArgs_dir c ps r0 lvl⟩,
    fun r0 r hk => by rw [parsedCfg_mainArgs c ps r0 lvl r hk]; exact embedCfg_defaultLogging c ps r⟩

end law

end etcd_dist
end EtcdGrove
end Perennial
