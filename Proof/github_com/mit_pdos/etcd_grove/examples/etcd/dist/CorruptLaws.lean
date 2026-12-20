/-
**The dist member's corruption-check bundle and the producers' steps** (#99 boot6,
2026-12-19; the lead's text). Lean-first. A defs module.

`srvCheckFacts` (`CorruptRes.lean`) holds, besides what a producer derives (the package inits, the closed channel,
the peer round tripper `srvPeerRt`, the server's applied and store invariants), the peers' clause: every member's peer
URLs, at any URL map tied to the directory `dir`, serve `hkvMemberAns γ γk` (`hkvPeersOk`). (#99 boot7, 2026-12-20, the
lead's ruling) Its source is the handler branch's `hkvPeersOk_of_dir` (`srvCheckFacts_of_dir`), whose open premise
`hkvProtoLen` is helper "mux"'s step `hkvProtoLenMux.step` from the narrowed mux law `http.muxRedirectNarrow.law`
(`Proof/net/http/MuxNarrow.lean`), the bundle's third field. The former placeholders `corruptPeers.law` (false: over
every name) and `corruptStore.law` (proved by the bridge) are deleted.

`srvMonitorsRun_fresh`: from `NewServer`'s post (`srvCorruptRaw`, the monitors' configuration fields, the serving
stock) and the laws, the running case of `srvMonitorsRun … true` (no initial check: a first start's `Exist` answers
`false`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptRes
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.corruptionChecker__CompactHashCheck
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVProtoRaft
public import Proof.net.http.MuxNarrow

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The raft protocol's answers at `/members/hashkv` are bounded** (#99 boot7, 2026-12-20): the one open premise of
`hkvPeersOk_of_dir`. (#99 helper "mux", 2026-12-20) Proved: `hkvProtoLenMux_holds`. Its antecedent is the narrowed mux
law at every local state of the machine (`raftMuxL`; was the law at the machine's own state, which `raftProto` cannot
name: the protocol reads no local state, `GlobalProto.lean`), which the dist deployment's premise gives at every `L`
(`distCorruptLinks.law`, at every `sem`, `G`, `L`: its `.2.2`). -/
abbrev hkvProtoLenMux.step : Prop :=
  raftMuxL (GF := GF) → ∀ γn : NetNames GF, hkvProtoLen (raftProto (netRh γn))

/-- **`hkvProtoLenMux.step` holds** (#99 helper "mux", 2026-12-20): `raftProto`'s length clause at `/members/hashkv`,
under the narrowed mux law (`raftRespOk`, `hkvProtoLen_raft`); every proof that the protocol admits an answer meets it
(the muxes through `http.mux_handlerOk_either`, the peer handlers' admissions narrowed). -/
theorem hkvProtoLenMux_holds : hkvProtoLenMux.step (GF := GF) :=
  fun hL γn => hkvProtoLen_raft (netRh γn) hL

/-- **The #99 premises, bundled** (#99 boot6, 2026-12-19, the lead's ruling): the corruption checks' laws (the adapter
laws, `InitialCheck.spec` and mvcc's two laws), `CompactHashCheck.spec` (not linked yet: `uncheckedRevisions`), and
(#99 boot7, 2026-12-20) the narrowed mux law `http.muxRedirectNarrow.law` (the proposal under E's review, believed
true; until then the false placeholder `corruptPeers.law`, over every name, deleted). The storage fact is gone:
`storageHashOk_of_store` proves it. Threaded as one premise up to the dist boot theorems (`Skel.etcdBootCOff_*`), which
take it on the #99 branches until `corruptLinks_law_holds` discharges it (the landing gate). (#99 boot9, 2026-12-20,
the lead's ruling) The third field is the narrowed mux law quantified uniformly (`raftMuxL`: every local state and
every `go.Semantics`), as `hkvProtoLenMux.step` takes it: the same proposed law, still a hypothesis pending E. -/
abbrev corruptLinks.law : Prop :=
  corruptChecks.law (GF := GF) (hG := hG) ∧ corruptionChecker.CompactHashCheck.spec (GF := GF) (hG := hG) ∧
    raftMuxL (GF := GF)

/-- **`srvCheckFacts` from the peers' directory** (#99 boot7; the peers clause by the handler branch's
`hkvPeersOk_of_dir`): given the protocol's length bound (`hkvProtoLenMux.step`'s conclusion) and the network's `hkv`
claim giving the cluster's answer contract, the member's peer directory (`peerDirOk`), and what the producer holds. The
PRODUCERS' PEERS CLAUSE (a named step for helper "mux"): the member net built with `hkv := hkvBodyOk (hkvMemberAns γ γk)`
(today `memberNet`'s is `True`, so `htie` does not hold there yet) and `peerDirOk γn dir` from the start's peer facts. -/
theorem srvCheckFacts_of_dir (γn : NetNames GF) (hlen : hkvProtoLen (raftProto (netRh γn)))
    (s : Loc) (E : apply.AEnv GF) (dir : w64 → List GoString) (γ : ServerRaftNames) (γk : KVNames)
    (γr : ReadNames) (htie : ∀ R w, γn.hkv R w ⊢ hkvBodyOk (hkvMemberAns γ γk) R w) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ context.isClosedchanInit ∗
      srvPeerRt s ∗ srvAppliedInvM s E γr ∗ □ hashStoreInv E.kv E.γ γr E.γs ∗ peerDirOk γn dir ⊢
      srvCheckFacts s E dir γ γk γr := by
  iintro ⟨#Hpkg, #Hcci, #Hprt, #Hai, #Hsi, #Hd⟩
  iunfold srvCheckFacts
  imodintro
  iframe Hpkg Hcci Hprt Hai Hsi
  iintro %U %hU
  iapply (hkvPeersOk_of_dir γn dir (hkvMemberAns γ γk) htie hlen U hU)
  iexact Hd

/-- **The KV invariants of `NewServer`'s first-start row give the hash storage's store invariant** (#99 boot7,
2026-12-20; as walx's `hashStoreInv_of_kvInvsC`, for the mode-generic row `srvBuiltG`'s `srvKVInvsU`). -/
theorem hashStoreInv_of_kvInvsU (s : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (hc : apply.chainCompacts γr.kv.ch0 = true) :
    srvKVInvsU s E γr ⊢ hashStoreInv E.kv E.γ γr E.γs := by
  iintro H
  iunfold srvKVInvsU at H
  icases H with ⟨H, -, -⟩
  iunfold srvKVInvs at H
  icases H with ⟨-, -, -, -, #Hstore, %hcp, %hnx, -⟩
  unfold hashStoreInv
  isplitr
  · rw [srvApi.kvStoreInv_eq, show srvApi.kvNx (GF := GF) γr = E.Nx from hnx.symm,
      show srvApi.crevOk (GF := GF) γr = E.Cp from hcp.2.symm]
    iexact Hstore
  ipureintro; exact hc

/-- **`srvBuiltG`'s storage clause** (kept; #99 boot7): `NewServer`'s first-start row (`MainLogger`'s) holds the
applied invariant and the KV invariants persistently. -/
theorem srvBuiltG_storage {s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N LW}
    (hc : apply.chainCompacts γr.kv.ch0 = true) :
    srvBuiltG (GF := GF) s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N LW ⊢
      srvBuiltG s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N LW ∗
      □ (srvAppliedInvM s E γr ∗ hashStoreInv E.kv E.γ γr E.γs) := by
  apply BI.persistent_entails_left
  iintro H
  iunfold srvBuiltG at H
  icases H with ⟨-, -, -, -, -, -, -, -, #Hai, #Hkvi, -⟩
  imodintro
  iframe Hai
  iapply (hashStoreInv_of_kvInvsU s E γr hc)
  iexact Hkvi

/-- **The peers' directory facts from the start's peer address facts** (#99 boot8, 2026-12-19): a well-formed directory
(`netDirOk`: every entry a plain `http://host:port`) whose hosts answer the network's raft protocol (`peerAddrsOk`)
gives `peerDirOk`, the producers' last resource for `srvCheckFacts_of_dir`. -/
theorem peerDirOk_of_addrs (γn : NetNames GF) (dir : w64 → List GoString) (hd : γn.dir = dir)
    (hok : netDirOk dir) : peerAddrsOk γn ⊢ peerDirOk γn dir := by
  iintro #H
  iunfold peerDirOk
  iintro !> %k %ep %hep
  have hp := hok.2.2 k ep hep
  obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 hp.1
  have hdrop : ep.drop 7 = t := by rw [← ht]; simp
  have ha : http.urlHostOk t := by have := hp.2; rw [hdrop] at this; exact this
  iexists t
  iunfold peerAddrsOk at H
  ihave #Hp := H $$ %k %t %(by rw [hd, ht]; exact hep)
  iframe Hp
  ipureintro
  exact ⟨ht.symm, ha⟩

/-- **The running monitors' configuration at a first start** (see the file header). -/
theorem srvMonitorsRun_fresh (hL : corruptChecks.law (GF := GF) (hG := hG))
    (γn : NetNames GF) (hlen : hkvProtoLen (raftProto (netRh γn)))
    (s : Loc) (E : apply.AEnv GF) (dir : w64 → List GoString) (γ : ServerRaftNames) (γk : KVNames)
    (γr : ReadNames) (hmem : v3rpc.memberOf γ γk γr) (htie : ∀ R w, γn.hkv R w ⊢ hkvBodyOk (hkvMemberAns γ γk) R w)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (fg : GoInterface) (b : Bool)
    (hd : cfg.DowngradeCheckTime' = W64 0) (hw : cfg.MaxWALFiles' = W64 0)
    (ht : 0 ≤ sint.Z cfg.CorruptCheckTime') (hfg : cfg.ServerFeatureGate' = fg) (hLv : srvLevels (GF := GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ context.isClosedchanInit ∗
      srvPeerRt s ∗ srvAppliedInvM s E γr ∗ □ hashStoreInv E.kv E.γ γr E.γs ∗ peerDirOk γn dir ∗ srvCorruptRaw s E dir ∗
      srvCfgFieldAddr s go!"CorruptCheckTime" ↦□ cfg.CorruptCheckTime' ∗
      srvCfgFieldAddr s go!"DowngradeCheckTime" ↦□ cfg.DowngradeCheckTime' ∗
      srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ cfg.ServerFeatureGate' ∗
      featureIs fg go!"CompactHashCheck" b ∗
      srvCfgFieldAddr s go!"MaxWALFiles" ↦□ cfg.MaxWALFiles' ∗
      srvServeStock s E ⊢
    srvMonitorsRun s E γr true := by
  obtain ⟨hH, hP, hR, hI, hp, hr⟩ := hL
  iintro ⟨#Hpkg, #Hcci, #Hprt, #Hai, #Hsi, #Hdir, Hraw, #Hc, #Hd, #Hf, #Hfo, #Hm, Hstk⟩
  ihave #Hf0 := srvCheckFacts_of_dir γn hlen s E dir γ γk γr htie $$ [$Hpkg $Hcci $Hprt $Hai $Hsi $Hdir]
  icases srvCorruptRes_of_raw hH hP hR hI hp hr s E dir γ γk γr hmem $$ [Hraw] with ⟨Hres, -, -⟩
  · iframe Hraw; iexact Hf0
  iapply (srvMonitorsRun_of_res s E γr cfg fg b hd hw ht hfg hLv)
  iframe Hc Hd Hf Hfo Hm Hres Hstk

end Perennial.EtcdGrove.CorruptionCheck

end
