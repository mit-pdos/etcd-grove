/-
**The dist member's two open corruption-check facts, as named laws, and the producers' step** (#99 boot6,
2026-12-19; the lead's text). Lean-first. A defs module.

`srvCheckFacts` (`CorruptRes.lean`) holds, besides what a producer derives (the package inits, the closed channel,
the peer round tripper `srvPeerRt`), two clauses no proof gives yet. Each producer of the dist member's check
resources (`MainLogger.wp_proof`, the crash boot's fresh and restart arms) takes them as ONE named hypothesis each, so
that their later discharge is a local swap:
* `corruptPeers.law` (H1): every member's peer URLs, at any URL map tied to the directory `dir`, serve
  `hkvMemberAns γ γk` (`hkvPeersOk`). To be discharged by the peer handler's `hkvPeersOk_of_dir` from `peerDirOk`
  (the handler sub-helper's branch), and narrowed to it.
* `corruptStore.law` (H2): the mvcc hash storage fact `hashStoreOk E.γ h` gives the checker's `storageHashOk` at the
  store token. To be replaced by the bridge helper (`Th` with `levelTok 0`, `hashStoreAnswer`, `hashStoreInv`,
  `memberOf`).
**Both are stated over every name, as the lead specified: neither holds at arbitrary names** (a peer answers for its
cluster's history only; a store's hashes are the history's only when it applies the history's log). They are
placeholders for the narrowed laws above, carried as hypotheses up to the linking modules; not to be discharged as
stated.

`srvMonitorsRun_fresh`: from `NewServer`'s post (`srvCorruptRaw`, the monitors' configuration fields, the serving
stock) and the laws, the running case of `srvMonitorsRun … true` (no initial check: a first start's `Exist` answers
`false`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptRes
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.corruptionChecker__CompactHashCheck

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

/-- **(H1) The peers serve hash answers** (see the file header: a placeholder, stated over every name). -/
abbrev corruptPeers.law : Prop :=
  ∀ (dir : w64 → List GoString) (γ : ServerRaftNames) (γk : KVNames) (U : w64 → Option (List GoString)),
    (∀ k us, U k = some us → us = dir k) → ⊢ hkvPeersOk (GF := GF) U (hkvMemberAns γ γk)

/-- **(H2) The hash storage step** (see the file header: a placeholder, stated over every name). -/
abbrev corruptStore.law : Prop :=
  ∀ (E : apply.AEnv GF) (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames), v3rpc.memberOf γ γk γr →
    ⊢ (iprop(∀ h : GoInterface, mvcc.api.hashStoreOk E.γ h -∗
        storageHashOk γ γk γr (mvcc.api.mvccReaders E.γ 1) h) : IProp GF)

/-- **The #99 premises, bundled** (#99 boot6, 2026-12-19, the lead's ruling): the corruption checks' laws (the adapter
laws and `InitialCheck.spec`), `CompactHashCheck.spec` (not linked yet: `uncheckedRevisions`), and the two open facts.
Threaded as one premise up to the dist boot theorems (`Skel.etcdBootCOff_*`), which take it on the #99 branches until
`corruptLinks_law_holds` discharges it (the landing gate). -/
abbrev corruptLinks.law : Prop :=
  corruptChecks.law (GF := GF) (hG := hG) ∧ corruptionChecker.CompactHashCheck.spec (GF := GF) (hG := hG) ∧
    corruptPeers.law (GF := GF) ∧ corruptStore.law (GF := GF)

/-- **`srvCheckFacts` from the laws** and what the producer holds. -/
theorem srvCheckFacts_of_laws (hPe : corruptPeers.law (GF := GF)) (hSt : corruptStore.law (GF := GF))
    (s : Loc) (E : apply.AEnv GF) (dir : w64 → List GoString) (γ : ServerRaftNames) (γk : KVNames)
    (γr : ReadNames) (hmem : v3rpc.memberOf γ γk γr) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ context.isClosedchanInit ∗
      srvPeerRt s ⊢ srvCheckFacts s E dir γ γk γr := by
  iintro ⟨#Hpkg, #Hcci, #Hprt⟩
  iunfold srvCheckFacts
  imodintro
  iframe Hpkg Hcci Hprt
  isplitr
  · iintro %U %hU
    iapply (hPe dir γ γk U hU)
  iintro %h Hh
  ihave #H2 := hSt E γ γk γr hmem
  iapply H2 $$ %h Hh

/-- **The running monitors' configuration at a first start** (see the file header). -/
theorem srvMonitorsRun_fresh (hL : corruptChecks.law (GF := GF) (hG := hG))
    (hPe : corruptPeers.law (GF := GF)) (hSt : corruptStore.law (GF := GF))
    (s : Loc) (E : apply.AEnv GF) (dir : w64 → List GoString) (γ : ServerRaftNames) (γk : KVNames)
    (γr : ReadNames) (hmem : v3rpc.memberOf γ γk γr)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (fg : GoInterface) (b : Bool)
    (hd : cfg.DowngradeCheckTime' = W64 0) (hw : cfg.MaxWALFiles' = W64 0)
    (ht : 0 ≤ sint.Z cfg.CorruptCheckTime') (hfg : cfg.ServerFeatureGate' = fg) (hLv : srvLevels (GF := GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ context.isClosedchanInit ∗
      srvPeerRt s ∗ srvCorruptRaw s E dir ∗
      srvCfgFieldAddr s go!"CorruptCheckTime" ↦□ cfg.CorruptCheckTime' ∗
      srvCfgFieldAddr s go!"DowngradeCheckTime" ↦□ cfg.DowngradeCheckTime' ∗
      srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ cfg.ServerFeatureGate' ∗
      featureIs fg go!"CompactHashCheck" b ∗
      srvCfgFieldAddr s go!"MaxWALFiles" ↦□ cfg.MaxWALFiles' ∗
      srvServeStock s E ⊢
    srvMonitorsRun s E γr true := by
  obtain ⟨hH, hP, hR, hI⟩ := hL
  iintro ⟨#Hpkg, #Hcci, #Hprt, Hraw, #Hc, #Hd, #Hf, #Hfo, #Hm, Hstk⟩
  ihave #Hf0 := srvCheckFacts_of_laws hPe hSt s E dir γ γk γr hmem $$ [$Hpkg $Hcci $Hprt]
  icases srvCorruptRes_of_raw hH hP hR hI s E dir γ γk γr hmem $$ [Hraw] with ⟨Hres, -, -⟩
  · iframe Hraw; iexact Hf0
  iapply (srvMonitorsRun_of_res s E γr cfg fg b hd hw ht hfg hLv)
  iframe Hc Hd Hf Hfo Hm Hres Hstk

end Perennial.EtcdGrove.CorruptionCheck

end
