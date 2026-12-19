/-
**The dist member's open corruption-check fact, as a named law, and the producers' step** (#99 boot6,
2026-12-19; the lead's text). Lean-first. A defs module.

`srvCheckFacts` (`CorruptRes.lean`) holds, besides what a producer derives (the package inits, the closed channel,
the peer round tripper `srvPeerRt`, the server's applied and store invariants), one clause no proof gives yet, which
each producer takes as ONE named hypothesis, so that its later discharge is a local swap:
* `corruptPeers.law` (H1): every member's peer URLs, at any URL map tied to the directory `dir`, serve
  `hkvMemberAns γ γk` (`hkvPeersOk`). **Stated over every name, and false as stated** (a peer answers for its cluster's
  history only, and the raft protocol's `200` at `hkvPath` carries no content claim yet): a placeholder until the
  handler branch's merge (#99 boot7 step 2: the member net's `hkv` tied to the answer contract, `peerDirOk`, and
  `hkvPeersOk_of_dir`, whose one open premise goes to the proposed `muxRedirectNarrow.law`).
(#99 boot7, 2026-12-20) The former `corruptStore.law` (H2) is gone: the bridge's `storageHashOk_of_store` proves the
storage step from the server's invariants (`CorruptRes.lean`).

`srvMonitorsRun_fresh`: from `NewServer`'s post (`srvCorruptRaw`, the monitors' configuration fields, the serving
stock) and the laws, the running case of `srvMonitorsRun … true` (no initial check: a first start's `Exist` answers
`false`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptRes
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.corruptionChecker__CompactHashCheck
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOn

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

/-- **(H1) The peers serve hash answers** (see the file header: a placeholder, stated over every name; replaced at
the handler merge). -/
abbrev corruptPeers.law : Prop :=
  ∀ (dir : w64 → List GoString) (γ : ServerRaftNames) (γk : KVNames) (U : w64 → Option (List GoString)),
    (∀ k us, U k = some us → us = dir k) → ⊢ hkvPeersOk (GF := GF) U (hkvMemberAns γ γk)

/-- **The #99 premises, bundled** (#99 boot6, 2026-12-19, the lead's ruling): the corruption checks' laws (the adapter
laws, `InitialCheck.spec` and mvcc's two laws), `CompactHashCheck.spec` (not linked yet: `uncheckedRevisions`), and
the peers' fact. (#99 boot7, 2026-12-20) The storage fact is gone: `storageHashOk_of_store` proves it.
Threaded as one premise up to the dist boot theorems (`Skel.etcdBootCOff_*`), which take it on the #99 branches until
`corruptLinks_law_holds` discharges it (the landing gate). -/
abbrev corruptLinks.law : Prop :=
  corruptChecks.law (GF := GF) (hG := hG) ∧ corruptionChecker.CompactHashCheck.spec (GF := GF) (hG := hG) ∧
    corruptPeers.law (GF := GF)

/-- **`srvCheckFacts` from the peers' law** and what the producer holds: the package, the closed channel, the peer
round tripper, and the server's applied and store invariants (`NewServer`'s post). -/
theorem srvCheckFacts_of_laws (hPe : corruptPeers.law (GF := GF))
    (s : Loc) (E : apply.AEnv GF) (dir : w64 → List GoString) (γ : ServerRaftNames) (γk : KVNames)
    (γr : ReadNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ context.isClosedchanInit ∗
      srvPeerRt s ∗ srvAppliedInvM s E γr ∗ □ hashStoreInv E.kv E.γ γr E.γs ⊢ srvCheckFacts s E dir γ γk γr := by
  iintro ⟨#Hpkg, #Hcci, #Hprt, #Hai, #Hsi⟩
  iunfold srvCheckFacts
  imodintro
  iframe Hpkg Hcci Hprt Hai Hsi
  iintro %U %hU
  iapply (hPe dir γ γk U hU)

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

/-- **The running monitors' configuration at a first start** (see the file header). -/
theorem srvMonitorsRun_fresh (hL : corruptChecks.law (GF := GF) (hG := hG))
    (hPe : corruptPeers.law (GF := GF))
    (s : Loc) (E : apply.AEnv GF) (dir : w64 → List GoString) (γ : ServerRaftNames) (γk : KVNames)
    (γr : ReadNames) (hmem : v3rpc.memberOf γ γk γr)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (fg : GoInterface) (b : Bool)
    (hd : cfg.DowngradeCheckTime' = W64 0) (hw : cfg.MaxWALFiles' = W64 0)
    (ht : 0 ≤ sint.Z cfg.CorruptCheckTime') (hfg : cfg.ServerFeatureGate' = fg) (hLv : srvLevels (GF := GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ context.isClosedchanInit ∗
      srvPeerRt s ∗ srvAppliedInvM s E γr ∗ □ hashStoreInv E.kv E.γ γr E.γs ∗ srvCorruptRaw s E dir ∗
      srvCfgFieldAddr s go!"CorruptCheckTime" ↦□ cfg.CorruptCheckTime' ∗
      srvCfgFieldAddr s go!"DowngradeCheckTime" ↦□ cfg.DowngradeCheckTime' ∗
      srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ cfg.ServerFeatureGate' ∗
      featureIs fg go!"CompactHashCheck" b ∗
      srvCfgFieldAddr s go!"MaxWALFiles" ↦□ cfg.MaxWALFiles' ∗
      srvServeStock s E ⊢
    srvMonitorsRun s E γr true := by
  obtain ⟨hH, hP, hR, hI, hp, hr⟩ := hL
  iintro ⟨#Hpkg, #Hcci, #Hprt, #Hai, #Hsi, Hraw, #Hc, #Hd, #Hf, #Hfo, #Hm, Hstk⟩
  ihave #Hf0 := srvCheckFacts_of_laws hPe s E dir γ γk γr $$ [$Hpkg $Hcci $Hprt $Hai $Hsi]
  icases srvCorruptRes_of_raw hH hP hR hI hp hr s E dir γ γk γr hmem $$ [Hraw] with ⟨Hres, -, -⟩
  · iframe Hraw; iexact Hf0
  iapply (srvMonitorsRun_of_res s E γr cfg fg b hd hw ht hfg hLv)
  iframe Hc Hd Hf Hfo Hm Hres Hstk

end Perennial.EtcdGrove.CorruptionCheck

end
