/-
**The dist member's corruption-check resources from `NewServer`'s raw materials** (#99 walx, 2026-12-19; boot3's
handoff item 3). Lean-first. A defs module: the adapter laws (`adapterHash.law`, `adapterPeer.law`,
`adapterRead.law`, `CorruptionCheckerAdapter.lean`) and `corruptionChecker.InitialCheck.spec` are hypotheses, which a
linking module passes (`CorruptionCheckerAdapterLinked.lean`, the server `Link`).

`srvCorruptRaw s E dir` (`InvCorruptMonitors.lean`, `NewServer`'s post) holds the checker field, `□ checkerOk cm hz` of the
hasher `hz = hasherAdapter{s, h}`, the checker's `mux` reader token, the mvcc hash storage fact `hashStoreOk E.γ h`,
five `lgMu` reader slots, `monitorKVHash`'s `bemu` slot and the compaction check's period field. With the member's
vocabulary (`memberVocab γ γk γr`) and
- the server facts `getPeerHashKVs` reads (the cluster at URLs tied to the directory `dir`, its id, the member id,
  the logger, the tick fields: `srvCorruptRaw`'s since boot5; the peer round tripper, `srvPeerRt`) and every member's
  peer URLs serving `hkvMemberAns γ γk` (`hkvPeersOk`, at any URL map tied to `dir`), for `adapterPeer.law`;
- the hash storage's clauses at `Th = levelTok 0 ∗ mvccReaders E.γ 1` (`storageHashOk`), for `adapterHash.law`:
  (#99 boot7, 2026-12-20, the bridge; until then an open premise over `hashStoreOk`) proved by
  `storageHashOk_of_store` from the server's applied invariant (`srvAppliedInvM`) and store invariant
  (`hashStoreInv`), which `srvCheckFacts` holds, and the storage's two method contracts, `srvCorruptRaw`'s;
- the read loop's facts, for `adapterRead.law`, at a member of the history (`v3rpc.memberOf γ γk γr`),

`srvCorruptRes_of_raw` gives `srvCorruptRes s E γr` (what `Start` takes in `srvMonitorsRun`'s running case), the fifth
`lgMu` slot, and the initial check's form: for any `Q`, from that slot and one store token (`InitialCheck`'s `V.Tok`,
borrowed by the caller from its serving stock, `R -∗ Q` its give-back), `srvInitCheckOk s Q`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCorruptMonitors
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptionCheckerAdapter
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptionStorageBridge
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.corruptionChecker__InitialCheck
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRead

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
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **What the adapter laws read beyond `srvCorruptRaw`** (persistent; see the file header; #99 walx, 2026-12-19:
the server's own facts, cluster, member id, logger, ticks, are `srvCorruptRaw`'s since boot5 `b013b8003e8`): the
package, the closed channel, the peer round tripper (`srvPeerRt`, the post's lease row, `lease.srvInvAt_peerRt`),
every member's peer URLs serving `hkvMemberAns γ γk` at any URL map tied to the directory `dir` (the peer plumbing's
`hkvPeersOk_of_dir` at `peerDirOk`), and (#99 boot7, 2026-12-20; until then an open storage step) the server's applied
invariant and its store's invariant, from which `storageHashOk_of_store` gives the hash storage's clauses. -/
def srvCheckFacts (s : Loc) (E : apply.AEnv GF) (dir : w64 → List GoString) (γ : ServerRaftNames) (γk : KVNames)
    (γr : ReadNames) : IProp GF :=
  iprop(□ (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
    context.isClosedchanInit ∗ srvPeerRt s ∗
    (∀ U : w64 → Option (List GoString), ⌜∀ k us, U k = some us → us = dir k⌝ -∗
      hkvPeersOk U (hkvMemberAns γ γk)) ∗
    srvAppliedInvM s E γr ∗ hashStoreInv E.kv E.γ γr E.γs))

instance srvCheckFacts_persistent (s : Loc) (E : apply.AEnv GF) (dir : w64 → List GoString) (γ : ServerRaftNames)
    (γk : KVNames) (γr : ReadNames) : Persistent (srvCheckFacts (GF := GF) s E dir γ γk γr) := by
  unfold srvCheckFacts; infer_instance

/-- **`srvCorruptRes`, the fifth `lgMu` slot and the initial check, from `srvCorruptRaw`** (see the file header). -/
theorem srvCorruptRes_of_raw
    (hH : adapterHash.law (GF := GF)) (hP : adapterPeer.law (GF := GF)) (hR : adapterRead.law (GF := GF))
    (hI : corruptionChecker.InitialCheck.spec (GF := GF) (hG := hG))
    (hp : mvcc.api.persistent.law (GF := GF)) (hr : mvcc.api.mvccState_reachable.law (GF := GF))
    (s : Loc) (E : apply.AEnv GF) (dir : w64 → List GoString) (γ : ServerRaftNames) (γk : KVNames)
    (γr : ReadNames) (hmem : v3rpc.memberOf γ γk γr) :
    srvCheckFacts s E dir γ γk γr ∗ srvCorruptRaw s E dir ⊢
      srvCorruptRes s E γr ∗ srvLgReader s ∗
      □ ∀ Q : IProp GF, srvLgReader s ∗ mvcc.api.mvccReaders E.γ 1 -∗
        (srvLgReader s ∗ mvcc.api.mvccReaders E.γ 1 -∗ Q) -∗ srvInitCheckOk s Q := by
  iintro ⟨#Hf, Hraw⟩
  iunfold srvCheckFacts at Hf
  icases Hf with ⟨#Hpkg, #Hcci, #Hprt, #Hpeers0, #Hai, #Hsi⟩
  iunfold srvPeerRt at Hprt
  icases Hprt with ⟨%rt, #Hrt, #Hrto⟩
  iunfold srvCorruptRaw at Hraw
  icases Hraw with ⟨⟨%cm, %h, #Hcf, #Hck, Hcr, #Hans, #Hhs, Hlg₁, Hlg₂, Hlg₃, Hlg₄, Hlg₅, Hbe, %tch, #Hcht⟩, ⟨%cl, %cid, #Hcl, #Hcd, #Hcid⟩,
    ⟨%lg, #Hlg, #Hzlg⟩, ⟨%me, #Hme⟩, ⟨%et, #Het⟩, ⟨%tm, #Htm⟩⟩
  iunfold srvClusterDir at Hcd
  icases Hcd with ⟨%U, #HU, %hU⟩
  ihave #Hpeers := Hpeers0 $$ %U %hU
  ihave #Hsh := storageHashOk_of_store hp hr s E γ γk γr hmem h $$ [$Hai $Hsi $Hans $Hhs]
  -- the five `lgMu` slots: four for `srvCorruptRes`, one for the initial check
  -- the hasher's contracts at any thread resource, by the adapter laws
  ihave #HL : iprop(□ ∀ Tr : IProp GF,
      hasherHashOk (vocabTok (memberVocab γ γk γr iprop(emp)) (srvHashTok s E Tr)) (hasherOf s h) ∗
      hasherPeerOk (vocabTok (memberVocab γ γk γr iprop(emp)) (srvHashTok s E Tr)) (hasherOf s h)) $$ []
  · imodintro
    iintro %Tr
    isplitl
    · ihave HH := hH s h γ γk γr me et tm iprop(levelTok 0 ∗ mvcc.api.mvccReaders E.γ 1) (srvLgReader s) Tr $$ Hpkg Hme Het Htm Hsh
      iExactEq HH; rfl
    · ihave HP := hP s cl lg U cid me et tm rt h γ γk γr iprop(levelTok 0 ∗ mvcc.api.mvccReaders E.γ 1) Tr
        $$ Hpkg Hcci Hcl HU Hcid Hme Hlg Hzlg Hrt Hrto Het Htm Hpeers
      iExactEq HP; rfl
  ihave #HRd : iprop(□ ∀ r : Loc, srvReadAddr s ↦□ r -∗ isReadNotify r γr -∗
      hasherReadOk (vocabTok (memberVocab γ γk γr iprop(emp)) (srvHashTok s E (readReader r γr)))
        (hasherOf s h)) $$ []
  · imodintro
    iintro %r #Hra #Hrn
    ihave HRd := hR s r h γ γk γr (srvLgReader s) iprop(levelTok 0 ∗ mvcc.api.mvccReaders E.γ 1) hmem $$ Hpkg Hra Hrn
    iExactEq HRd; rfl
  isplitl [Hcr Hlg₁ Hlg₂ Hlg₃ Hlg₄ Hbe]
  · iunfold srvCorruptRes
    iexists cm, hasherOf s h, memberVocab γ γk γr iprop(emp)
    iframe Hcf Hcr Hlg₁ Hlg₂ Hlg₃ Hlg₄ Hbe
    isplitr
    · iexact Hck
    isplitr
    · iexact HL
    isplitr
    · iexact HRd
    iexists tch
    iexact Hcht
  isplitl [Hlg₅]
  · iexact Hlg₅
  -- the initial check: `InitialCheck.spec` at the vocabulary whose thread resource is the slot and a store token
  imodintro
  iintro %Q HT HQ
  iunfold srvInitCheckOk
  iexists ⟨go.GoType.PointerType corruptionChecker.ty, #cm⟩,
    iprop(srvLgReader s ∗ mvcc.api.mvccReaders E.γ 1 ∗ emp)
  isplitr
  · iexact Hcf
  isplitr
  · iintro !> %Φ !> ⟨H0, Hl, Hm, -⟩ HΦ
    icases HL $$ %iprop(emp) with ⟨#HH, #HP⟩
    ihave HT : iprop(srvLgReader s ∗ (levelTok 0 ∗ mvcc.api.mvccReaders E.γ 1) ∗ emp) $$ [H0 Hl Hm]
    · iframe H0 Hl Hm
    wp_apply (hI (memberVocab γ γk γr iprop(srvLgReader s ∗ (levelTok 0 ∗ mvcc.api.mvccReaders E.γ 1) ∗ emp)) cm (hasherOf s h))
      $$ [HT] as %e ⟨%he, HT⟩
    · isplitr
      · iexact Hck
      isplitr
      · iExactEq HH; rfl
      isplitr
      · iExactEq HP; rfl
      isplitr
      · iintro !> %e He
        iExactEq He; rfl
      iExactEq HT; rfl
    ihave HT' : iprop(srvLgReader s ∗ (levelTok 0 ∗ mvcc.api.mvccReaders E.γ 1) ∗ emp) $$ [HT]
    · iExactEq HT; rfl
    icases HT' with ⟨Hl, ⟨H0, Hm⟩, -⟩
    iapply HΦ
    iframe H0 Hl Hm
    ipureintro; exact he
  icases HT with ⟨Hl, Hm⟩
  iframe Hl Hm
  iintro ⟨Hl, Hm, -⟩
  imodintro
  iapply HQ
  iframe Hl Hm


/-- **One store token out of the serving stock, and the stock back from it** (`srvServeStock`'s `srvRevokePoolN`
entries, at least one): the initial check's borrow; `R -∗ Q` returns it before anything else reads the stock. -/
theorem srvServeStock_borrow (s : Loc) (E : apply.AEnv GF) (q : Qp := (1 : Qp).half) :
    srvServeStock s E q ⊢ mvcc.api.mvccReaders E.γ 1 ∗ (mvcc.api.mvccReaders E.γ 1 -∗ srvServeStock s E q) := by
  have hpos : 1 ≤ srvRevokePoolN := by unfold srvRevokePoolN backend.rdPoolN; omega
  iintro H
  iunfold srvServeStock at H
  icases H with ⟨Hrb, Hl, Hd⟩
  icases (backend.bigSepL_replicate_pred _ srvRevokePoolN hpos).1 $$ Hl with ⟨Hl, ⟨⟨Hm, Hb⟩, Hba⟩⟩
  iframe Hm
  iintro Hm
  iunfold srvServeStock
  iframe Hrb Hd
  iapply (backend.bigSepL_replicate_pred _ srvRevokePoolN hpos).2
  iframe Hl Hm Hb Hba

/-- **The corruption checks' laws** (the adapter laws and `InitialCheck.spec`): what a producer of the dist member's
check resources takes, passed by its linking module. -/
abbrev corruptChecks.law : Prop :=
  adapterHash.law (GF := GF) ∧ adapterPeer.law (GF := GF) ∧ adapterRead.law (GF := GF) ∧
    corruptionChecker.InitialCheck.spec (GF := GF) (hG := hG) ∧
    -- (#99 boot7, 2026-12-20) mvcc's two laws `storageHashOk_of_store` takes (proved: the server Link's
    -- `mvcc.api.mvccApi_persistent_law_holds`, `mvcc.api.mvccApi_mvccState_reachable_law_holds`)
    mvcc.api.persistent.law (GF := GF) ∧ mvcc.api.mvccState_reachable.law (GF := GF)

/-- **A producer's form** (#99 walx, 2026-12-19): from `NewServer`'s post (`srvCorruptRaw`) and serving stock, with
`srvCheckFacts`, the running monitors' `srvCorruptRes` and, for any `Q` that the whole stock gives, the initial check
`srvInitCheckOk s Q`: its `R` is the fifth `lgMu` slot and a store token borrowed from the stock
(`srvServeStock_borrow`), and `R -∗ Q` puts the token back first, so `Q` sees the stock whole. -/
theorem srvCorruptRes_initCheck (hL : corruptChecks.law (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (dir : w64 → List GoString) (γ : ServerRaftNames) (γk : KVNames)
    (γr : ReadNames) (hmem : v3rpc.memberOf γ γk γr) (q : Qp := (1 : Qp).half) :
    srvCheckFacts s E dir γ γk γr ∗ srvCorruptRaw s E dir ∗ srvServeStock s E q ⊢
      srvCorruptRes s E γr ∗ ∀ Q : IProp GF, (srvServeStock s E q -∗ Q) -∗ srvInitCheckOk s Q := by
  obtain ⟨hH, hP, hR, hI, hp, hr⟩ := hL
  iintro ⟨#Hf, Hraw, Hstk⟩
  icases srvCorruptRes_of_raw hH hP hR hI hp hr s E dir γ γk γr hmem $$ [Hraw] with ⟨Hres, Hlg, #Hic⟩
  · iframe Hraw; iexact Hf
  icases srvServeStock_borrow s E q $$ Hstk with ⟨Htok, Hback⟩
  iframe Hres
  iintro %Q HQ
  iapply Hic $$ [Hlg Htok] [HQ Hback]
  · iframe Hlg Htok
  iintro ⟨-, Htok⟩
  iapply HQ
  iapply Hback $$ Htok


/-- **The monitors' run configuration with the pool, the checks running** (#99 walx, 2026-12-19): from `NewServer`'s
monitor configuration rows (`srvMonitorCfg`'s fields at `cfg`, the downgrade check and the WAL purge off, the
corruption check's period not negative), the feature gate's `CompactHashCheck` answer, the serving level bound, the
running monitors' resources and the serving stock: `srvMonitorsRun s E γr true`'s running case. -/
theorem srvMonitorsRun_of_res_pooled (s : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (fg : GoInterface) (b : Bool)
    (hd : cfg.DowngradeCheckTime' = W64 0) (hw : cfg.MaxWALFiles' = W64 0)
    (ht : 0 ≤ sint.Z cfg.CorruptCheckTime') (hfg : cfg.ServerFeatureGate' = fg) (hL : srvLevels (GF := GF)) :
    srvCfgFieldAddr s go!"CorruptCheckTime" ↦□ cfg.CorruptCheckTime' ∗
      srvCfgFieldAddr s go!"DowngradeCheckTime" ↦□ cfg.DowngradeCheckTime' ∗
      srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ cfg.ServerFeatureGate' ∗
      featureIs fg go!"CompactHashCheck" b ∗
      srvCfgFieldAddr s go!"MaxWALFiles" ↦□ cfg.MaxWALFiles' ∗
      srvCorruptRes s E γr ∗ srvServePooled s E ⊢
    srvMonitorsRun s E γr true := by
  iintro ⟨#Hc, #Hd, #Hf, #Hfo, #Hm, Hres, Hstk⟩
  iunfold srvMonitorsRun
  iexists cfg.CorruptCheckTime', b
  isplitr
  · ipureintro; exact ht
  iframe Hc
  isplitr
  · rw [← hd]; iexact Hd
  isplitr
  · iexists fg
    rw [← hfg]
    iframe Hf
    rw [hfg]; iexact Hfo
  isplitr
  · rw [← hw]; iexact Hm
  simp only [↓reduceIte]
  iframe Hstk
  iright
  iframe Hres
  ipureintro; exact hL


/-- A full serving stock also suffices once we commit to running with the pool. -/
theorem srvMonitorsRun_of_res (s : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (fg : GoInterface) (b : Bool)
    (hd : cfg.DowngradeCheckTime' = W64 0) (hw : cfg.MaxWALFiles' = W64 0)
    (ht : 0 ≤ sint.Z cfg.CorruptCheckTime') (hfg : cfg.ServerFeatureGate' = fg) (hL : srvLevels (GF := GF)) :
    srvCfgFieldAddr s go!"CorruptCheckTime" ↦□ cfg.CorruptCheckTime' ∗
      srvCfgFieldAddr s go!"DowngradeCheckTime" ↦□ cfg.DowngradeCheckTime' ∗
      srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ cfg.ServerFeatureGate' ∗
      featureIs fg go!"CompactHashCheck" b ∗
      srvCfgFieldAddr s go!"MaxWALFiles" ↦□ cfg.MaxWALFiles' ∗
      srvCorruptRes s E γr ∗ srvServeStock s E ⊢
    srvMonitorsRun s E γr true := by
  iintro ⟨#Hc, #Hd, #Hf, #Hfo, #Hm, Hres, Hstk⟩
  ihave Hstk := srvServeStock_weaken s E $$ Hstk
  iapply (srvMonitorsRun_of_res_pooled s E γr cfg fg b hd hw ht hfg hL)
  iframe Hc Hd Hf Hfo Hm Hres Hstk

/-- **A producer's form with the initial check optional** (#99 walx, 2026-12-19; for a start whose `Exist` answer `rb`
is not known): `srvCorruptRes`, the serving stock back, and the initial check as a wand over the stock, used only on a
restart (`initCheck_post`). -/
theorem srvCorruptRes_initCheckOpt (hL : corruptChecks.law (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (dir : w64 → List GoString) (γ : ServerRaftNames) (γk : KVNames)
    (γr : ReadNames) (hmem : v3rpc.memberOf γ γk γr) :
    srvCheckFacts s E dir γ γk γr ∗ srvCorruptRaw s E dir ∗ srvServeStock s E ⊢
      srvCorruptRes s E γr ∗ srvServeStock s E ∗
      ∀ Q : IProp GF, srvServeStock s E -∗ (srvServeStock s E -∗ Q) -∗ srvInitCheckOk s Q := by
  obtain ⟨hH, hP, hR, hI, hp, hr⟩ := hL
  iintro ⟨#Hf, Hraw, Hstk⟩
  icases srvCorruptRes_of_raw hH hP hR hI hp hr s E dir γ γk γr hmem $$ [Hraw] with ⟨Hres, Hlg, #Hic⟩
  · iframe Hraw; iexact Hf
  iframe Hres Hstk
  iintro %Q Hstk HQ
  icases srvServeStock_borrow s E $$ Hstk with ⟨Htok, Hback⟩
  iapply Hic $$ [Hlg Htok] [HQ Hback]
  · iframe Hlg Htok
  iintro ⟨-, Htok⟩
  iapply HQ
  iapply Hback $$ Htok

/-- **The start's post at an `Exist` answer `rb`** (#99): `false`, the row `Q` from the stock; `true`, the initial check
with `Q` given back (`srvCorruptRes_initCheckOpt`'s wand). -/
theorem initCheck_post (rb : Bool) (s : Loc) (E : apply.AEnv GF) (Q : IProp GF) :
    srvServeStock s E ∗ (∀ Q : IProp GF, srvServeStock s E -∗ (srvServeStock s E -∗ Q) -∗ srvInitCheckOk s Q) ∗
      (srvServeStock s E -∗ Q) ⊢ (⌜rb = false⌝ ∗ Q) ∨ srvInitCheckOk s Q := by
  iintro ⟨Hstk, Hic, HQ⟩
  cases rb
  · ileft
    isplitr
    · ipureintro; rfl
    iapply HQ $$ Hstk
  · iright
    iapply Hic $$ Hstk HQ

end Perennial.EtcdGrove.CorruptionCheck

end
