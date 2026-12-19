/-
**The dist member's corruption-check resources from `NewServer`'s raw materials** (#99 walx, 2026-12-19; boot3's
handoff item 3). Lean-first. A defs module: the adapter laws (`adapterHash.law`, `adapterPeer.law`,
`adapterRead.law`, `CorruptionCheckerAdapter.lean`) and `corruptionChecker.InitialCheck.spec` are hypotheses, which a
linking module passes (`CorruptionCheckerAdapterLinked.lean`, the server `Link`).

`srvCorruptRaw s E` (`InvCorruptMonitors.lean`, `NewServer`'s post) holds the checker field, `□ checkerOk cm hz` of the
hasher `hz = hasherAdapter{s, h}`, the checker's `mux` reader token, the mvcc hash storage fact `hashStoreOk E.γ h`,
five `lgMu` reader slots, `monitorKVHash`'s `bemu` slot and the compaction check's period field. With the member's
vocabulary (`memberVocab γ γk γr`) and
- the server facts `getPeerHashKVs` reads and every other member's peer URLs serving `hkvMemberAns γ γk`
  (`hkvPeersOk`), for `adapterPeer.law`;
- the hash storage's clauses at the store token `Th = mvccReaders E.γ 1` (`storageHashOk`) from the storage fact,
  for `adapterHash.law` (a hypothesis: the storage law is open, codex-1's `hashStoreAnswer`; its level question is
  open too, so the step is taken as a premise, `hStore`);
- the read loop's facts, for `adapterRead.law`, at a member of the history (`v3rpc.memberOf γ γk γr`),

`srvCorruptRes_of_raw` gives `srvCorruptRes s E γr` (what `Start` takes in `srvMonitorsRun`'s running case), the fifth
`lgMu` slot, and the initial check's form: for any `Q`, from that slot and one store token (`InitialCheck`'s `V.Tok`,
borrowed by the caller from its serving stock, `R -∗ Q` its give-back), `srvInitCheckOk s Q`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCorruptMonitors
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptionCheckerAdapter
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.corruptionChecker__InitialCheck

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

/-- **The server facts the adapter laws read** (persistent; see the file header): the package, the closed
channel, the cluster `cl` (its members' peer URLs `U`, its id), the member id, the logger, the peer round
tripper, the configuration's tick fields, every other member's peer URLs serving `hkvMemberAns γ γk`, and the hash
storage step (`hashStoreOk` gives `storageHashOk` at the store token). -/
def srvCheckFacts (s : Loc) (E : apply.AEnv GF) (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames)
    (cl lg : Loc) (U : w64 → Option (List GoString)) (cid me et tm : w64) (rt : GoInterface) : IProp GF :=
  iprop(□ (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
    context.isClosedchanInit ∗
    srvClusterAddr s ↦□ cl ∗ membership.isRaftClusterU cl U ∗ membership.clusterCid cl cid ∗
    srvMemberIDAddr s ↦□ me ∗ srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗
    structFieldRef EtcdServer go!"peerRt" s ↦□ rt ∗ transport.peerRtOk rt ∗
    srvCfgFieldAddr s go!"ElectionTicks" ↦□ et ∗ srvCfgFieldAddr s go!"TickMs" ↦□ tm ∗
    hkvPeersOk U (hkvMemberAns γ γk) ∗
    ∀ h : GoInterface, mvcc.api.hashStoreOk E.γ h -∗ storageHashOk γ γk γr (mvcc.api.mvccReaders E.γ 1) h))

instance srvCheckFacts_persistent (s : Loc) (E : apply.AEnv GF) (γ : ServerRaftNames) (γk : KVNames)
    (γr : ReadNames) (cl lg : Loc) (U : w64 → Option (List GoString)) (cid me et tm : w64) (rt : GoInterface) :
    Persistent (srvCheckFacts (GF := GF) s E γ γk γr cl lg U cid me et tm rt) := by
  unfold srvCheckFacts; infer_instance

/-- Five copies, one by one. -/
theorem replicate5_split (P : IProp GF) : ([∗list] _x ∈ List.replicate 5 (), P) ⊢ P ∗ P ∗ P ∗ P ∗ P := by
  have h : List.replicate 5 () = [(), (), (), (), ()] := rfl
  rw [h]
  iintro H
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, H⟩
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨H2, H⟩
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨H3, H⟩
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨H4, H⟩
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨H5, -⟩
  iframe H1 H2 H3 H4 H5

/-- **`srvCorruptRes`, the fifth `lgMu` slot and the initial check, from `srvCorruptRaw`** (see the file header). -/
theorem srvCorruptRes_of_raw
    (hH : adapterHash.law (GF := GF)) (hP : adapterPeer.law (GF := GF)) (hR : adapterRead.law (GF := GF))
    (hI : corruptionChecker.InitialCheck.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames)
    (cl lg : Loc) (U : w64 → Option (List GoString)) (cid me et tm : w64) (rt : GoInterface)
    (hmem : v3rpc.memberOf γ γk γr) :
    srvCheckFacts s E γ γk γr cl lg U cid me et tm rt ∗ srvCorruptRaw s E ⊢
      srvCorruptRes s E γr ∗ srvLgReader s ∗
      □ ∀ Q : IProp GF, srvLgReader s ∗ mvcc.api.mvccReaders E.γ 1 -∗
        (srvLgReader s ∗ mvcc.api.mvccReaders E.γ 1 -∗ Q) -∗ srvInitCheckOk s Q := by
  iintro ⟨#Hf, Hraw⟩
  iunfold srvCheckFacts at Hf
  icases Hf with ⟨#Hpkg, #Hcci, #Hcl, #HU, #Hcid, #Hme, #Hlg, #Hzlg, #Hrt, #Hrto, #Het, #Htm, #Hpeers, #Hstore⟩
  iunfold srvCorruptRaw at Hraw
  icases Hraw with ⟨%cm, %h, #Hcf, #Hck, Hcr, Hhs, Hlgs, Hbe, %tch, #Hcht⟩
  ihave #Hsh := Hstore $$ %h Hhs
  -- the five `lgMu` slots: four for `srvCorruptRes`, one for the initial check
  icases replicate5_split (srvLgReader s) $$ Hlgs with ⟨Hlg₁, Hlg₂, Hlg₃, Hlg₄, Hlg₅⟩
  -- the hasher's contracts at any thread resource, by the adapter laws
  ihave #HL : iprop(□ ∀ Tr : IProp GF,
      hasherHashOk (vocabTok (memberVocab γ γk γr iprop(emp)) (srvHashTok s E Tr)) (hasherOf s h) ∗
      hasherPeerOk (vocabTok (memberVocab γ γk γr iprop(emp)) (srvHashTok s E Tr)) (hasherOf s h)) $$ []
  · imodintro
    iintro %Tr
    isplitl
    · ihave HH := hH s h γ γk γr me et tm (mvcc.api.mvccReaders E.γ 1) (srvLgReader s) Tr $$ Hpkg Hme Het Htm Hsh
      iExactEq HH; rfl
    · ihave HP := hP s cl lg U cid me et tm rt h γ γk γr (mvcc.api.mvccReaders E.γ 1) Tr
        $$ Hpkg Hcci Hcl HU Hcid Hme Hlg Hzlg Hrt Hrto Het Htm Hpeers
      iExactEq HP; rfl
  ihave #HRd : iprop(□ ∀ r : Loc, srvReadAddr s ↦□ r -∗ isReadNotify r γr -∗
      hasherReadOk (vocabTok (memberVocab γ γk γr iprop(emp)) (srvHashTok s E (readReader r γr)))
        (hasherOf s h)) $$ []
  · imodintro
    iintro %r #Hra #Hrn
    ihave HRd := hR s r h γ γk γr (srvLgReader s) (mvcc.api.mvccReaders E.γ 1) hmem $$ Hpkg Hra Hrn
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
  · iintro !> %Φ !> HT HΦ
    icases HL $$ %iprop(emp) with ⟨#HH, #HP⟩
    wp_apply (hI (memberVocab γ γk γr iprop(srvLgReader s ∗ mvcc.api.mvccReaders E.γ 1 ∗ emp)) cm (hasherOf s h))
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
    iapply HΦ
    iframe HT
    ipureintro; exact he
  icases HT with ⟨Hl, Hm⟩
  iframe Hl Hm
  iintro ⟨Hl, Hm, -⟩
  iapply HQ
  iframe Hl Hm

end Perennial.EtcdGrove.CorruptionCheck

end
