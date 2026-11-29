/- Lean-first (no Rocq counterpart).
# `raft/kvraft/cmd/kvraft-contract`: the top-level robustness theorem in contract mode (2026-11-29, #64 M5)

`kvraft_contract_robust.spec` (`KvRaft/Spec/.../kvraft/cmd/kvraft_contract/TopLevelRobustness.lean`),
proved as `kvraft_robust` (`KvRaft/Proof/.../kvraft/TopLevelRobustness.lean`, its header), whose start,
client and first generations it reuses unchanged (`kvGlobals`, `kvPc`, `kvPcSkip`, `kvClient`,
`kvPc_first`, `kvClient_stable`, `kvClient_skip`, the list lemmas): only the replica's program differs,
so the copies here are the ones that name it, with kvraft's linked `wp_RunNodeContract` for `wp_RunNode`:

* `kvReplicaC_wp`, `kvRepC_gen` (`ReplicaLinked.lean`'s `kvReplica_wp`, `kvRep_gen`);
* `kvPcC_crashBoot`, `kvPcC_skip_crashBoot` (`kvPc_crashBoot`, `kvPc_skip_crashBoot`);
* `kvraft_contract_robust` (`kvraft_robust`'s proof).

**Pending** (#64 M5): kvraft's `Link` links `RunNodeContract` over `runContract.spec`, which no result
proves yet (its proof, and those of `persistEntries` and `splitAllowed` it uses, are on other branches),
so `wp_RunNodeContract` takes it as a hypothesis (`h_kvraft_runContract`, `section links_pending`), and
so does every theorem here, as `runContract_pending`: `runContract.spec` at every generation. It goes
when the Link is regenerated with the proof.
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.cmd.kvraft_contract.TopLevelRobustness
public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.TopLevelRobustness

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft_contract

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Iris.Std Robustness NetFs Net go_etcd_io.raft.v3 kvraft
open raft_kvreconf (bootVoters)

section pending
attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExtsInterp kvraftExts_hasNet kvraftExts_hasFs

/-- **`runContract.spec`, pending** (see the file header): at every generation's heap and storage
registry. -/
def runContract_pending : Prop :=
  ∀ [GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
    [go.Semantics] [github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvcheck.Assumptions]
    [KdStor GF],
    runContract.spec (GF := GF) (hG := hG)

end pending

section replica
attribute [local instance] NetFs.kvraftExts NetFs.kvraftExtsSemantics NetFs.kvraftExtsInterp NetFs.kvraftExts_hasReflect
  NetFs.kvraftExts_hasNet NetFs.kvraftExts_hasFs

variable [go_gctx : GoGlobalContext] [go.IntoValInj GoString] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [Net.NetProtoGS] [KdStor GF]
variable [sem : go.Semantics]
variable [github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvcheck.Assumptions]
variable [net.Assumptions]
variable [go_etcd_io.raft.v3.Assumptions]
variable [github_com.mit_pdos.gokv.trusted_proph.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.lib.durable.Assumptions]
variable [time.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.lib.lintest.Assumptions]
variable [NaInvG GF]
variable [_root_.Perennial.internal.filepathlite.Assumptions]
variable [_root_.Perennial.path.filepath.Assumptions]
variable [os.Assumptions]
variable [syscall.Assumptions]
variable [_root_.Perennial.errors.Assumptions]
variable [_root_.Perennial.log.NewModel]

/-- **A replica's program in contract mode** (`kvReplica_wp`'s proof, `wp_RunNodeContract` for
`wp_RunNode`): from the generation's empty package state and,
if `RunNode`'s check passes (`runNodeOk`; otherwise it returns at once), the replica's address
protocols and the start resource at every address map holding exactly the addresses, given the
globals the package's imports' facts give (`TopPkg.lean`), which `RunNode` reads too. -/
theorem kvReplicaC_wp
    (γ : KdNames) (vs : List w64) (cl : ClusterConfig) (addrs dir : GoString) (id : w64)
    (h_runContract : runContract.spec (GF := GF) (hG := hG)) :
    ⊢ ownGoState (GF := GF) ∅ -∗
      (⌜runNodeOk (splitAddrs addrs) (uint.nat id) dir (uint.nat cl.voters)
        (uint.nat cl.maxSizePerMsg) (uint.nat cl.maxCommittedSizePerReady) (uint.nat cl.maxInflightMsgs)⌝ -∗
        (∀ a, ⌜(splitAddrs addrs)[uint.nat id - 1]? = some a⌝ -∗
          addrProto a (kvP (kvFacts γ (fun _ => True)) id) (kvQ (kvFacts γ (fun _ => True)) id)) ∗
        (raft_kvcheck.connGlobals -∗ context.isClosedchanInit -∗ ∀ M, ⌜addrMapOk (splitAddrs addrs) M⌝ -∗
          kvNodeStart γ vs dir id dir ⟨cl.voters, cl.preVote, cl.checkQuorum, cl.stepDownOnRemoval,
            cl.maxSizePerMsg, cl.maxCommittedSizePerReady, cl.maxInflightMsgs⟩ M)) -∗
      WP (kvraftContractReplicaProgram cl addrs dir id) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs Hres
  unfold kvraftContractReplicaProgram
  wp_apply (github_com.mit_pdos.etcd_grove.examples.raft.kvraft.wp_initialize' _
      github_com.mit_pdos.etcd_grove.examples.raft.kvraft.getIsPkgInit_wf) $$ [Hgs] as ⟨-, #Hpkg⟩
  · rw [ownInitializing_unseal]
    unfold ownInitializingDef
    iexists ∅
    iframe Hgs
    iintro !>
    iapply BigSepM.bigSepM_empty.2
    iempintro
  -- the globals `RunNode` reads, from the package's imports' facts
  ihave ⟨#Hnet, #Hctx⟩ := kvraft_pkg_deps $$ Hpkg
  ihave #Hcg := connGlobals_of_net $$ Hnet
  ihave #Hcc := context.isClosedchanInit_of_init $$ Hctx
  ihave Hcg' := connGlobals_of_net $$ Hnet
  unfold raft_kvcheck.connGlobals
  icases Hcg' with ⟨%eof, %ed, %et, #Heof, #Hed, -⟩
  wp_pures
  wp_apply (kvraftLink.kvraft.wp_RunNodeContract γ vs dir h_runContract id addrs dir cl.voters cl.preVote
      cl.checkQuorum cl.stepDownOnRemoval cl.maxSizePerMsg cl.maxCommittedSizePerReady
      cl.maxInflightMsgs eof ed) $$ [Hres]
  · iframe Heof Hed Hcc
    iintro %h
    ihave ⟨Hproto, HS⟩ := Hres $$ %h
    iframe Hproto
    iapply HS $$ Hcg Hcc
  ipureintro; rfl

/-- **A replica's generation in contract mode** (`kvRep_gen`'s proof, `kvReplicaC_wp` for
`kvReplica_wp`; the body of `Net.CrashBootWp` for replica `id`), at the generation's
storage registry (the section's `KdStor`, whose invariant it takes): the boot (`kvGen_boot`), then
the program's WP
(`kvReplica_wp`) and the crash obligation (`kvGen_crash`, with one later credit), which gives the next
generation's `kvGen` at the same file. -/
theorem kvRepC_gen
    (γ : KdNames) (vs : List w64) (cl : ClusterConfig) (addrs dir : GoString) (id : w64)
    (f : DurFs.DFile) (R : Fs.Roots)
    (hrun : runNodeOk (splitAddrs addrs) (uint.nat id) dir (uint.nat cl.voters)
      (uint.nat cl.maxSizePerMsg) (uint.nat cl.maxCommittedSizePerReady) (uint.nat cl.maxInflightMsgs))
    (hR : Fs.RootsOk R) (hr : (f.d, f.J) ∈ R) (hd : f.d = dir) (hf : f.Ok)
    (hname : f.name = kdFileName dir id) (hmax : uint.nat id ≤ γ.max)
    (hγ : γ.r.cluster.dup = true ∧ γ.r.cluster.bootLen = 0 ∧ Cluster.trace γ.r.cluster = none ∧
      γ.r.cluster.snapLoc = (fun _ => none) ∧ γ.r.cluster.maxData = none ∧ γ.max < 2 ^ 32)
    (hopts : kvOptsOk ⟨cl.voters, cl.preVote, cl.checkQuorum, cl.stepDownOnRemoval,
      cl.maxSizePerMsg, cl.maxCommittedSizePerReady, cl.maxInflightMsgs⟩)
    (hvs : vs = raft_kvreconf.bootVoters (uint.nat cl.voters))
    (h_runContract : runContract.spec (GF := GF) (hG := hG)) :
    ⊢ kdStorInv (GF := GF) -∗ kdCluster γ vs -∗ readyFits γ.r.cluster kdRaftN -∗
      □ (∀ a, ⌜(splitAddrs addrs)[uint.nat id - 1]? = some a⌝ -∗
        addrProto a (kvP (kvFacts γ (fun _ => True)) id) (kvQ (kvFacts γ (fun _ => True)) id)) -∗
      □ (∀ M, ⌜addrMapOk (splitAddrs addrs) M⌝ -∗ kvPeerAddrs γ id M) -∗
      kvGen γ id f R -∗ ownGoState ∅ ={⊤}=∗
      (WP (kvraftContractReplicaProgram cl addrs dir id) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} ∗
        ∀ (L' : GooseLocalGS GF) (V' : Fs.Hist), £ 1 -∗
          crashed (hC := hG.goose_localGS.goose_crashGS) -∗ Fs.osInv (L := L') -∗
          Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := hG.goose_localGS))
            (Fs.gooseOsGS (L := L')) [] false V' ={⊤}=∗
          kvGen (hG := ⟨hG.goose_globalGS, L'⟩) γ id f R) := by
  iintro #Hsi #Hcl #Hrf #Hpr #Hpeer Hg Hgs
  imod kvGen_boot γ vs dir id f R hR hr hd hf hname ⟨hrun.2.1, hmax⟩ $$ Hcl Hg
    with ⟨%fl, ⟨%hfl1, %hfl2⟩, Hst, Hk⟩
  imodintro
  isplitl [Hgs Hst]
  · iapply kvReplicaC_wp γ vs cl addrs dir id h_runContract $$ Hgs
    iintro %-
    isplitr
    · iexact Hpr
    iintro #Hcg #Hcc %M %hM
    unfold kvNodeStart
    isplitr
    · ipureintro; rfl
    iexists fl, (1 : Qp).half
    iframe Hst
    isplitr
    · unfold kvStartGlobals
      unfold raft_kvcheck.connGlobals
      icases Hcg with ⟨%eof, %ed, %et, -, #Hed, #Het⟩
      iframe Hrf Hsi Hcc
      isplitr
      · ipureintro; exact hγ
      isplitr
      · iexists et; iexact Het
      · iexists ed; iexact Hed
    isplitr
    · iapply Hpeer; ipureintro; exact hM
    ipureintro; exact ⟨hopts, hvs⟩
  · iintro %L' %V' Hlc #Hcr #Hos' Hrest
    -- (the rest of the file's directory, `kvDirRest`, and of the crash's file system are dropped:
    -- kvraft has no other file)
    imod kvGen_crash γ vs id fl L' V' $$ Hcl Hk Hlc Hcr Hrest Hos' with ⟨Hg', -, -⟩
    rw [hfl1, hfl2]
    imodintro
    unfold kvGen
    iexists V'
    iexact Hg'

end replica

attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExtsInterp kvraftExtsCrashInterp
  kvraftExts_hasNet kvraftExts_hasFs GooseGlobalGS.gooseInvGS

section gen
variable [go_gctx : GoGlobalContext] {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF]
variable [π : Net.NetProtoGS]
variable [lctx : GoLocalContext] [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvcheck.Assumptions]
variable [log_sem : log.NewModel] [NaInvG GF]

/-- **Every generation of replica `i + 1`, in contract mode** (`kvPc_crashBoot`'s proof; `CrashBootWp`): the Go context substituted, a fresh
storage registry, then `kvRep_gen`; after a crash, the next generation's `kvPc`. -/
theorem kvPcC_crashBoot (h_runContract : runContract_pending)
    (γ : KdNames) (cl : ClusterConfig) (addrs dir : GoString) (i : Nat)
    (hi : i < (splitAddrs addrs).length)
    (hvc : validCluster (splitAddrs addrs) (uint.nat cl.voters) (uint.nat cl.maxSizePerMsg)
      (uint.nat cl.maxCommittedSizePerReady) (uint.nat cl.maxInflightMsgs) = true)
    (hdir : dir.length < 2 ^ 39)
    (hγ : γ.max = (splitAddrs addrs).length ∧ γ.r.cluster.dup = true ∧ γ.r.cluster.bootLen = 0 ∧
      Cluster.trace γ.r.cluster = none ∧ γ.r.cluster.snapLoc = (fun _ => none) ∧
      γ.r.cluster.maxData = none) :
    CrashBootWp (GF := GF) (kvraftContractReplicaProgram cl addrs dir (W64 ((i : Int) + 1)))
      (kvPc γ (bootVoters (uint.nat cl.voters)) (splitAddrs addrs) dir (W64 ((i : Int) + 1))) := by
  intro L hL
  subst hL
  try dsimp only
  letI hG : HeapGS .hasLC GF := ⟨G, L⟩
  have hva := validAddrs_of_validCluster hvc
  unfold validAddrs at hva
  obtain ⟨hok, -, hlen, -⟩ := of_decide_eq_true hva
  have hcl := clOk_of_validCluster _ cl hvc
  obtain ⟨hid1, hid2, hid32, hget⟩ := replica_id (splitAddrs addrs) i hi hlen
  unfold kvPc
  try dsimp only
  iintro ⟨#Hgl, ⟨%J, %R, ⟨%hJ, %hR⟩, Hg⟩, Hgs⟩ -
  imod kdStor_alloc (GF := GF) ⊤ with ⟨%k, #Hsi⟩
  letI : KdStor GF := k
  have Hrep := kvRepC_gen (GF := GF) γ (bootVoters (uint.nat cl.voters)) cl
    addrs dir (W64 ((i : Int) + 1)) (kvDFile dir J (W64 ((i : Int) + 1))) R
    ⟨hvc, hid1, hid2, hdir⟩
    hR hJ rfl (kvDFile_ok dir J _ (hR.2.2 _ hJ).1 hdir hid32) (kvDFile_name dir J _)
    (by rw [hγ.1]; exact hid2)
    ⟨hγ.2.1, hγ.2.2.1, hγ.2.2.2.1, hγ.2.2.2.2.1, hγ.2.2.2.2.2, by rw [hγ.1]; exact hlen⟩
    (kvOptsOk_of_clOk cl _ hcl hlen) rfl h_runContract
  unfold kvGlobals
  icases Hgl with ⟨#Hc, #Hp, #Ha, #Hsn, #Hinv, #Hrf, #Haddrs⟩
  ihave #Hkc := kvraft_kdCluster γ (bootVoters (uint.nat cl.voters)) $$ Hc Hp Ha Hsn Hinv
    %(hγ.2.2.2.1)
  imod Hrep $$ Hsi Hkc Hrf [] [] Hg Hgs with ⟨Hwp, Hcr⟩
  · imodintro
    iintro %a %ha
    rw [hget] at ha
    cases ha
    ihave H := BigSepL.bigSepL_lookup (Φ := fun i a => Net.addrProto a
      (kvP (kvFactsG γ (fun _ => True)) (W64 ((i : Int) + 1)))
      (kvQG (kvFactsG γ (fun _ => True)) (W64 ((i : Int) + 1))))
      (List.getElem?_eq_getElem hi) $$ Haddrs
    rw [kvFacts_eq, kvQ_eq]
    iexact H
  · imodintro
    iintro %M %hM
    iapply kvraft_peerAddrs γ _ _ M hM hok
    iexact Haddrs
  imodintro
  iframe Hwp
  iintro %L' %V' Hcd Hos' Hrest Hgs' Hlc
  imod Hcr $$ %L' %V' Hlc Hcd Hos' Hrest with Hg'
  imodintro
  iframe Hgs' Hc Hp Ha Hsn Hinv Hrf Haddrs
  iexists J, R
  iframe Hg'
  ipureintro; exact ⟨hJ, hR⟩

/-- **Every generation of a replica whose `RunNodeContract` returns at once** (`kvPc_skip_crashBoot`'s proof) (`CrashBootWp`): its program
runs kvraft's initialization, then `RunNode`'s check fails (`kvReplica_wp`, nothing else needed);
after a crash, the next generation's empty package state. (`γ` names the specs' facts, unused.) -/
theorem kvPcC_skip_crashBoot (h_runContract : runContract_pending) (γ : KdNames) (cl : ClusterConfig) (addrs dir : GoString) (id : w64)
    (hno : ¬ runNodeOk (splitAddrs addrs) (uint.nat id) dir (uint.nat cl.voters)
      (uint.nat cl.maxSizePerMsg) (uint.nat cl.maxCommittedSizePerReady)
      (uint.nat cl.maxInflightMsgs)) :
    CrashBootWp (GF := GF) (kvraftContractReplicaProgram cl addrs dir id) kvPcSkip := by
  intro L hL
  subst hL
  try dsimp only
  letI hG : HeapGS .hasLC GF := ⟨G, L⟩
  letI : KdStor GF := ⟨0⟩
  unfold kvPcSkip
  iintro Hgs -
  imodintro
  isplitl [Hgs]
  · iapply kvReplicaC_wp (GF := GF) γ [] cl addrs dir id h_runContract $$ Hgs
    iintro %h
    iexfalso
    ipureintro
    exact hno h
  · iintro %L' %V' - - - Hgs' -
    imodintro
    iexact Hgs'

end gen

section top
variable [go_gctx : GoGlobalContext]

/-- **kvraft in contract mode is robust** (`kvraft_contract_robust.spec`): `kvraft_robust`'s proof (its
three cases, by the programs' checks), every replica's generations those of `RunNodeContract`
(`kvPcC_crashBoot`, `kvPcC_skip_crashBoot`). Over `runContract_pending` until `runContract`'s proof
lands (see the file header). -/
theorem kvraft_contract_robust (h_runContract : runContract_pending) :
    kvraft_contract_robust.spec := by
  intro lctx sem package_sem log_sem cl dir replicas σc g
    hrep addrs hfresh hig hil
  have hm : replicas.length ≤ (splitAddrs addrs).length := by
    have h := splitAddrs_intercalate_length (replicas.map (·.1))
    rw [List.length_map] at h
    exact h
  by_cases hva : validAddrs (splitAddrs addrs) (uint.nat cl.voters) = true
  case neg =>
    -- invalid addresses: every program returns at once
    refine Net.robust_of_netFsBoot_addrs (GF := kvraftGF) [] _ _ g _ _ List.nodup_nil
      (fun _ h => by cases h) ?_ hfresh hig hil
    intro G hrb
    iintro -
    imod Net.netProto_alloc (GF := kvraftGF) ⊤ with ⟨%π, -⟩
    letI : Net.NetProtoGS := π
    -- (a store, only to name the specs' facts)
    imod kvraft_store_alloc (GF := kvraftGF) ⊤ 1 1 (Nat.le_refl _) (Nat.le_refl _) (by decide)
      (by omega) with ⟨%γ, -⟩
    imodintro
    iexists (fun _ => kvPcSkip (GF := kvraftGF))
    iexists (fun _ => iprop(True))
    isplitr
    · ipureintro
      intro i m hm'
      obtain ⟨p, -, rfl, -⟩ := replica_mem _ replicas i m hm'
      exact kvPcC_skip_crashBoot h_runContract γ cl addrs dir _
        (fun h => hva (validAddrs_of_validCluster h.1))
    isplitr
    · ipureintro
      intro j m hm'
      match j, hm' with
      | 0, hm' =>
        cases hm'
        exact kvClient_skip γ cl addrs σc hva (by omega)
    isplitl
    · iapply bigSepL_of_forall
      intro k m
      iintro %L %_ - Hgs
      imodintro
      unfold kvPcSkip
      iexact Hgs
    · iapply BigSepL.bigSepL_cons.2
      isplitl
      · itrivial
      · iapply BigSepL.bigSepL_nil.2
        iempintro
  -- valid addresses
  have hva' := hva
  unfold validAddrs at hva'
  obtain ⟨hok, hnd, hn, hv1, hvn⟩ := of_decide_eq_true hva'
  refine Net.robust_of_netFsBoot_addrs (GF := kvraftGF) (splitAddrs addrs) _ _ g _ _ hnd hok ?_
    hfresh hig hil
  intro G hrb
  iintro Hs
  imod Net.netProto_alloc (GF := kvraftGF) ⊤ with ⟨%π, #Hreg⟩
  letI : Net.NetProtoGS := π
  imod kvraft_store_alloc (GF := kvraftGF) ⊤ (splitAddrs addrs).length (uint.nat cl.voters) hv1 hvn
    hn (by omega)
    with ⟨%γ, %hγ, #Hc, #Hp, #Ha, #Hsn, #Hinv, #Hrf, Hnodes, Hval, Hopn, Hrseq⟩
  imod kvraft_addrs_alloc (GF := kvraftGF) (F := kvFactsG γ (fun _ => True)) ⊤ (splitAddrs addrs)
    $$ Hreg Hs with #Haddrs
  ihave #Hgl : kvGlobals γ (bootVoters (uint.nat cl.voters)) (splitAddrs addrs) $$ []
  · unfold kvGlobals
    iframe Hc Hp Ha Hsn Hinv Hrf Haddrs
  have hcs : ∀ (j : Nat) (m : Expr × state), [(kvcheckProgram cl addrs, σc)][j]? = some m →
      StableBootWp (GF := kvraftGF) m.1 m.2 (kvClient γ (splitAddrs addrs)) := by
    intro j m hm'
    match j, hm' with
    | 0, hm' =>
      cases hm'
      exact kvClient_stable γ cl addrs σc hva (by omega)
  by_cases hrun : validCluster (splitAddrs addrs) (uint.nat cl.voters) (uint.nat cl.maxSizePerMsg)
      (uint.nat cl.maxCommittedSizePerReady) (uint.nat cl.maxInflightMsgs) = true ∧
      dir.length < 2 ^ 39
  case neg =>
    -- `RunNode`'s check fails: the replicas return at once, the client runs
    imodintro
    iexists (fun _ => kvPcSkip (GF := kvraftGF))
    iexists (fun _ => kvClient γ (splitAddrs addrs))
    isplitr
    · ipureintro
      intro i m hm'
      obtain ⟨p, -, rfl, -⟩ := replica_mem _ replicas i m hm'
      exact kvPcC_skip_crashBoot h_runContract γ cl addrs dir _ (fun h => hrun ⟨h.1, h.2.2.2⟩)
    isplitr
    · ipureintro; exact hcs
    isplitl []
    · iapply bigSepL_of_forall
      intro k m
      iintro %L %_ - Hgs
      imodintro
      unfold kvPcSkip
      iexact Hgs
    · iapply BigSepL.bigSepL_cons.2
      dsimp only
      isplitl [Hval Hopn Hrseq]
      · unfold kvClient
        iframe Hinv Hval Hopn Haddrs Hrseq
      · iapply BigSepL.bigSepL_nil.2
        iempintro
  -- both checks pass: every replica runs
  obtain ⟨hvc, hdir⟩ := hrun
  imodintro
  iexists (fun i L => kvPc γ (bootVoters (uint.nat cl.voters)) (splitAddrs addrs) dir
    (W64 ((i : Int) + 1)) L)
  iexists (fun _ => kvClient γ (splitAddrs addrs))
  isplitr
  · ipureintro
    intro i m hm'
    obtain ⟨p, hp, rfl, -⟩ := replica_mem _ replicas i m hm'
    have hi : i < replicas.length := (List.getElem?_eq_some_iff.1 hp).1
    exact kvPcC_crashBoot h_runContract γ cl addrs dir i (by omega) hvc hdir hγ
  isplitr
  · ipureintro; exact hcs
  isplitl [Hnodes]
  · ihave Hn := bootVoters_bigSepL_le (fun id => iprop(raftState γ.r.cluster id RaftState.init ∗
      nodeVacant γ.r.cluster id)) _
      (replicas.mapIdx fun i p => (kvraftContractReplicaProgram cl addrs dir (W64 ((i : Int) + 1)), p.2))
      (by simp; omega) $$ Hnodes
    iapply BigSepL.bigSepL_impl $$ Hn
    imodintro
    iintro %k %m %hk H %L %hL Hfs Hgs
    obtain ⟨p, hp, rfl, hmem⟩ := replica_mem _ replicas k m hk
    have hk' : k < (splitAddrs addrs).length := by
      have := (List.getElem?_eq_some_iff.1 hp).1; omega
    obtain ⟨hroot, hempty⟩ := hrep p.1 p.2 (List.mem_of_getElem? hp)
    have hfs : Fs.FsInit (fsOf p.2) := (hil _ (List.mem_append_left _ hmem)).2.1
    iapply kvPc_first γ _ _ dir _ (fsOf p.2) hfs hroot hempty hdir
      (replica_id _ k hk' hn).2.2.1 L hL $$ [H] Hfs Hgs
    iframe Hgl H
  · iapply BigSepL.bigSepL_cons.2
    dsimp only
    isplitl [Hval Hopn Hrseq]
    · unfold kvClient
      iframe Hinv Hval Hopn Haddrs Hrseq
    · iapply BigSepL.bigSepL_nil.2
      iempintro

#print axioms kvraft_contract_robust

end top

end kvraft_contract
end EtcdGrove
end Perennial
