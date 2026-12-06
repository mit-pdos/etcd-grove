/-
# kvsimple's top level: `kvsimple_robust` (2026-12-02)

The proof of `kvsimple_robust.spec` (`KvRaft/Spec/.../kvraft/kvsimple/TopLevelRobustness.lean`;
notes/scw-raft-simple.md, "The proof plan"), from kvsimple's linked results (`kvsimple/Link.lean`) and
kvraft's top-level machinery (`kvraft/TopLevelRobustness.lean`: the replicas' generations `kvPc`, the
first generation `kvPc_first`, the client's share `kvClient`; `kvraft_store_alloc`,
`kvraft_addrs_alloc`), over the same bridge (`Net.robust_of_netFsBoot_addrs`). Two cases, by
`WellFormed`:
* the deployment is not well formed: every program returns at once, the bridge at no address;
* it is: raft's cluster and the store at the bootstrap voters `1 … d.voters`, the addresses'
  protocols, every replica's generations (`kvsimplePc_crashBoot`, kvraft's `kvRep_gen` with
  kvsimple's program) and the checker (`kvsimpleClient_stable`).
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.TopLevelRobustness
public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Link
public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.PkgTable
public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.TopLevelRobustness
public import Proof.SliceLit

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace raft_kvsimple

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Iris.Std Robustness NetFs Net go_etcd_io.raft.v3
open kvraft
open raft_kvreconf (bootVoters)
open kvsimple_dist

/-! ## The deployment's literal -/

section lit
attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExtsInterp kvraftExts_hasClock
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Assumptions]

/-- **The deployment's literal evaluates** to a Go value holding `d`, its addresses' slice
read-only. -/
theorem wp_deploymentLit {s : Stuckness} {E : CoPset} (d : Deployment) (Φ : val → IProp GF) :
    iprop(∀ v : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Deployment,
        v.Replicas' ↦*□ d.replicas -∗ ⌜v.Voters' = d.voters ∧ v.Dir' = d.dir⌝ -∗ Φ #v) ⊢
      WP (deploymentLit d) @ s; E {{ Φ }} := by
  iintro HΦ
  simp only [deploymentLit]
  wp_pures
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType go.string))))
    (Val (LiteralValueV _)))
  iapply (wp_sliceLit_exprs (V := GoString) (t := go.string) (fun a => Val #a)
    (fun a v => iprop(⌜v = id a⌝))
    (fun a Ψ => by iintro H'; wp_pures; iapply H'; ipureintro; rfl) d.replicas)
  iintro %sl %vs Hsl Hvs
  ihave %Hvs := bigSepL2_eq_map id d.replicas vs $$ Hvs
  rw [List.map_id] at Hvs
  subst Hvs
  imod (ownSlice_persist _ _ _) $$ Hsl with Hsl
  ipersist Hsl
  wp_pures
  iapply HΦ
  · iexact Hsl
  · ipureintro; exact ⟨rfl, rfl⟩

end lit

/-! ## The programs' WPs -/

section progs
attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExtsInterp kvraftExts_hasReflect kvraftExts_hasClock
  kvraftExts_hasNet kvraftExts_hasFs

variable [go_gctx : GoGlobalContext] [go.IntoValInj GoString] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [Net.NetProtoGS] [KdStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Assumptions]
variable [NaInvG GF]

/-- An initialized `kvsimple` has initialized `net` and `context`. -/
theorem kvsimple_pkg_deps :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple ⊢
      isPkgInit (PROP := IProp GF) pkg_id.net ∗ isPkgInit (PROP := IProp GF) pkg_id.context := by
  iintro #Hpkg
  isplitr
  · iPkgInit
  · iPkgInit

/-- **Replica `i + 1`'s program** (`crashing`'s): kvsimple's initialization, then
`Replica(d, i)`, from the generation's empty package state and, if `Replica`'s check passes, the
replica's address protocols and `RunNode`'s start resource at every address map. -/
theorem kvsimpleReplica_wp
    (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (γ : KdNames) (vs : List w64) (d : Deployment) (i : Nat) :
    ⊢ ownGoState (GF := GF) ∅ -∗
      (⌜wellFormed d.replicas d.voters d.dir = true ∧ uint.nat (W64 (i : Int)) < d.replicas.length⌝ -∗
        (∀ a, ⌜d.replicas[uint.nat (W64 (i : Int))]? = some a⌝ -∗
          addrProto a (kvP (kvFacts γ (fun _ => True)) (W64 (i : Int) + W64 1))
            (kvQ (kvFacts γ (fun _ => True)) (W64 (i : Int) + W64 1))) ∗
        (raft_kvcheck.connGlobals -∗ context.isClosedchanInit -∗ ∀ M, ⌜addrMapOk d.replicas M⌝ -∗
          kvNodeStart γ vs d.dir (W64 (i : Int) + W64 1) d.dir (simpleOpts d.voters) M)) -∗
      WP (github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.initialize' #() ;;
          (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Replica) (deploymentLit d)
            #(W64 (i : Int))) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs Hres
  wp_apply (github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.wp_initialize' hfips _
      github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.getIsPkgInit_wf) $$ [Hgs]
    as ⟨-, #Hpkg⟩
  · rw [ownInitializing_unseal]
    unfold ownInitializingDef
    iexists ∅
    iframe Hgs
    iintro !>
    iapply BigSepM.bigSepM_empty.2
    iempintro
  ihave ⟨#Hnet, #Hctx⟩ := kvsimple_pkg_deps $$ Hpkg
  ihave #Hcg := connGlobals_of_net $$ Hnet
  ihave #Hcc := context.isClosedchanInit_of_init $$ Hctx
  ihave Hcg' := connGlobals_of_net $$ Hnet
  unfold raft_kvcheck.connGlobals
  icases Hcg' with ⟨%eof, %ed, %et, #Heof, #Hed, -⟩
  wp_pures
  wp_bind (deploymentLit d)
  iapply wp_deploymentLit d
  iintro %v #Hsl %Hv
  wp_apply (kvsimpleLink.raft_kvsimple.wp_Replica γ vs d.dir v d.replicas (W64 (i : Int)) eof ed)
    $$ [Hres]
  · iframe Heof Hed Hcc Hsl
    rw [Hv.1, Hv.2]
    iintro %h
    ihave ⟨Hproto, HS⟩ := Hres $$ %h
    iframe Hproto
    iintro %M %hM
    iapply HS $$ Hcg Hcc %M %hM
  ipureintro; rfl

/-- **The checker's program** (`stable`'s): kvsimple's initialization, then `Check(d)`. -/
theorem kvsimpleCheck_wp
    (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (γ : KdNames) (d : Deployment) :
    ⊢ (⌜wellFormed d.replicas d.voters d.dir = true⌝ -∗
        rkvInv (GF := GF) γ ∗ rkvVal γ raft_kvreconf.kvEmpty ∗ ghostVar γ.r.opn (1 : Qp).half (W64 0) ∗
        raft_kvcheck.addrsProto (kvFacts γ (fun _ => True)) d.replicas) -∗
      ownGoState ∅ -∗
      WP (github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.initialize' #() ;;
          (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Check) (deploymentLit d))
        @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hres Hgs
  wp_apply (github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.wp_initialize' hfips _
      github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.getIsPkgInit_wf) $$ [Hgs]
    as ⟨-, #Hpkg⟩
  · rw [ownInitializing_unseal]
    unfold ownInitializingDef
    iexists ∅
    iframe Hgs
    iintro !>
    iapply BigSepM.bigSepM_empty.2
    iempintro
  ihave ⟨#Hnet, -⟩ := kvsimple_pkg_deps $$ Hpkg
  ihave #Hcg := connGlobals_of_net $$ Hnet
  wp_pures
  wp_bind (deploymentLit d)
  iapply wp_deploymentLit d
  iintro %v #Hsl %Hv
  wp_apply (kvsimpleLink.raft_kvsimple.wp_Check γ (fun _ => True) v d.replicas (fun _ => trivial))
    $$ [Hres]
  · iframe Hsl Hcg
    rw [Hv.1, Hv.2]
    iexact Hres
  ipureintro; rfl

/-- `Replica`'s raft options pass kvraft's checks, at a well-formed deployment. -/
theorem simpleOpts_ok (d : Deployment) (hwf : wellFormed d.replicas d.voters d.dir = true) :
    kvOptsOk (simpleOpts d.voters) := by
  unfold wellFormed validAddrs at hwf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  obtain ⟨⟨-, -, h32, h1, hv⟩, -⟩ := hwf
  unfold kvOptsOk simpleOpts
  dsimp only
  refine ⟨by word, by word, by decide, by decide, Or.inl (by decide)⟩

/-- **Replica `i + 1`'s generation** (kvraft's `kvRep_gen`, with kvsimple's program): the boot
(`kvGen_boot`), then the program's WP (`kvsimpleReplica_wp`) and the crash obligation
(`kvGen_crash`). -/
theorem kvsimpleRep_gen
    (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (γ : KdNames) (d : Deployment) (i : Nat) (f : DurFs.DFile) (R : Fs.Roots)
    (hwf : wellFormed d.replicas d.voters d.dir = true) (hi : i < d.replicas.length)
    (hR : Fs.RootsOk R) (hr : (f.d, f.J) ∈ R) (hd : f.d = d.dir) (hf : f.Ok)
    (hname : f.name = kdFileName d.dir (W64 ((i : Int) + 1)))
    (hid : 1 ≤ uint.nat (W64 ((i : Int) + 1)) ∧ uint.nat (W64 ((i : Int) + 1)) ≤ γ.max)
    (hγ : γ.r.cluster.dup = true ∧ γ.r.cluster.bootLen = 0 ∧ Cluster.trace γ.r.cluster = none ∧
      γ.r.cluster.snapLoc = (fun _ => none) ∧ γ.r.cluster.maxData = none ∧ γ.max < 2 ^ 32) :
    ⊢ kdStorInv (GF := GF) -∗ kdCluster γ (bootVoters (uint.nat d.voters)) -∗
      readyFits γ.r.cluster kdRaftN -∗
      □ (∀ a, ⌜d.replicas[i]? = some a⌝ -∗
        addrProto a (kvP (kvFacts γ (fun _ => True)) (W64 ((i : Int) + 1)))
          (kvQ (kvFacts γ (fun _ => True)) (W64 ((i : Int) + 1)))) -∗
      □ (∀ M, ⌜addrMapOk d.replicas M⌝ -∗ kvPeerAddrs γ (W64 ((i : Int) + 1)) M) -∗
      kvGen γ (W64 ((i : Int) + 1)) f R -∗ ownGoState ∅ ={⊤}=∗
      (WP (github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.initialize' #() ;;
          (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Replica) (deploymentLit d)
            #(W64 (i : Int))) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} ∗
        ∀ (L' : GooseLocalGS GF) (V' : Fs.Hist), £ 1 -∗
          crashed (hC := hG.goose_localGS.goose_crashGS) -∗ Fs.osInv (L := L') -∗
          Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := hG.goose_localGS))
            (Fs.gooseOsGS (L := L')) [] false V' ={⊤}=∗
          kvGen (hG := ⟨hG.goose_globalGS, L'⟩) γ (W64 ((i : Int) + 1)) f R) := by
  have hlen : d.replicas.length < 2 ^ 32 := by
    have h := hwf
    unfold wellFormed validAddrs at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2.2.1
  have hii : uint.nat (W64 (i : Int)) = i := by
    simp only [uint.nat, BitVec.toNat_ofInt]; omega
  have hid' : (W64 (i : Int) + W64 1 : w64) = W64 ((i : Int) + 1) := by
    word
  iintro #Hsi #Hcl #Hrf #Hpr #Hpeer Hg Hgs
  imod kvGen_boot γ (bootVoters (uint.nat d.voters)) d.dir (W64 ((i : Int) + 1)) f R hR hr hd hf hname
    hid $$ Hcl Hg with ⟨%fl, ⟨%hfl1, %hfl2⟩, Hst, Hk⟩
  imodintro
  isplitl [Hgs Hst]
  · iapply kvsimpleReplica_wp hfips γ (bootVoters (uint.nat d.voters)) d i $$ Hgs
    iintro %-
    rw [hii, hid']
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
    ipureintro; exact ⟨simpleOpts_ok d hwf, rfl⟩
  · iintro %L' %V' Hlc #Hcr #Hos' Hrest
    imod kvGen_crash γ (bootVoters (uint.nat d.voters)) (W64 ((i : Int) + 1)) fl L' V'
      $$ Hcl Hk Hlc Hcr Hrest Hos' with ⟨Hg', -, -⟩
    rw [hfl1, hfl2]
    imodintro
    unfold kvGen
    iexists V'
    iexact Hg'

end progs

/-! ## The machines -/

section gen
attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExtsInterp kvraftExtsCrashInterp
  kvraftExts_hasNet kvraftExts_hasFs GooseGlobalGS.gooseInvGS kvraftExts_hasClock
variable [go_gctx : GoGlobalContext] {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF]
variable [π : Net.NetProtoGS]
variable [lctx : GoLocalContext] [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Assumptions]
variable [NaInvG GF]

/-- **Every generation of replica `i + 1`** (`CrashBootWp`), at a well-formed deployment: the Go
context substituted, a fresh storage registry, then `kvsimpleRep_gen`; after a crash, the next
generation's `kvPc`. -/
theorem kvsimplePc_crashBoot
    (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (γ : KdNames) (d : Deployment) (i : Nat) (hi : i < d.replicas.length)
    (hwf : wellFormed d.replicas d.voters d.dir = true)
    (hγ : γ.max = d.replicas.length ∧ γ.r.cluster.dup = true ∧ γ.r.cluster.bootLen = 0 ∧
      Cluster.trace γ.r.cluster = none ∧ γ.r.cluster.snapLoc = (fun _ => none) ∧
      γ.r.cluster.maxData = none) :
    CrashBootWp (GF := GF)
      (github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.initialize' #() ;;
        (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Replica) (deploymentLit d)
          #(W64 (i : Int)))
      (kvPc γ (bootVoters (uint.nat d.voters)) d.replicas d.dir (W64 ((i : Int) + 1))) := by
  intro L hL
  subst hL
  try dsimp only
  letI hG : HeapGS .hasLC GF := ⟨G, L⟩
  have hwf' := hwf
  unfold wellFormed validAddrs at hwf'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf'
  obtain ⟨⟨hok, -, hlen, -, -⟩, hdir⟩ := hwf'
  obtain ⟨hid1, hid2, hid32, hget⟩ := replica_id d.replicas i hi hlen
  unfold kvPc
  try dsimp only
  iintro ⟨#Hgl, ⟨%J, %R, ⟨%hJ, %hR⟩, Hg⟩, Hgs⟩ -
  imod kdStor_alloc (GF := GF) ⊤ with ⟨%k, #Hsi⟩
  letI : KdStor GF := k
  have Hrep := kvsimpleRep_gen (GF := GF) hfips γ d i (kvDFile d.dir J (W64 ((i : Int) + 1))) R hwf hi
    hR hJ rfl (kvDFile_ok d.dir J _ (hR.2.2 _ hJ).1 hdir hid32) (kvDFile_name d.dir J _)
    ⟨hid1, by rw [hγ.1]; exact hid2⟩
    ⟨hγ.2.1, hγ.2.2.1, hγ.2.2.2.1, hγ.2.2.2.2.1, hγ.2.2.2.2.2, by rw [hγ.1]; exact hlen⟩
  unfold kvGlobals
  icases Hgl with ⟨#Hc, #Hp, #Ha, #Hsn, #Hinv, #Hrf, #Haddrs⟩
  ihave #Hkc := kvraft_kdCluster γ (bootVoters (uint.nat d.voters)) $$ Hc Hp Ha Hsn Hinv
    %(hγ.2.2.2.1)
  imod Hrep $$ Hsi Hkc Hrf [] [] Hg Hgs with ⟨Hwp, Hcr⟩
  · imodintro
    iintro %a %ha
    ihave H := BigSepL.bigSepL_lookup (Φ := fun i a => Net.addrProto a
      (kvP (kvFactsG γ (fun _ => True)) (W64 ((i : Int) + 1)))
      (kvQG (kvFactsG γ (fun _ => True)) (W64 ((i : Int) + 1)))) ha $$ Haddrs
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

/-- **Every generation of a replica of a deployment that is not well formed** (`CrashBootWp`): its
program returns at once; after a crash, the next generation's empty package state. -/
theorem kvsimplePc_skip_crashBoot
    (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (γ : KdNames) (d : Deployment) (i : Nat) (hwf : ¬ wellFormed d.replicas d.voters d.dir = true) :
    CrashBootWp (GF := GF)
      (github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.initialize' #() ;;
        (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Replica) (deploymentLit d)
          #(W64 (i : Int)))
      kvPcSkip := by
  intro L hL
  subst hL
  try dsimp only
  letI hG : HeapGS .hasLC GF := ⟨G, L⟩
  letI : KdStor GF := ⟨0⟩
  unfold kvPcSkip
  iintro Hgs -
  imodintro
  isplitl [Hgs]
  · iapply kvsimpleReplica_wp (GF := GF) hfips γ [] d i $$ Hgs
    iintro %h
    iexfalso
    ipureintro
    exact hwf h.1
  · iintro %L' %V' - - - Hgs' -
    imodintro
    iexact Hgs'

/-- **The checker** (`StableBootWp`), at a well-formed deployment. -/
theorem kvsimpleClient_stable
    (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (γ : KdNames) (d : Deployment) (σc : state)
    (hwf : wellFormed d.replicas d.voters d.dir = true) :
    StableBootWp (GF := GF)
      (github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.initialize' #() ;;
        (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Check) (deploymentLit d))
      σc (kvClient γ d.replicas) := by
  intro L hL
  subst hL
  try dsimp only
  letI hG : HeapGS .hasLC GF := ⟨G, L⟩
  have hwf' := hwf
  unfold wellFormed validAddrs at hwf'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf'
  obtain ⟨⟨hok, -⟩, -⟩ := hwf'
  letI : KdStor GF := ⟨0⟩
  have H := kvsimpleCheck_wp (GF := GF) hfips γ d
  unfold kvClient
  iintro ⟨#Hinv, Hval, Hopn, -, #Haddrs⟩ - Hgs -
  imodintro
  iapply H $$ [Hval Hopn] Hgs
  iintro %-
  iframe Hinv Hval Hopn
  iapply kvraft_addrsProto γ _ _ hok; iexact Haddrs

/-- **The checker, at a deployment that is not well formed** (`StableBootWp`): `Check` returns at
once. -/
theorem kvsimpleClient_skip
    (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (γ : KdNames) (d : Deployment) (σc : state)
    (hwf : ¬ wellFormed d.replicas d.voters d.dir = true) :
    StableBootWp (GF := GF)
      (github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.initialize' #() ;;
        (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Check) (deploymentLit d))
      σc iprop(True) := by
  intro L hL
  subst hL
  try dsimp only
  letI hG : HeapGS .hasLC GF := ⟨G, L⟩
  letI : KdStor GF := ⟨0⟩
  have H := kvsimpleCheck_wp (GF := GF) hfips γ d
  iintro - - Hgs -
  imodintro
  iapply H $$ [] Hgs
  iintro %h
  iexfalso
  ipureintro
  exact hwf h

end gen

section machines
attribute [local instance] kvraftExts

/-- Crashing machine `i`'s program and state. -/
theorem crashing_get [GoGlobalContext] [GoSemanticsFunctions] (d : Deployment) (σ : Nat → state)
    (i : Nat) (m : Expr × state) (hm : (crashing d σ)[i]? = some m) :
    i < d.replicas.length ∧
      m = (github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.initialize' #() ;;
        (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Replica) (deploymentLit d)
          #(W64 (i : Int)), σ i) ∧ m ∈ crashing d σ := by
  have hmem := List.mem_of_getElem? hm
  unfold crashing at hm
  rw [List.getElem?_map] at hm
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hm
  have hj' := List.getElem?_eq_some_iff.1 hj
  obtain ⟨hjl, hje⟩ := hj'
  simp only [List.length_range] at hjl
  rw [List.getElem_range] at hje
  subst hje
  exact ⟨hjl, rfl, hmem⟩

theorem crashing_length [GoGlobalContext] [GoSemanticsFunctions] (d : Deployment) (σ : Nat → state) :
    (crashing d σ).length = d.replicas.length := by
  simp [crashing]

end machines

end raft_kvsimple

namespace kvsimple_top

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Iris.Std Robustness NetFs Net go_etcd_io.raft.v3
open kvraft raft_kvsimple
open raft_kvreconf (bootVoters)
open kvsimple_dist

attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExtsInterp kvraftExtsCrashInterp
  kvraftExts_hasNet kvraftExts_hasFs GooseGlobalGS.gooseInvGS kvraftExts_hasClock

/-- **kvsimple is robust** (`kvsimple_robust.spec`; see the file header). -/
theorem kvsimple_robust :
    github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.kvsimple_robust.spec := by
  intro gctx lctx sem package_sem d σ g hrep hfips hfresh hig hil
  by_cases hwf : wellFormed d.replicas d.voters d.dir = true
  case neg =>
    -- not well formed: every program returns at once
    refine Net.robust_of_netFsBoot_addrs (GF := kvraftGF) [] _ _ g _ _ List.nodup_nil
      (fun _ h => by cases h) ?_ hfresh hig hil
    intro G hrb
    iintro -
    imod Net.netProto_alloc (GF := kvraftGF) ⊤ with ⟨%π, -⟩
    letI : Net.NetProtoGS := π
    -- (a store, only to name the specs' facts)
    imod kvraft_store_alloc (GF := kvraftGF) ⊤ 1 1 (Nat.le_refl _) (Nat.le_refl _) (by decide)
      (by unfold kvsimpleStepBound at hrb; omega) with ⟨%γ, -⟩
    imodintro
    iexists (fun _ => kvPcSkip (GF := kvraftGF))
    iexists (fun _ => iprop(True))
    isplitr
    · ipureintro
      intro i m hm'
      obtain ⟨-, rfl, -⟩ := crashing_get d σ i m hm'
      exact kvsimplePc_skip_crashBoot hfips γ d i hwf
    isplitr
    · ipureintro
      intro j m hm'
      match j, hm' with
      | 0, hm' =>
        cases hm'
        exact kvsimpleClient_skip hfips γ d (σ d.replicas.length) hwf
    isplitl
    · iapply bigSepL_of_forall
      intro k m
      iintro %L %_ - Hgs
      imodintro
      unfold kvPcSkip
      iexact Hgs
    · unfold stable
      iapply BigSepL.bigSepL_cons.2
      isplitl
      · itrivial
      · iapply BigSepL.bigSepL_nil.2
        iempintro
  -- well formed
  have hwf' := hwf
  unfold wellFormed validAddrs at hwf'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf'
  obtain ⟨⟨hok, hnd, hn, hv1, hvn⟩, hdir⟩ := hwf'
  refine Net.robust_of_netFsBoot_addrs (GF := kvraftGF) d.replicas _ _ g _ _ hnd hok ?_
    hfresh hig hil
  intro G hrb
  iintro Hs
  imod Net.netProto_alloc (GF := kvraftGF) ⊤ with ⟨%π, #Hreg⟩
  letI : Net.NetProtoGS := π
  imod kvraft_store_alloc (GF := kvraftGF) ⊤ d.replicas.length (uint.nat d.voters) hv1 hvn
    hn (by unfold kvsimpleStepBound at hrb; omega)
    with ⟨%γ, %hγ, #Hc, #Hp, #Ha, #Hsn, #Hinv, #Hrf, Hnodes, Hval, Hopn, Hrseq⟩
  imod kvraft_addrs_alloc (GF := kvraftGF) (F := kvFactsG γ (fun _ => True)) ⊤ d.replicas
    $$ Hreg Hs with #Haddrs
  ihave #Hgl : kvGlobals γ (bootVoters (uint.nat d.voters)) d.replicas $$ []
  · unfold kvGlobals
    iframe Hc Hp Ha Hsn Hinv Hrf Haddrs
  imodintro
  iexists (fun i L => kvPc γ (bootVoters (uint.nat d.voters)) d.replicas d.dir
    (W64 ((i : Int) + 1)) L)
  iexists (fun _ => kvClient γ d.replicas)
  isplitr
  · ipureintro
    intro i m hm'
    obtain ⟨hi, rfl, -⟩ := crashing_get d σ i m hm'
    exact kvsimplePc_crashBoot hfips γ d i hi hwf hγ
  isplitr
  · ipureintro
    intro j m hm'
    match j, hm' with
    | 0, hm' =>
      cases hm'
      exact kvsimpleClient_stable hfips γ d (σ d.replicas.length) hwf
  isplitl [Hnodes]
  · ihave Hn := bootVoters_bigSepL_le (fun id => iprop(raftState γ.r.cluster id RaftState.init ∗
      nodeVacant γ.r.cluster id)) _ (crashing d σ)
      (by rw [crashing_length]; exact Nat.le_refl _) $$ Hnodes
    iapply BigSepL.bigSepL_impl $$ Hn
    imodintro
    iintro %k %m %hk H %L %hL Hfs Hgs
    obtain ⟨hk', rfl, hmem⟩ := crashing_get d σ k m hk
    obtain ⟨hroot, hempty⟩ := hrep k hk'
    have hfs : Fs.FsInit (kvsimple_dist.fsOf (σ k)) := (hil _ (List.mem_append_left _ hmem)).2.1
    iapply kvPc_first γ _ _ d.dir _ (kvsimple_dist.fsOf (σ k)) hfs hroot hempty hdir
      (replica_id _ k hk' hn).2.2.1 L hL $$ [H] Hfs Hgs
    iframe Hgl H
  · unfold stable
    iapply BigSepL.bigSepL_cons.2
    dsimp only
    isplitl [Hval Hopn Hrseq]
    · unfold kvClient
      iframe Hinv Hval Hopn Haddrs Hrseq
    · iapply BigSepL.bigSepL_nil.2
      iempintro

#print axioms kvsimple_robust

end kvsimple_top
end EtcdGrove
end Perennial
