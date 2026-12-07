/- Lean-first (no Rocq counterpart).

quepaxa's top-level result (`QuePaxa/Spec/raxos/examples/quepaxanet/TopLevelRobustness.lean`), proved
over every deployment `d`, as rabia's and vr's:

* a well-formed `d` (`d.WF`, made the class `QpCfg`): the bridge from the deployment's start with the
  wildcard listeners and the thread bound (`robust_of_distProtoLisIT` over `NetFs.kvraftExts`, #80: the machines read their environment, the Linux
  file extension's, at the listed addresses `listedAddrs`, every address
  of `d` but the proxies' and the recorders', distinct and valid, and the wildcards `wildLis`, the
  proxies' and recorders' `"0.0.0.0:<port>"`, pairwise disjoint and taking no listed address: all from
  `d.WF`, `Start.lean`; the network's initial state from `Robust`'s own premises), quepaxa's start
  (`qp_start`: the shares, remote's map of operations and pending library, the serve addresses'
  protocols), and each machine's program from its share (`ProgsLinked.lean`: `quepaxanet`'s first-run
  boot, the deployment's literal, the entry point's spec over the links, `Link.lean`), with the
  library hypotheses (`hyp.*`: protobuf's `MarshalPb`/`UnmarshalPb`, `math/rand.Seed`, `time.UTC`,
  `sort.Ints`, `fmt.Println`, `sync.Map`'s, the gRPC specs) made instances on that machine's heap;
* a malformed one: the same bridge at no address, every machine returning after its check
  (`wp_*Prog_bad`).

The statement's premise on the `fips140` GODEBUG setting (`hfips`) goes to every machine's boot
(`ProgsLinked`), where go-redis's initializer's axiom takes it.
-/
module

public import QuePaxa.Spec.raxos.examples.quepaxanet.TopLevelRobustness
public import QuePaxa.Proof.raxos.proto.client.PbClientBatchCodecOkLinked
public import QuePaxa.Proof.raxos.examples.quepaxanet.Link
public import QuePaxa.Proof.raxos.examples.quepaxanet.ProgsLinked
public import Proof.google_golang_org.protobuf.proto.MarshalPb
public import Proof.google_golang_org.protobuf.proto.UnmarshalPb
public import Proof.math.rand.Seed
public import QuePaxa.Proof.time.Time__UTC
public import QuePaxa.Proof.sort.Ints
public import QuePaxa.Proof.fmt.Println
public import Proof.sync.Map__Load
public import Proof.sync.Map__Store
public import Proof.sync.Map__Delete
public import Net.Statement.DistBridgeLis
public import Net.Statement.DistBridge
public import Net.Statement.DistCrashAdequacy
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.counter.Shared

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Robustness

namespace raxos.examples.quepaxanet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote Perennial.raxos Perennial.raxos.pure

attribute [local instance] NetFs.kvraftExts NetFs.kvraftExtsSemantics NetFs.kvraftExtsInterp
  NetFs.kvraftExts_hasNet NetFs.kvraftExts_hasFs NetFs.kvraftExts_hasReflect NetFs.kvraftExts_hasClock GooseGlobalGS.gooseInvGS

/-- **quepaxa, over every deployment** (see the statement's file). -/
theorem quepaxa_robust : quepaxa_robust.spec := by
  intro gctx lctx sem s0 d σ g hfips Hbinlog hfresh hg hl
  have HI : extsInitGlobal g → (∀ m, m ∈ quepaxa_dist.machines d σ → extsInitLocal m.2 g) →
      extsInitgP g.globalWorld ∧ ∀ m, m ∈ quepaxa_dist.machines d σ → extsInitP m.2.world g.globalWorld :=
    fun hg hl => ⟨extsInitgP_of_init NetFs.kvraftInitCompat hg,
      fun m hm => extsInitP_of_init NetFs.kvraftInitCompat (hl m hm)⟩
  by_cases hD : d.WF
  · letI qcfg : QpCfg := ⟨d, hD⟩
    refine Net.robust_of_distProtoLisIT (GF := NetFs.kvraftGF) listedAddrs wildLis
      (quepaxa_dist.machines d σ) g quepaxaThreads remoteStepBound wildLis_pairwise wildLis_disj HI ?_
      listedAddrs_nodup listedAddrs_ok hfresh hg hl
    intro G π hrb
    iintro #Hreg Hs Hl
    imod qp_start (Gg := G) $$ Hreg Hs Hl
      with ⟨%γ, %ρ, %γp, Ho, #Has, #Hmap, #Hpend, Hlib, Hbud, Hcs, Hss⟩
    imodintro
    iexists qpPs (G := G) (ρ := ρ) γ γp d.clients.length
    isplitr
    · ipureintro
      intro i m hm hG hGG hctx hrb' hT
      have Hb := Hbinlog m (List.mem_of_getElem? hm)
      obtain ⟨G', ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
      dsimp only at hGG hctx
      subst hGG hctx
      letI hG : HeapGS .hasLC NetFs.kvraftGF := ⟨G', ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
      -- the recorders' `grpc.Server.Serve` thread bound, the statement's
      haveI : ThreadBoundLe NetFs.kvraftGF (2 ^ 30) := ⟨by unfold quepaxaThreads at hT; omega⟩
      haveI : hyp.PbSpecs NetFs.kvraftGF :=
        ⟨EtcdGrove.proto.MarshalPb.wp_proof, EtcdGrove.proto.UnmarshalPb.wp_proof,
          _root_.Perennial.pbClientBatchC_codecOk_linked⟩
      haveI : hyp.RandHyp NetFs.kvraftGF := ⟨math.rand.Seed.wp_proof⟩
      haveI : hyp.UtcHyp NetFs.kvraftGF := ⟨hyp.time.Time.UTC.wp_proof⟩
      haveI : hyp.SortHyp NetFs.kvraftGF := ⟨hyp.sort.Ints.wp_proof⟩
      haveI : hyp.PrintlnHyp NetFs.kvraftGF := ⟨hyp.fmt.Println.wp_proof⟩
      haveI : hyp.GrpcSpecs NetFs.kvraftGF := grpcSpecs_linked
      haveI : hyp.MapSpecs NetFs.kvraftGF :=
        ⟨EtcdGrove.sync.Map.Load.wp_proof, EtcdGrove.sync.Map.Store.wp_proof,
          EtcdGrove.sync.Map.Delete.wp_proof⟩
      rcases quepaxa_dist.machines_getElem? d σ i m hm with ⟨rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ |
        ⟨k, hk, rfl, rfl⟩
      · simp only [qpPs, ↓reduceIte]
        iintro HP Hls Hgs -
        icases Net.localStart_fsEnv _ $$ Hls with ⟨%hE, -⟩
        have hbl : Fs.fsEnv (L := hG.goose_localGS) go!"GRPC_BINARY_LOG_FILTER" = go!"" :=
          (congrFun hE _).trans Hb
        imodintro
        iapply (wp_orchProg (ρ := ρ) hfips hbl EtcdGrove.quepaxa.wp_Orch γ γp hrb) $$ HP Hgs
      · simp only [qpPs]
        rw [if_neg (by omega), if_pos (by omega), show 1 + c - 1 = c by omega]
        have hc' : c < nC := hc
        iintro HP Hls Hgs -
        icases Net.localStart_fsEnv _ $$ Hls with ⟨%hE, -⟩
        have hbl : Fs.fsEnv (L := hG.goose_localGS) go!"GRPC_BINARY_LOG_FILTER" = go!"" :=
          (congrFun hE _).trans Hb
        imodintro
        iapply (wp_clientProg (ρ := ρ) hfips hbl EtcdGrove.quepaxa.wp_Client γ c hc') $$ HP Hgs
      · simp only [qpPs]
        rw [if_neg (by omega), if_neg (by omega),
          show 1 + d.clients.length + k - 1 - d.clients.length = k by omega]
        have hk' : k < nS := hk
        iintro HP Hls Hgs -
        icases Net.localStart_fsEnv _ $$ Hls with ⟨%hE, -⟩
        have hbl : Fs.fsEnv (L := hG.goose_localGS) go!"GRPC_BINARY_LOG_FILTER" = go!"" :=
          (congrFun hE _).trans Hb
        imodintro
        iapply (wp_serverProg hfips hbl EtcdGrove.quepaxa.wp_Server γ k hk') $$ HP Hgs
    · iapply qpPs_split (G := G) (ρ := ρ) γ γp σ
      isplitl [Ho Hlib Hbud]
      · iunfold orchShare
        iframe Ho Hlib Hbud
        iframe #
      isplitr [Hcs Hss]
      · iunfold clientPers
        iframe #
      iframe Hcs
      unfold serverShare
      iexact Hss
  · refine Net.robust_of_distProtoLisIT (GF := NetFs.kvraftGF) [] [] (quepaxa_dist.machines d σ) g
      quepaxaThreads remoteStepBound List.Pairwise.nil (fun a ha => by cases ha) HI ?_
      List.nodup_nil (by simp) hfresh hg hl
    intro G π hrb
    iintro - - -
    imodintro
    iexists fun _ => (iprop(True) : IProp NetFs.kvraftGF)
    isplitr
    · ipureintro
      intro i m hm hG hGG hctx hrb' hT
      have Hb := Hbinlog m (List.mem_of_getElem? hm)
      obtain ⟨G', ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
      dsimp only at hGG hctx
      subst hGG hctx
      letI hG : HeapGS .hasLC NetFs.kvraftGF := ⟨G', ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
      rcases quepaxa_dist.machines_getElem? d σ i m hm with ⟨rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ |
        ⟨k, hk, rfl, rfl⟩
      · iintro - Hls Hgs -
        icases Net.localStart_fsEnv _ $$ Hls with ⟨%hE, -⟩
        have hbl : Fs.fsEnv (L := hG.goose_localGS) go!"GRPC_BINARY_LOG_FILTER" = go!"" :=
          (congrFun hE _).trans Hb
        imodintro
        iapply (wp_orchProg_bad hfips hbl EtcdGrove.quepaxa.wp_Orch_bad d hD) $$ Hgs
      · iintro - Hls Hgs -
        icases Net.localStart_fsEnv _ $$ Hls with ⟨%hE, -⟩
        have hbl : Fs.fsEnv (L := hG.goose_localGS) go!"GRPC_BINARY_LOG_FILTER" = go!"" :=
          (congrFun hE _).trans Hb
        imodintro
        iapply (wp_clientProg_bad hfips hbl EtcdGrove.quepaxa.wp_Client_bad d hD c) $$ Hgs
      · iintro - Hls Hgs -
        icases Net.localStart_fsEnv _ $$ Hls with ⟨%hE, -⟩
        have hbl : Fs.fsEnv (L := hG.goose_localGS) go!"GRPC_BINARY_LOG_FILTER" = go!"" :=
          (congrFun hE _).trans Hb
        imodintro
        iapply (wp_serverProg_bad hfips hbl EtcdGrove.quepaxa.wp_Server_bad d hD k) $$ Hgs
    · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp NetFs.kvraftGF)) (fun _ _ _ => BI.true_intro))
      iempintro

#print axioms quepaxa_robust

end raxos.examples.quepaxanet
end Perennial
