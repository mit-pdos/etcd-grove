/-
Server machine `i` (`quepaxanet.go`'s `Server`, `runReplica`) on the well-formed deployment: it returns if
a proxy variable is set in its environment (`proxyEnvSet`; #102, 2026-12-25);
`WellFormed(d)` (true) and the index check, then it waits for the configuration (`awaitConf` at
its configuration address, the first configuration on a bag channel: `confIs γ c`, `c.n = nS`)
and runs replica `i + 1` (`raxos.New` of `config(d)`'s `InstanceConfig`, `NetworkInit`,
`StartProposers`, `Run`, from `replicaRes γ c (i + 1)`, which its share `serverRes γ (i + 1)` and
`confIs γ c` give); it then sleeps forever. The callees' specs are parameters (the replica's:
`Replica/Results`; the library's: `net`, `io`); the linking module supplies the proofs.
-/
module

public import QuePaxa.Proof.raxos.examples.quepaxanet.Await
public import QuePaxa.Proof.raxos.examples.quepaxanet.NewClient
public import QuePaxa.Proof.raxos.examples.quepaxanet.config
public import QuePaxa.Proof.raxos.Replica
public import QuePaxa.Spec.raxos.examples.quepaxanet.WellFormed
public import QuePaxa.Spec.raxos.examples.quepaxanet.proxyEnvSet

@[expose] public section

variable [Perennial.raxos.QpCfg]

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace raxos.examples.quepaxanet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote
open raxos raxos.pure

section server
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : raxos.examples.quepaxanet.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]
variable [net.Assumptions] [go.BasicIntoValInj]
variable [_root_.Perennial.io.Assumptions] [strings.Assumptions]

attribute [local instance] HeapGS.goose_globalGS

local notation "kpkg" => pkg_id.raxos.examples.quepaxanet

set_option goose.wp.extras true

/-- The replica's share from the server's and the configuration's. -/
theorem replicaRes_of (γ : QNames) (c : QConf) (k : Nat) (hc : c.ok) (hk : 1 ≤ k ∧ k ≤ c.n) :
    serverRes (GF := GF) γ k ∗ confIs γ c ⊢ replicaRes γ c k := by
  unfold serverRes sharedRes
  iintro ⟨⟨Htok, Hrec, Hfr, #Hsh⟩, #Hconf⟩
  icases Hsh with ⟨#Hc, #Hs, #Hn, #Hb, #Hsp⟩
  unfold replicaRes
  isplitr
  · ipureintro; exact ⟨hc, hk⟩
  iframe
  iframe Hconf Hc Hs Hn Hb Hsp

/-- **`Server(d, i)`** on the well-formed deployment, `i < nS`: it returns if a proxy variable is set; otherwise the
configuration, then replica `i + 1`, whose dials of the recorders use no proxy. -/
theorem Server.wp_proof [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
    (wp_proxyEnvSet : proxyEnvSet.spec (GF := GF) (hG := hG))
    (wp_WellFormed : raxos.examples.quepaxanet.WellFormed.spec (GF := GF) (hG := hG))
    (wp_New : raxos.New.spec (GF := GF) (hG := hG))
    (wp_NI : raxos.Server.NetworkInit.spec (GF := GF) (hG := hG))
    (wp_SP : raxos.Server.StartProposers.spec (GF := GF) (hG := hG))
    (wp_Run : raxos.Server.Run.spec (GF := GF) (hG := hG))
    (wp_Listen : net.Listen.spec (GF := GF) (hG := hG))
    (wp_Accept : net.Listener.Accept.spec (GF := GF) (hG := hG))
    (wp_Read : net.Conn.Read.spec (GF := GF) (hG := hG))
    (wp_Write : net.Conn.Write.spec (GF := GF) (hG := hG))
    (wp_Close : net.Conn.Close.spec (GF := GF) (hG := hG))
    (wp_ReadFull : raxos.ioLt.ReadFull.spec (GF := GF) (hG := hG)) :
    Server.spec (GF := GF) (hG := hG) := by
  intro γ v i hi
  have hns := nS_le
  have hnS32 : nS < 2 ^ 32 := by omega
  obtain ⟨k, hkn⟩ : ∃ k : Nat, uint.nat i = k := ⟨_, rfl⟩
  have hiw : i = W64 (k : Int) := by subst hkn; word
  subst hiw
  rw [hkn] at hi ⊢
  have hk1 : 1 ≤ k + 1 ∧ k + 1 ≤ nS := ⟨Nat.succ_pos k, hi⟩
  obtain ⟨mm, hmm, -, -, hmmF⟩ := server_get hk1
  rw [Nat.add_sub_cancel] at hmm
  wp_start as ⟨#Hd, Hres⟩
  ihave %Hlen := quepaxa_dist.deployRepr_lens v QpCfg.cfgD $$ Hd
  have hnsv : v.Servers'.len = W64 (nS : Int) := len_eq_w64 nS _ Hlen.1 Hlen.2.1 hnS32
  obtain ⟨hk0, hkl, hk2⟩ := slice_idx k nS _ Hlen.1 Hlen.2.1 hi hnS32
  wp_auto
  -- `proxyEnvSet()`: return if a proxy variable is set
  ihave #Ptl : isPkgInit (PROP := IProp GF) pkg_id.internal.testlog $$ []
  · iPkgInit
  wp_apply wp_proxyEnvSet $$ [$Ptl] as %bp Hnp
  cases bp
  rotate_left
  · (try wp_auto)
    iapply HΦ; itrivial
  try simp only [Bool.false_eq_true, ↓reduceIte]
  icases Hnp with #Hnp
  (try wp_auto)
  wp_apply wp_WellFormed v QpCfg.cfgD $$ []
  · iframe #
  rw [decide_eq_true QpCfg.cfgWF]
  wp_auto
  rw [hnsv]
  have hnle : ¬ uint.Z (W64 (nS : Int)) ≤ uint.Z (W64 (k : Int)) := by
    have := hi; word
  wp_if_destruct
  · exact absurd (by first | exact Hif | exact of_decide_eq_true (go.IntoValInj.intoVal_inj (V := Bool) Hif)) hnle
  try wp_auto
  simp only [hk0, hkl, _root_.and_self, ↓reduceIte]
  ihave #Hd2 := Hd
  iunfold quepaxa_dist.deployRepr at Hd2
  icases Hd2 with ⟨#Hsv, #Hcv⟩
  wp_apply (wp_load_slice_index v.Servers' (sint.Z (W64 (k : Int)))
    (QpCfg.cfgD.servers.map quepaxa_dist.ServerAddrs.val) DFrac.discard mm.val hk0) $$ [] as -
  · iframe #; ipureintro
    rw [hk2, List.getElem?_map, hmm]; rfl
  try wp_auto
  wp_apply (wp_make_bag1 (confP γ)) as %ch ⟨%γc, #Hch⟩
  try wp_auto
  rw [hnsv]
  unfold serverRes
  icases Hres with ⟨Htok, Hrec, Hfr, #Hsh⟩
  ihave #Hpr := confProto_of_shared γ (k + 1) hk1 $$ Hsh
  wp_apply wp_fork $$ []
  · rw [← hmmF]
    wp_apply awaitConf.wp_proofOf wp_Listen wp_Accept wp_Read wp_Write wp_Close wp_ReadFull γ _ ch γc
      $$ [$Hpkg $Hpr $Hch]
    itrivial
  wp_apply (wp_bag_receive γc ch (confP γ)) $$ [$Hch] as %cv0 Hv
  unfold confP
  icases Hv with ⟨%c, ⟨%Hv, %hc⟩, #Hconf⟩
  subst Hv
  try wp_auto
  wp_func_call
  wp_call
  wp_auto
  wp_apply registerProto.wp_proof
  wp_apply config.wp_proof v QpCfg.cfgD (fun a ha => QpCfg.cfgWF.ok a ha) $$ [] as %cfg ⟨%cv, #Hcfg, #Hcv⟩
  · iframe #
  have hkw : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
    rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
  rw [hkw]
  rw [show (LogPath : val) = #(go!"/tmp/quepaxa-net/") from rfl]
  have hcn : k + 1 ≤ c.n := by rw [hc.n_eq]; exact hi
  ihave Hrr := replicaRes_of γ c (k + 1) hc ⟨Nat.succ_pos k, hcn⟩ $$ [Htok Hrec Hfr]
  · unfold serverRes; iframe Htok Hrec Hfr Hsh Hconf
  have hNew := wp_New γ c (k + 1) cfg cv go!"/tmp/quepaxa-net/"
  simp only [callV, List.foldl_cons, List.foldl_nil] at hNew
  ihave #Hcv2 : cfgVal (GF := GF) cv $$ []
  · unfold cfgVal
    iunfold quepaxa_dist.cfgValD at Hcv
    iexact Hcv
  wp_apply hNew $$ [$Hcfg $Hcv2 $Hrr] as %srv Hsrv
  ihave #Hsrc : isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src $$ []
  · iPkgInit
  wp_apply wp_NI γ c (k + 1) srv $$ [$Hsrc $Hsrv] as Hsrv
  wp_apply wp_SP γ c (k + 1) srv $$ [$Hsrc $Hsrv $Hnp] as Hsrv
  wp_apply wp_Run γ c (k + 1) srv $$ [$Hsrc $Hsrv]
  try wp_auto
  ihave HT : (True : IProp GF) $$ []
  · itrivial
  wp_for HT
  (try rw [if_pos (by simp)])
  (try wp_auto)
  wp_apply time.wp_Sleep
  wp_for_post
  iframe

end server

end raxos.examples.quepaxanet
end Perennial
