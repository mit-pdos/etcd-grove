/-
**A deployment member's peer handler, linked** (2026-12-25; Lean-first, no Rocq counterpart): `embed.NewPeerHandler.law`, what `embed.Etcd.servePeers`
takes of the server, for the member of the crash theorems: `etcdhttp.NewPeerHandler` at its raft network (`NewPeerHandler_dist.wp_proof`), its peer hashKV
route's answers the cluster's (`hkvAnsSrc_member`), as `ThmA.lean` has them. Linking tier.
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.MemberServed
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewPeerHandlerDistLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.HashKVMemberSrc
public import Proof.go_etcd_io.etcd.server.v3.embed.PeerParts

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [main_sem : go_etcd_io.etcd.server.v3.etcdmain.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

variable [π : NetProtoGS] (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- The HTTP network of the deployment's peers, at the generation `L` of the member's machine. -/
abbrev Stage1.peerHttp (L : GooseLocalGS etcdDistGF) : http.HttpNet etcdDistGF :=
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  raftHttpNet (netRh (memberNet (hG := hG) c.net (dirD d) c.γ c.γk))

/-- **`etcdhttp.NewPeerHandler` at member `i`, started** (see the file header). `hla`: a member may answer the peers' `/leases/internal`, from the
cluster's facts (`etcdstart.clusterFacts_lans`). -/
theorem Stage1.newPeerHandler_linked (Hd : d.WellFormed) (m : Member) (hm : d.members[i]? = some m) (hla : c.γ.lans = true) {lm : lease.Mode} (au : Bool)
    (hs : Robust.MemberDiskI.StartOk c d bl au lm) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    (withRaft : Bool) (df : Option (Loc → apply.AEnv etcdDistGF → IProp etcdDistGF)) (pub wt : Bool)
    (L : GooseLocalGS etcdDistGF) (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads) (high : List EntryModel) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    embed.NewPeerHandler.law (GF := etcdDistGF) (hG := hG) (Stage1.peerHttp c d L) m.peer
      (Robust.memberStartedRow c d i lm au withRaft df pub wt L high) (Robust.memberServedRow c d i lm au withRaft df pub wt L high) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by rw [show threadBound etcdDistGF = _ from ht]; unfold etcdThreads; omega⟩
  have HLv : srvLevels (GF := etcdDistGF) := by
    unfold srvLevels; rw [show threadBound etcdDistGF = _ from ht]; unfold etcdThreads srvLevelK srvRevokeK; omega
  have Hdir : go!"http://" ++ m.peer ∈ dirD d (memberIdD d i) := by
    rw [show memberIdD d i = memberId (go!"http://" ++ m.peer) d.token from ids_getD d i m hm, dirD_self d Hd.idsNodup.1 i m hm]; simp
  have hcc : apply.chainCompacts c.γk.ch0 = true := by
    rw [show c.γk.ch0 = apply.alarmChain true false false from hs.1.2.2.2.2.2.1]; rfl
  intro lg srv
  iintro %Φ ⟨#Hpkg, #Hlg, HU⟩ HΦ
  iunfold Robust.memberStartedRow at HU
  icases HU with ⟨%lg', %ρ, %E₀, %γl, %hc, #Hzl, Hup, Hrd, %τ, #Hnm, Hsl⟩
  icases server.memberUpAt_reqRd au true srv ρ E₀ lg' _ (memberIdD d i) lm γl high df pub wt $$ Hup with ⟨Hup, Hrl, %on, %E, %ρr, %hρ, #Hreq, #Hpso⟩
  ihave #Hsrc := hkvAnsSrc_member (mvcc.api.mvccApi_persistent_law_holds) ⟨c.γ, [], W64 0⟩ c.γk srv E ρr (by rw [hρ]; exact hc.2) hcc $$ Hpso
  iapply (NewPeerHandler_dist.wp_proof HLv lg srv (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) (memberIdD d i) τ on E ρr m.peer (dirD_ok Hd).2.1 Hdir hla Hmux
    (CorruptionCheck.hkvMemberAns ⟨c.γ, [], W64 0⟩ c.γk) (etcd_dist.memberNet_htie' c.net (dirD d) c.γ c.γk)) $$ [Hrl]
  · iframe Hpkg Hlg Hnm Hreq Hpso Hrl Hsrc
  inext
  iintro %h ⟨Hh, Hrl⟩
  ihave Hup := Hup $$ Hrl
  iapply HΦ
  iexists peerReqRes (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) τ
  iframe Hh
  iunfold srvServeSlots at Hsl
  isplitl [Hsl]
  · iExactEq Hsl; rfl
  iunfold Robust.memberServedRow
  iexists lg', ρ, E₀, γl
  isplitr
  · ipureintro; exact hc
  iframe Hzl Hup Hrd
  iexists τ
  iexact Hnm

end member

end Perennial.EtcdGrove.etcd_dist.Skel
