/- A first start's actual handover supplies the live WAL pin used
when this member applies a claim of its own. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseWalFloor
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshHandoverLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
section memberSel
open Iris.ProgramLogic Robustness Net etcdstart github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
open WalKeepR
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)


theorem freshPinnedReturn_lease (π : NetProtoGS) (a : Inputs)
    (L : GooseLocalGS etcdDistGF) (γw γd γf : GName) (γA : ApplyNames)
    (γB : BNames) (i0 : Ino) (p : GName) (srv : Loc) (γrn : RNNames etcdDistGF)
    (h : WalH etcdDistGF) (hb : 0 < γrn.node.cl.bootLen) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let K := memberPinnedSeam c d bl i π a L γw γd γf γA p
    let P := freshPinnedReturn c d bl i π a L γw γd γf γA γB i0 p srv γrn h
    P ⊢ P ∗ □ ∀ (r : Loc) (q : Qp), rnWalTokA γrn r q K.Sd K.Cb K.Hn ∗
      enteredByCluster γrn.node.cl γrn.id ∗ £ 1 -∗ |NC={⊤}=>
        rnWalTokA γrn r q K.Sd K.Cb K.Hn ∗ K.Hn := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro K P
  unfold P freshPinnedReturn
  iintro ⟨Ho, Hs, Hrest⟩
  ihave ⟨Ho, Hs, #Hpin⟩ : iprop(K.Qo γrn ∗ K.Qs i0 h ∗ walPinF γf (γw, γrn.walK.γc)) $$ [Ho Hs]
  · isimp only [K, memberPinnedSeam, memberSelectedSeam, seams, seamQo, seamQs] at Ho Hs
    isimp only [K, memberPinnedSeam, memberSelectedSeam, seams, seamQo, seamQs]
    icases Ho with ⟨Hal, #Hb', Hh⟩
    icases Hs with ⟨Hsd, Hk, %γb, %xc, #Hb, #Hpn⟩
    ihave %heq := storeBindR_agree γw γb γrn.walK.γc xc γrn.walK.x $$ Hb Hb'
    obtain ⟨rfl, -⟩ := heq
    iframe Hsd Hk Hal Hb' Hh Hpn
  isplitl
  · isplitl [Ho]; · iExactEq Ho; rfl
    isplitl [Hs]; · iExactEq Hs; rfl
    iexact Hrest
  iintro !> %r %q ⟨Hw, #He, Hlc⟩
  ihave H := rnWalTokA_lease γrn r q K.Sd K.Cb K.Hn γf γw hb $$ [$Hw $Hpin $He $Hlc]
  iExactEq H; rfl

end X04
end memberSel
end Perennial.EtcdGrove.etcd_dist.Skel
