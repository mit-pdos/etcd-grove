/- W71/L05. Restart's snapshot scan on the code handle returned by the store. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepRVseLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealRowsLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open WalKeepR

section scan
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [go.Semantics] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-W, I-S. The scan uses the restart store's history and torn record.
Keep the other operations at the caller's chosen WAL interface. -/
def scanWI (W : RestartWI GF) : RestartWI GF :=
  { W with
    recR := recRR
    recR_persistent := fun _ _ _ _ => inferInstance
    snapsR := snapsRR
    newestR := newestRR
    tornR := tornRR
    newestR_of_snaps := newestRR_of_snaps }

end scan

open github_com.mit_pdos.etcd_grove.examples.etcd.dist
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk
section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04

/-- I-W, I-S. Prove the restart walk's actual scan specification with
the code handle and snapshot location chosen by this member. The WAL
supplies the latest certificate even if a suffix was torn. -/
theorem validSnapshotEntries (c : ClusterNames) (d : Deployment) (bl : List LogEntry)
    (i : Nat) (a : Inputs) (W : RestartWI etcdDistGF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hcfg : (member c d bl i a).cfgOk cfg) (L : GooseLocalGS etcdDistGF) :
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    walR.ValidSnapshotEntries.spec (hG := hG) (member c d bl i a) (scanWI W) cfg := by
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have hdir : cfg.DedicatedWALDir' = (memberWalLoc (memberNameD d i)).dir := hcfg.2
  intro γw γd γf m
  haveI : ∀ x, Timeless (bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf x) :=
    fun _ => by unfold bkImage.srvSnapSd snapSaved; infer_instance
  iintro %Φ ⟨#Hpkg, #Hzap, -, Hcode, -⟩ HΦ
  rw [hdir]
  iapply (walKeepR_vse_certified_linked (memberWalLoc (memberNameD d i)) (memberClD c d bl).γ.cl
    (memberIdD d i) (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) cfg.Logger' γw)
    $$ [Hcode]
  · iframe Hpkg Hzap
    iExactEq Hcode; rfl
  inext
  iintro %sl %err ⟨Hcode, Hscan⟩
  iapply HΦ
  isplitl [Hcode]
  · iExactEq Hcode; rfl
  iunfold scanCertifiedR at Hscan
  icases Hscan with (He | ⟨He, %ps, Hsl, %l, #Hss, Hrecs, Hnew⟩)
  · ileft; iexact He
  iright
  iframe He
  iexists ps
  iframe Hsl
  iexists l
  simp only [scanWI]
  iframe Hss Hrecs
  icases Hnew with (Hnil | ⟨%s, Hpair, #Hsd⟩)
  · ileft; iexact Hnil
  iright
  iexists s
  iframe Hpair
  ileft
  imodintro
  iExactEq Hsd; rfl

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
