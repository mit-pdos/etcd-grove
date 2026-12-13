/- I-W, I-S. The restart owner's certificate at the handoff to raft. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalKeepBorn

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalMeta walAbsOfHist walReadsCommitted_of_WOk_srv)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF]
variable [go.Semantics] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-W, I-S. Every prefix of the owner's actual history has a committed
read on success. Its last read therefore supplies the durable snapshot
at the same generation. At index zero the basic update obtains the
trivial lower bound from the monotone natural number camera. -/
theorem handoffCert (cl : Cluster) (γsd γf : GName) (md : WalMeta)
    (H : WalHist) (c : Nat) (σ : StorContents) (hr : walRead H = some σ) :
    storeCertR (GF := GF) cl (bkImage.srvSnapSd γsd γf) (walAbsOfHist md H c) ⊢
      |==> (walSnapDur (bkImage.srvSnapSd γsd γf) σ ∗
        walReadsCommitted cl (bkImage.srvSnapSd γsd γf) 0 H) := by
  iunfold storeCertR
  iintro ⟨%C, %A, #HC, %hW, #HA⟩
  iunfold skelClb at HC
  imod walReadsCommitted_of_WOk_srv cl γsd γf md H c C A hW $$ HC HA with #Hall
  ihave Hlast := walReadsCommitted_last cl (bkImage.srvSnapSd γsd γf) 0 H σ hr $$ Hall
  iunfold walReadOk at Hlast
  icases Hlast with ⟨-, Hsnap⟩
  imodintro
  iframe Hsnap Hall

#print axioms handoffCert

end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
