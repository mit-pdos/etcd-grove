/- Convert a token record from this process to a fact about the cluster log.
   Only a server whose startup prefix matches its initial index needs this rule. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.TokCmt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.TokIssuer

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

theorem tokRegistry_R1Upd (r : ServerRaftNames) (γa : auth.AuthNames) (cl : Option Cluster)
    (hai : uint.Z r.ai0 = r.pre.length) (hc : cl = some r.raft.cl) :
    tokRegistry (GF := GF) r γa.tok ⊢ R1Upd γa cl := by
  subst cl
  unfold R1Upd
  iintro #Hi !> %E %t %u %hE #Ht %htpos
  ihave %hs := auth.tokIssued_shape γa t u $$ Ht
  imod tokRegistry_lookup r γa t u E hE htpos $$ [$Hi $Ht] with #Ho
  iunfold tokOrigin at Ho
  icases Ho with ⟨%L, %m, %rq, %am, %x, #HL, %hp⟩
  obtain ⟨ht, hd, hdec, ham, hx, h1, rfl, rfl⟩ := hp
  have he : x = tokIdxOf m := by unfold tokIdxOf; word
  subst x
  imodintro
  iapply tokCmtV_some
  iapply tokCmtD_of_srvRLogLb r L m am hai ⟨ht, hd, rq, hdec, ham⟩ h1 hs $$ HL

end Perennial.EtcdGrove
