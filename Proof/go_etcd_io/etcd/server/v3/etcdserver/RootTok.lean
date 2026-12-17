/- Install the lookup invariant before handing token issuance to the apply worker. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthComp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.TokIssuer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RootAuth

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.raft.v3.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The apply worker takes the issuer at index zero. The RPC service keeps the
registry for the same provider and the same committed log. -/
theorem srvTokRights_install (r : ServerRaftNames) (E : apply.AEnv GF) (γa : auth.AuthNames)
    (k : w64) (h : E.authMode = .on γa) :
    authFreshInit (GF := GF) E.authMode ⊢ |={⊤}=> srvTokRights r E k ∗ tokRegistry r γa.tok ∗ auth.rootSource γa.tok := by
  unfold srvTokRights authFreshInit
  rw [h]
  iintro H
  imod auth.rootSource_alloc ⊤ with ⟨%γp, #Hsrc⟩
  imod tokIssuer_install_at r γa.tok γp ⊤ $$ H with ⟨Hist, #Hreg, #Hroot⟩
  ihave #Hsrc := Hsrc $$ %γa.tok Hroot
  imodintro; iframe Hreg Hsrc
  iexists (0 : Int); iframe Hist
  ipureintro; word

theorem srvAcTok_install (r : ServerRaftNames) (E : apply.AEnv GF) (γa : auth.AuthNames)
    (k : w64) (h : E.authMode = .on γa) :
    authFreshInit (GF := GF) E.authMode ⊢ |={⊤}=> acTok r (.on γa) k ∗ tokRegistry r γa.tok ∗ auth.rootSource γa.tok := by
  rw [← srvTokRights_eq r (.on γa) E k h]
  exact srvTokRights_install r E γa k h

end Perennial.EtcdGrove
