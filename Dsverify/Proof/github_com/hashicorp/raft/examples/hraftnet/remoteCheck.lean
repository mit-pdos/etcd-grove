/-
`hraftnet.remoteCheck`'s proof (vr's `Orch.wp_proof`'s check): remote's `Check(Model(), ClientAddrs(),
Codec(), Gen, ops, attempt())` against the register's porcupine model `regS` of the far side's store
`regR g` (`regS_pendDec`, `regR_encOut_inj`), with the masks `pendN_kit`, `lintestN_kit` and the call
budgets `orchBud`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.remoteCheck
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.ClientAddrs
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.attempt

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.hraftnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote

attribute [local instance] GooseGlobalGS.gooseInvGS

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]
variable [π : NetProtoGS] [rsem : github_com.hashicorp.raft.Assumptions]
variable [ρ : RemoteGS]

set_option goose.wp.extras true

theorem remoteCheck.wp_proof
    (wp_Check : github_com.mit_pdos.etcd_grove.examples.lib.remote.Check.spec (GF := GF) (hG := hG)
      (St := service.Reg) (I := HIn) (O := HOut))
    (wp_Model : Model.spec (GF := GF) (hG := hG))
    (wp_ClientAddrs : ClientAddrs.spec (GF := GF))
    (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_newGen : newGen.spec (GF := GF) (hG := hG))
    (wp_attempt : attempt.spec (GF := GF)) :
    remoteCheck.spec (GF := GF) := by
  sorry -- hraft append: A2

end proof

end github_com.hashicorp.raft.examples.hraftnet

end Perennial
