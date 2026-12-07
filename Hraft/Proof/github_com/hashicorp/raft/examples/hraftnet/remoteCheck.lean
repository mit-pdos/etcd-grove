/-
`hraftnet.remoteCheck`'s proof (vr's `Orch.wp_proof`'s check): remote's `Check(Model(), d.Clients,
Codec(), newGen(len(d.Clients)), ops, attempt())` against the list's porcupine model `regS` of the far side's store
`regR g` (`regS_pendDec`, `regR_encOut_inj`), with the masks `pendN_cluster`, `lintestN_cluster` and the call
budgets `orchBud`.
-/
module

public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.remoteCheck
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.attempt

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
    (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_newGen : newGen.spec (GF := GF) (hG := hG))
    (wp_attempt : attempt.spec (GF := GF)) :
    remoteCheck.spec (GF := GF) := by
  intro g γp v D ops hops1 hops2 hnc1 hnc2 hrb
  wp_start as ⟨#Hd, #Hra, #Hmap, #Hpend, Hlib, Hbud⟩
  iunfold hraft_dist.deployRepr at Hd
  icases Hd with ⟨-, #Haddrs⟩
  ihave %Hal := ownSlice_len _ _ _ $$ Haddrs
  have h3 : ((sint.nat v.Clients'.len : Nat) : Int) = sint.Z v.Clients'.len :=
    Int.toNat_of_nonneg Hal.2
  have h4 : D.nc = sint.nat v.Clients'.len := Hal.1
  have hnc' : D.nc ≤ 256 := hnc2
  have hlen' : sint.Z v.Clients'.len = D.nc := by omega
  have hul : uint.Z v.Clients'.len = D.nc := by
    have : 0 ≤ sint.Z v.Clients'.len := Hal.2
    word
  ihave #Hcc : context.isClosedchanInit (GF := GF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  ihave #Hrp : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_Model as %m #Hm
  wp_apply (wp_Codec g) as %cd #Hcd
  wp_apply (wp_newGen v.Clients'.len (by rw [hul]; omega) (by rw [hul]; omega)) as %gf #Hgf
  wp_apply wp_attempt as %d -
  have hops : sint.Z ops = uint.Z ops := by word
  ihave #Hm' := EtcdGrove.lintest.isModel_const regS m $$ Hm
  wp_apply wp_Check (regR g) (EtcdGrove.lintest.LinFam.const regS) (regR.vals g).dec γp m v.Clients'
    D.clients cd _ ops d pendN_cluster lintestN_cluster
    (PendDecV.toF (regS_pendDec g)) (regR_encOut_inj g) (fun st => by unfold regR regR.vals; infer_instance) hrb
    (by rw [hlen']; omega) (by rw [hops]; omega)
    (by rw [hlen', hops]
        have : (D.nc : Int) * uint.Z ops ≤ 256 * 2 ^ 20 :=
          Int.mul_le_mul (by omega) hops2 (by omega) (by omega)
        omega) orchBud
    (by unfold orchBud; simp only [readTries]; have : sint.nat ops = uint.nat ops := by word
        rw [this]; word)
    $$ [Hlib Hbud]
  · iframe #
    iframe Hlib Hbud
    unfold regR regR.vals
    iexact Hgf
  iapply HΦ
  itrivial

end proof

end github_com.hashicorp.raft.examples.hraftnet

end Perennial
