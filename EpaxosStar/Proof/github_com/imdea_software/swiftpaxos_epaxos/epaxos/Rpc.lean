/-
The replica's rpc methods (`NetRpc/Specs.lean`'s `replicaBtl.spec`, `replicaPing.spec`) for the
epaxos replica handle `isReplica γ i`: `(*Replica).BeTheLeader` (`epaxos.go`: under the instance
lock, `IsLeader = true`, the model's `beTheLeader` step `ep_beTheLeader`; then `r.Println`;
returns `nil`, the reply untouched) and `(*Replica).Ping` (the framework's, promoted through the
embedded `*replica.Replica`: returns `nil`, nothing touched). Ported from the lab's
`Interface/Epaxos.lean` (`wp_BeTheLeader`, `wp_Ping`); dlog's `Println` is a hypothesis.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.Log
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Interface.EpaxosGhost
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.NetRpc.Specs

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN] [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpBound]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net

namespace github_com.imdea_software.swiftpaxos_epaxos

open github_com.imdea_software.swiftpaxos_epaxos.kvs epaxosProof
open model hiding Msg Prepare PrepareReply PreAccept PreAcceptReply Accept AcceptReply ValidateOK Waiting Msg.prepare Msg.prepareReply Msg.preAccept Msg.preAcceptReply Msg.accept Msg.acceptReply Msg.commit Msg.validate Msg.validateOK Msg.waiting
open wmsg

section rpc
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EpCfg]
variable [sem : go.Semantics]
variable [net.rpc.Assumptions] [π : NetProtoGS]
variable [examples.epaxosnet.Assumptions] [master.Assumptions] [epaxos.Assumptions]
variable [state.Assumptions] [github_com.emirpasic.gods.maps.treemap.Assumptions]
  [TH : StateTreemap GF]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- `(*Replica).BeTheLeader(args, reply)`. -/
theorem replicaBtl_holds (hP : dlog.Logger.Println.spec (GF := GF)) (γ : EpNames) (i : Nat) :
    replicaBtl.spec (isReplica (GF := GF) γ i) := by
  intro r pa pr
  rw [isReplica_unseal]
  wp_start as ⟨#Hisr, Hpa, Hreply⟩
  unfold isReplicaDef
  icases Hisr with ⟨%rr, %L, %p, #Hrr, #Hro, %HL, #Hep, ⟨%lp, #Hlp, #Hlock⟩, #Hinv, #Hpk⟩
  ihave ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, %HLn⟩ := fwRO_fields _ _ _ _ _ $$ Hro
  have hi : i < nR := by have := HLn.1; have := HLn.2; ep_n; simp only [nRep, nR] at *; omega
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hlock] as ⟨Hlocked, HL⟩
  unfold instLockInv
  icases HL with ⟨⟨%σ, %log, %eut, Hrep, Hfrag, Hex, Hidle⟩, Hstack⟩
  rw [ownRep_unseal]; unfold ownRepDef
  icases Hrep with ⟨%Hib, %Hid, Hinsts, Hcrt, Hcut, Heut, Hconf, Hmsk, Hls, Hlpt, HmaxSeq, Hlead,
    Hmrb, Hwait, Hstore, Hpeer⟩
  wp_auto_lc 1
  have hb : ⊢ inv protoN (epInv (GF := GF) γ) -∗ repFrag γ i σ -∗ £ 1 ={⊤}=∗
      repFrag γ i { σ with isLeader := true } :=
    ep_beTheLeader γ ⊤ i σ (by solve_ndisj) hi
  iapply fupd_wp
  imod hb $$ Hinv Hfrag Hlc1 with Hfrag
  imodintro
  wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked Hlead Hinsts Hcrt Hcut Heut Hconf Hmsk Hls
    Hlpt HmaxSeq Hmrb Hwait Hstore Hpeer Hfrag Hex Hidle Hstack]
  · iframe Hstack
    iexists { σ with isLeader := true }, log, eut
    iframe Hfrag Hex Hidle
    have e1 : repConf (GF := GF) r { σ with isLeader := true } = repConf r σ := rfl
    have e2 : repMsk (GF := GF) r { σ with isLeader := true } = repMsk r σ := rfl
    have e3 : (fun q => lastOf { σ with isLeader := true } q EpCmd.isScan) =
        (fun q => lastOf σ q EpCmd.isScan) := rfl
    have e4 : (fun q => lastOf { σ with isLeader := true } q EpCmd.isPut) =
        (fun q => lastOf σ q EpCmd.isPut) := rfl
    have e5 : (fun k => CSys.lastPut (lexecAt { σ with isLeader := true } log [] 0 k)) =
        (fun k => CSys.lastPut (lexecAt σ log [] 0 k)) := rfl
    rw [e1, e2, e3, e4, e5]
    iframe Hlead Hinsts Hcrt Hcut Heut Hconf Hmsk Hls Hlpt HmaxSeq Hmrb Hwait Hstore Hpeer
    ipureintro; exact ⟨Hib, Hid⟩
  wp_apply wp_slice_literal (V := GoInterface) _
  isplitr
  · ipureintro; rfl
  iintro %_ ⟨-, -⟩
  wp_auto
  wp_apply (wp_ep_Println hP γ r rr i L p) $$ [$Hrr $Hro]
  wp_end

/-- `(*Replica).Ping(args, reply)`. -/
theorem replicaPing_holds (γ : EpNames) (i : Nat) : replicaPing.spec (isReplica (GF := GF) γ i) := by
  intro r pa pr a
  rw [isReplica_unseal]
  wp_start as ⟨#Hisr, Hpa, Hreply⟩
  unfold isReplicaDef
  icases Hisr with ⟨%rr, %L, %p, #Hrr, #Hro, %HL, #Hep, ⟨%lp, #Hlp, #Hlock⟩, #Hinv, #Hpk⟩
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_end

end rpc

end github_com.imdea_software.swiftpaxos_epaxos

end Perennial
