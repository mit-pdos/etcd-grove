/-
**The peers' network of a first start, from the program's network** (#34, 2026-12-28): `bootNetOk` (`BootNet.lean`)
at `raftHttpNet (netRh γn)`, from `netHttpOk γn id` (`rafthttp/TransportState.lean`: every other member's hosts
registered with the raft protocol at the program's start), for a program that starts several members in one process. The
twin of `etcd_dist.bootNetOk_of_bootRTOk`, whose network is the round tripper's contract of one machine per member.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootNet
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.TransportState

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`bootNetOk` from `netHttpOk`**, when the network's directory `γn.dir` is Go's of the initial cluster
(`bootGo.dir`) with one owner per host (`netDirOk`): each other peer's address is registered with the raft protocol,
which answers `GET /members` as the decoder needs (`raftHttpNet_membersOk`); its host is one `url.Parse` keeps, its peer URL being
plain (`netDirOk`). -/
theorem bootNetOk_of_netHttpOk (γn : NetNames GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (hd : γn.dir = bootGo.dir U cfg.InitialClusterToken') (hdok : netDirOk γn.dir) :
    netHttpOk γn (bootGo.id cfg U) ⊢ ∃ H : http.HttpNet GF, bootNetOk H cfg U := by
  iintro #Hn
  iunfold netHttpOk at Hn
  icases Hn with ⟨-, #Hreg, -⟩
  iexists raftHttpNet (netRh γn)
  ihave #Hp : □ (∀ (pid : w64) (a : GoString),
      ⌜pid ≠ bootGo.id cfg U ∧ go!"http://" ++ a ∈ bootGo.dir U cfg.InitialClusterToken' pid⌝ -∗
      http.httpProtoAt a (raftProto (netRh γn))) $$ []
  · imodintro
    iintro %pid %a %h
    obtain ⟨hne, ha⟩ := h
    rw [← hd] at ha
    have hm : (netRh γn).member pid ∧ pid ≠ bootGo.id cfg U :=
      ⟨(netRh_member γn pid).2 (List.ne_nil_of_mem ha), hne⟩
    ihave #Hr := Hreg $$ %pid %hm
    iunfold pipeReg at Hr
    iapply Hr
    ipureintro
    rw [netRh_owner]
    exact netOwner_of_mem _ hdok.2.1 _ _ ha
  iunfold bootNetOk
  isplitr
  · iapply pure_forall.2; iintro %pid
    iapply pure_forall.2; iintro %a
    iapply pure_forall.2; iintro %hp
    iapply pure_forall.2; iintro %hne
    iapply pure_forall.2; iintro %hdm
    ipureintro
    have hpl := hdok.2.2 pid _ (by rw [hd]; exact hdm)
    have h2 := hpl.2
    rw [show (go!"http://" ++ a : List w8).drop 7 = a by simp] at h2
    exact ⟨h2, raftHttpNet_membersOk _ a⟩
  · imodintro
    iintro %pid %a %hp
    obtain ⟨-, hne, hdm⟩ := hp
    rw [show (raftHttpNet (netRh γn)).proto a = raftProto (netRh γn) from rfl]
    iapply Hp
    ipureintro; exact ⟨hne, hdm⟩

end defs

end EtcdGrove
end Perennial
