/-
**A member's network, sealed** (the one-`NewServer`-spec plan's M1, `notes/etcd-one-spec-plan.md` §2.7 and "M1
decision: memberNet's owner and signature", 2026-12-06). Lean-first.
* `netDirOk` (moved here from etcdserver's `InvApRes`, same statement): the network's directory well formed.
* `peerAddrsOk γn` (persistent): every listed member's peer URL answers the raft protocol (#89 T5), every member's,
  the member's own included.
* `rafthttp.memberNet γn N vs id dir` (sealed): `NewServer`'s network conjunct, `netHttpOk γn id ∗ peerAddrsOk γn`
  and the names' ties (`γn.N = N`, `γn.dir = dir`, `netDirOk dir`, `rafthttp.bootCfg dir vs`), with its intro and
  elimination laws (`memberNet_intro`, `memberNet_elim`). It names nothing of etcdserver: the server writes
  `rafthttp.memberNet γn (srvNet γ) γ.vs id dir`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.TransportState
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

section pure
variable [GooseExts]

/-- **The network's directory, well formed** (rafthttp stage 6d, 2026-10-24; a premise of
`NewServer.spec`, of the caller's directory): no member `0` (raft's ids are not `0`; the directory
gives an unknown host the owner `0`, `netOwner`), each host of one member's URLs only
(`dirHostsDistinct`), every peer URL a plain `http://` URL (`types.plainPeerURL`: what the
transport's `AddPeer` parses). (Until 2026-12-06 in etcdserver's `InvApRes`.) -/
def netDirOk (dir : w64 → List GoString) : Prop :=
  dir 0 = [] ∧ dirHostsDistinct dir ∧ ∀ (id : w64) (s : GoString), s ∈ dir id → types.plainPeerURL s

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Every listed member's peer URL answers the raft protocol** (#89 T5, agreed 2026-12-05): each host of a peer
URL of the directory, of any member, is set to the network's raft protocol and dialed directly (`http.httpProtoAt`).
What a client of a peer URL (`leasehttp.RenewHTTP`, `PromoteMember`) needs of it. (#90 R2 text 1, 2026-12-12) With the
network's lease renewal registry (`leasehttp.renewRegInv γn.rnw`), which a forwarded renewal registers its send time
in (`leasehttp.RenewHTTP`'s hop to the leader). -/
def peerAddrsOk (γn : NetNames GF) : IProp GF :=
  iprop(leasehttp.renewRegInv γn.rnw ∗ □ ∀ (id : w64) (h : GoString), ⌜go!"http://" ++ h ∈ γn.dir id⌝ -∗
    http.httpProtoAt h (raftProto (netRh γn)))

instance peerAddrsOk_persistent (γn : NetNames GF) : Persistent (peerAddrsOk γn) := by
  unfold peerAddrsOk; infer_instance

/-- **`peerAddrsOk`'s introduction**: the renewal registry and every listed peer URL's protocol. -/
theorem peerAddrsOk_intro (γn : NetNames GF) :
    leasehttp.renewRegInv γn.rnw ∗ (□ ∀ (id : w64) (h : GoString), ⌜go!"http://" ++ h ∈ γn.dir id⌝ -∗
      http.httpProtoAt h (raftProto (netRh γn))) ⊢ peerAddrsOk γn := by
  unfold peerAddrsOk
  iintro H
  iexact H

/-- **Every listed peer URL's protocol, out of `peerAddrsOk`.** -/
theorem peerAddrsOk_at (γn : NetNames GF) :
    peerAddrsOk γn ⊢ □ ∀ (id : w64) (h : GoString), ⌜go!"http://" ++ h ∈ γn.dir id⌝ -∗
      http.httpProtoAt h (raftProto (netRh γn)) := by
  unfold peerAddrsOk
  iintro ⟨-, #H⟩
  iexact H

/-- **The network's renewal registry, out of `peerAddrsOk`.** -/
theorem peerAddrsOk_reg (γn : NetNames GF) :
    peerAddrsOk γn ⊢ leasehttp.renewRegInv γn.rnw := by
  unfold peerAddrsOk
  iintro ⟨#H, -⟩
  iexact H

/-- **The member `id`'s network** (sealed; `NewServer`'s network conjunct, §2.7): the network's HTTP side ready for
`id` (`netHttpOk`), every listed peer URL answering the raft protocol (`peerAddrsOk`), the network's payload `N`
and directory `dir`, the directory well formed (`netDirOk`) and naming exactly raft's peers `vs`
(`rafthttp.bootCfg`). -/
@[no_expose] def rafthttp.memberNet (γn : NetNames GF) (N : NetPayload GF) (vs : List w64) (id : w64)
    (dir : w64 → List GoString) : IProp GF :=
  iprop(netHttpOk γn id ∗ peerAddrsOk γn ∗
    ⌜γn.N = N ∧ γn.dir = dir ∧ netDirOk dir ∧ rafthttp.bootCfg dir vs⌝)

instance rafthttp.memberNet_persistent (γn : NetNames GF) (N : NetPayload GF) (vs : List w64) (id : w64)
    (dir : w64 → List GoString) : Persistent (rafthttp.memberNet γn N vs id dir) := by
  unfold rafthttp.memberNet; infer_instance

/-- **`memberNet`'s introduction** (the producers': `etcd_dist.memberNet_of_facts`, `etcdstart.netHttp_reserveLP`'s
users). -/
theorem rafthttp.memberNet_intro (γn : NetNames GF) (N : NetPayload GF) (vs : List w64) (id : w64)
    (dir : w64 → List GoString) (hN : γn.N = N) (hd : γn.dir = dir) (hok : netDirOk dir)
    (hb : rafthttp.bootCfg dir vs) :
    netHttpOk γn id ∗ peerAddrsOk γn ⊢ rafthttp.memberNet γn N vs id dir := by
  iintro ⟨#Hh, #Hp⟩
  unfold rafthttp.memberNet
  iframe Hh Hp
  ipureintro
  exact ⟨hN, hd, hok, hb⟩

/-- **`memberNet`'s elimination** to today's pieces (`NewServer`'s `#Hnet`, `Hγn`, `netDirOk`, `rafthttp.bootCfg`,
and the peer URLs' protocol). -/
theorem rafthttp.memberNet_elim (γn : NetNames GF) (N : NetPayload GF) (vs : List w64) (id : w64)
    (dir : w64 → List GoString) :
    rafthttp.memberNet γn N vs id dir ⊢
      netHttpOk γn id ∗ peerAddrsOk γn ∗
        ⌜γn.N = N ∧ γn.dir = dir ∧ netDirOk dir ∧ rafthttp.bootCfg dir vs⌝ := by
  unfold rafthttp.memberNet
  iintro H
  iexact H

/-- **A three-address network's HTTP side, reserved, with its peer URLs' protocol** (lease 7(b) Phase B, 2026-12-11):
`netHttp_reserve3` with `peerAddrsOk γn` (every host of the directory is one of the three, each reserved for the raft
protocol; the network's renewal registry given, #90 R2 text 1), for the `NewServer` arms' `#Hpao`. -/
theorem netHttp_reserve3P (γn : NetNames GF) (a₁ a₂ a₃ : GoString) (hd0 : γn.dir 0 = [])
    (hhost : ∀ (i : w64) (h : GoString), go!"http://" ++ h ∈ γn.dir i → h = a₁ ∨ h = a₂ ∨ h = a₃) :
    ⊢ inv streamRegN iprop(∃ m : GMap GName StreamKey, ghostMapAuth γn.reg 1 m) -∗
      leasehttp.renewRegInv γn.rnw -∗
      (netAddrFree a₁ ∗ http.proxyOk a₁) -∗ (netAddrFree a₂ ∗ http.proxyOk a₂) -∗
      (netAddrFree a₃ ∗ http.proxyOk a₃) ={⊤}=∗
      (□ ∀ lid : w64, netHttpOk γn lid) ∗ peerAddrsOk γn ∗
        (http.httpAddrFree a₁ ∗ http.httpProtoAtG a₁ (raftProto (netRh γn))) ∗
        (http.httpAddrFree a₂ ∗ http.httpProtoAtG a₂ (raftProto (netRh γn))) ∗
        (http.httpAddrFree a₃ ∗ http.httpProtoAtG a₃ (raftProto (netRh γn))) := by
  iintro #Hreg #Hrnw ⟨Ha₁, Hf₁⟩ ⟨Ha₂, Hf₂⟩ ⟨Ha₃, Hf₃⟩
  imod (http.reserveAddr_at ⊤ a₁ (raftProto (netRh γn)) (raftProto_srvOk _) (raftProto_namesOnlyOk _)) $$ Ha₁ Hf₁ with ⟨#Hat₁, Ha₁, Ho₁⟩
  imod (http.reserveAddr_at ⊤ a₂ (raftProto (netRh γn)) (raftProto_srvOk _) (raftProto_namesOnlyOk _)) $$ Ha₂ Hf₂ with ⟨#Hat₂, Ha₂, Ho₂⟩
  imod (http.reserveAddr_at ⊤ a₃ (raftProto (netRh γn)) (raftProto_srvOk _) (raftProto_namesOnlyOk _)) $$ Ha₃ Hf₃ with ⟨#Hat₃, Ha₃, Ho₃⟩
  imodintro
  iframe Ha₁ Ho₁ Ha₂ Ho₂ Ha₃ Ho₃
  isplitl
  · iintro !> %lid
    iapply netHttpOk_of_dir γn lid hd0 $$ [Hreg]
    iframe Hreg
    iintro !> %i %h %Hm
    rcases hhost i h Hm.2 with rfl | rfl | rfl
    · iexact Hat₁
    · iexact Hat₂
    · iexact Hat₃
  · iapply peerAddrsOk_intro
    isplitr
    · iexact Hrnw
    iintro !> %i %h %Hm
    rcases hhost i h Hm with rfl | rfl | rfl
    · iexact Hat₁
    · iexact Hat₂
    · iexact Hat₃

end defs

end EtcdGrove
end Perennial

end
