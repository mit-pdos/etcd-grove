/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/lib/etcdstart/NewMember.lean` (2026-10-22, D33).
Lean-first (no Rocq counterpart).

The steps (putget3's `startMember` up to `Start`): `newServer`; `net.Listen` at the peer address;
`s.RaftHandler()` (from `memberBuilt`'s `srvNetMember`); `go http.Serve(l, h)` (`http.Serve_ok`; the peer address
one of the member's URLs in the directory). Every step's error returns it.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NewMember
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.newServer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__RaftHandler
public import Spec.net.Listen
public import Spec.net.ListenHttp
public import Proof.net.http.Axioms
public import Proof.net.http.MuxLemmas

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcdstart

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]

theorem NewMember.wp_proof
    (wp_newServer : newServer.specF (GF := GF) (hG := hG))
    (wp_ListenHttp : net.Listen.specHttp (GF := GF) (hG := hG))
    (wp_RaftHandler : EtcdServer.RaftHandler.spec (GF := GF) (hG := hG)) :
    NewMember.spec (GF := GF) (hG := hG) := by
  intro N name peerAddr client token snapCount catchUp peer cluster lg M iu Uok ps bootLog ctxs dir id γ ρ E₀ Φs
    γn lm Htb Hrb48 HrbN HwbN hvs hrule hboot hblen Hγn1 Hγn2 Hdirok Hdir Hdirps HU Hsrt Hpf Hcf HU8 HnL
    Hdbo Hmux
  haveI : ThreadBoundLe GF (2 ^ 28) := ⟨Htb⟩
  haveI : ReceiptBoundLe GF (2 ^ 48) := ⟨Hrb48⟩
  haveI : ReceiptBoundLe GF (N + 1) := ⟨HrbN⟩
  wp_start as ⟨#Hzlg, Htok, #Hpeer, #Hcl, #Hsls, #Hboot, #Hcci, Hmb, #Hnet, Hfresh⟩
  ihave %Hlg := zapLoggerOk_ne_null lg $$ Hzlg
  -- the peer address's listen right and raft protocol, out of the fresh bundle (to `net.Listen` and
  -- `http.Serve`); the rest to `newServer`
  icases memberFreshRes_peer _ _ _ _ rfl $$ Hfresh with ⟨⟨Haddr, Hpown⟩, Hfresh⟩
  iunfold raftPeerAt at Hpown
  icases Hpown with ⟨%Hlans, Hpown⟩
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  (try wp_auto)
  -- `newServer(name, peer, client, cluster, token, 0, snapCount, catchUp, lg)`: the compactor off
  wp_apply (wp_newServer N name peerAddr client token (W64 0) snapCount catchUp peer cluster lg M iu Uok ps bootLog
      ctxs dir id γ ρ E₀ Φs γn lm iprop(emp) HwbN hvs hrule hboot hblen Hγn1 Hγn2 Hdirok Hdir Hdirps HU Hsrt Hpf Hcf HU8 HnL
      (by decide) Hdbo) $$ [Htok Hmb Hfresh] as %s %err Hres
  · iframe; iframe #
  icases Hres with ⟨-, (⟨%Herr, Htok⟩ | ⟨%Herr, Htok, Hmb, -⟩)⟩
  · -- `newServer` failed: the error returned
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    wp_auto
    iapply HΦ; ileft; iframe Htok; ipureintro; simp
  subst Herr
  wp_auto
  -- `net.Listen("tcp", peerAddr)`
  ihave #Pnet : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
  · iPkgInit
  wp_apply (wp_ListenHttp go!"tcp" peerAddr) $$ [Haddr] as %lis %lerr Hlis
  · iframe; ipureintro; rfl
  icases Hlis with (⟨%Hlerr, Hlis⟩ | %Hlerr)
  rotate_left
  · cases lerr with
    | nil => exact absurd rfl Hlerr
    | ok ei => ?_
    wp_auto
    iapply HΦ; ileft; iframe Htok; ipureintro; simp
  subst Hlerr
  wp_auto
  iunfold memberBuilt at Hmb
  simp only [etcdstart.memberPeerServeRes, Bool.false_eq_true, ↓reduceIte]
  icases Hmb with ⟨%γA, %ci, %TM, %E, %γrn, %b, %cfg, %γk, %τ, %γa, %HE, Hstk, #Hwb, Hsb, Hserve, Hsv, #Hoff,
    Hlgm, Hrc, #Hnm, Htokp, HServeR, #Hlr, Hkeep, #Hcca⟩
  -- (2026-10-24, rafthttp stage 6d) the listener serves the peer address with the raft protocol
  -- (the program start's reservation)
  imod (http.httpListenerAt_of_listener lis peerAddr (raftProto (netRh γn))) $$ Hlis Hpown with Hlis
  -- `go http.Serve(l, s.RaftHandler())`: the member owns its peer address (the directory's)
  have Hown : (netRh γn).owner peerAddr = id := by
    rw [netRh_owner]
    exact netOwner_of_mem γn.dir (by rw [Hγn2]; exact Hdirok.2.1) id peerAddr (by rw [Hγn2]; exact Hdir)
  wp_apply (wp_RaftHandler Hmux s γn id τ peerAddr Hlans Hown) as %h ⟨%_, Hh⟩
  · iframe #
  (try wp_auto)
  wp_apply wp_fork $$ [Hlis Hh HServeR]
  · -- each handler invocation is also lent its goroutine's token (#85 S1)
    ihave Hh := (http.handlerOk_frame (raftHttpNet (netRh γn)) peerAddr (srvServeRes γn τ) threadTok h) $$ Hh
    wp_apply (http.Serve_ok (raftHttpNet (netRh γn)) lis h peerAddr (srvServeRes γn τ))
      $$ [Hlis Hh HServeR] as %serr -
    · iframe Hh HServeR
      rw [show (raftHttpNet (netRh γn)).proto peerAddr = raftProto (netRh γn) from rfl]
      iexact Hlis
    ipureintro; exact isPanic_intoVal serr
  (try wp_auto)
  iapply HΦ
  iright
  isplitr; · ipureintro; rfl
  iframe Htok
  iunfold memberBuilt
  iexists γA, ci, TM, E, γrn, b, cfg, γk, τ, γa
  simp only [etcdstart.memberPeerServeRes, ↓reduceIte]
  iframe
  iframe #
  ipureintro; exact HE

end proof

end etcdstart
end EtcdGrove
end Perennial
