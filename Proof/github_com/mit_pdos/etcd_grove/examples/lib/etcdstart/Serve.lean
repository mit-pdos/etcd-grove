/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/lib/etcdstart/Serve.lean` (2026-10-22, D33).
Lean-first (no Rocq counterpart).

The steps (the examples' `Main`s' after `Start`): `v3rpc.Server(s, nil, nil, opt)` (its `grpcCfgOk`
from the started server's views in its mode, `grpcCfgOk_of_startedM` at the mode's KV answers
`raftKV_serverM` gives; `opt` the keepalive policy, a neutral option, D28, as linkv3p's `startMember`);
`net.Listen("tcp", addr)`, whose error is returned; the caller's ghost step (`grpcUpM` from
`Server`'s and `Listen`'s results); `go gs.Serve(l)` with the right to serve it gave.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Server
public import Spec.google_golang_org.grpc.KeepaliveEnforcementPolicy
public import Spec.net.Listen
public import Proof.go_etcd_io.etcd.client.v3.ServeLaws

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
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]

theorem Serve.wp_proof
    (wp_KEP : grpc.KeepaliveEnforcementPolicy.spec (GF := GF) (hG := hG))
    (wp_Server : ∀ [HasExt Net.netExt], v3rpc.Server.spec (GF := GF) (hG := hG))
    (wp_Listen : net.Listen.spec (GF := GF) (hG := hG))
    (wp_Serve : grpc.Server.Serve.spec (GF := GF) (hG := hG))
    (h_grpcCfgOk_of_startedM : client.grpcCfgOk_of_startedM.law (GF := GF) (hG := hG))
    (h_raftKV_serverM : v3rpc.raftKV_serverM.law (GF := GF) (hG := hG)) :
    Serve.spec (GF := GF) (hG := hG) := by
  intro s addr E ρ γr wl cfg Q
  wp_start as ⟨#Hzlg, %Hpure, Haddr, #Hreq, #Hpin, #Hrd, #Hlb, #Hsf, HWR, Hlg3, Hbemu, Hgo, HG⟩
  obtain ⟨Htos, Hwpi, Hms, Hbuq, Hany, Htb, Hmto⟩ := Hpure
  -- `Serve`'s thread bound, from the member's
  haveI : ThreadBoundLe GF (2 ^ 30) := ⟨Nat.le_trans Htb (by decide)⟩
  ihave #Hwp := srvServeFacts_interval s E cfg $$ Hsf
  -- `io.EOF`, from its package's fact; the imports' package facts
  ihave #Heof : v3rpc.eofVar (GF := GF) $$ []
  · iapply v3rpc.eofVar_of_init
    iPkgInit
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Pv3 : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc $$ []
  · iPkgInit
  (try wp_auto)
  -- `v3rpc.Server(s, nil, nil, opt)`: its configuration from `NewServer`'s and `Start`'s, at the
  -- KV answers in the server's mode
  ihave #Hkv := h_raftKV_serverM s E ρ γr wl (W64 0) [] .none 0 none $$ []
  · iframe #; ipureintro; exact Hany
  imod (h_grpcCfgOk_of_startedM s E ρ γr cfg [] ρ.kv.au
      (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none)) $$ [HWR]
    with ⟨%C, #Hgc, %HC⟩
  · iframe; iframe #
    rw [Htos.1]
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply BigSepL.bigSepL_nil.2; itrivial
    · ileft; ipureintro; exact Htos.2
  -- the net extension (`v3rpc.Server` takes it, for the peer's address), from the right to listen at `addr`
  iunfold netAddrFree at Haddr
  icases Haddr with ⟨Hacl, %hXn, Hau⟩
  haveI : HasExt Net.netExt := hXn
  ihave Haddr : netAddrFree (GF := GF) addr $$ [Hacl Hau]
  · iunfold netAddrFree; iframe Hacl; iexists hXn; iexact Hau
  -- the server option: the keepalive policy, neutral (D28; D-T5)
  wp_apply wp_KEP as %kv #Hkv
  wp_apply wp_slice_literal (V := GoInterface) [kv]
  try (isplitr; (ipureintro; rfl))
  iintro %gslp ⟨Hgsl, -⟩
  simp only [go.arrayLiteralSize, List.foldl]
  (try wp_auto)
  imod ownSlice_persist _ _ _ $$ Hgsl with #Hgsl
  wp_apply (wp_Server Hms s C _ _ [kv] Hbuq (by omega)) $$ [Hlg3 Hbemu Hgo]
    as %gs ⟨%q, %p, %pw, %pa, %ql, %pl, %pc, %pm, %il, %im, %iu, %ims, %is, %svcs, %regs, %sregs, %cid, %mid,
      %lcid, %lmid, %R,
      Hgsn, %Hregs, #Has, #Hql, #Hlat, #Hq, #Hkvs, #Hws, %HR, #Hil, #Him, #Hiu, #HiuNR, #HilNR, #HimNR, #Hims, #His, Hlg4,
      Hbemu2, Hgo2, #Hics⟩
  · iframe; iframe #
    ipureintro; rw [Hwpi]; simp
  -- the registrations' old form (`serverRegsOk`, exact since auth-mediation M1)
  replace Hregs := v3rpc.serverRegsOk_sub Hregs
  -- `net.Listen("tcp", addr)`
  wp_apply (wp_Listen go!"tcp" addr) $$ [Haddr] as %lis %lerr Hlis
  · iframe; ipureintro; rfl
  icases Hlis with (⟨%Hlerr, Hlis, Hleft⟩ | %Hlerr)
  rotate_left
  · cases lerr with
    | nil => exact absurd rfl Hlerr
    | ok ei => ?_
    wp_auto
    iapply HΦ; ileft; ipureintro; simp
  subst Hlerr
  wp_auto
  -- the caller's ghost step, between `Listen` and `go gs.Serve(l)`
  obtain ⟨hRs, hRE, hRw, hRγ, -⟩ := HR
  ihave #Hlu : grpcLeaseUp s C.A regs $$ []
  · iunfold grpcLeaseUp
    iexists ql, pl, lcid, lmid
    iframe #
    ipureintro; exact Hregs.2.2.2.1
  ihave #Hunr : srvUnaryNR s il im iu $$ []
  · iunfold srvUnaryNR; iframe #
  ihave Hup : grpcUpM ρ.kv.au s E ρ γr wl gs lis addr cid mid R $$ [Hgsn Hlg4 Hbemu2 Hgo2 Hlis Hleft]
  · iunfold grpcUpM
    iexists C, q, p, pw, pa, il, im, iu, ims, is, svcs, regs, sregs
    iframe; iframe #
    ipureintro
    exact ⟨HC.1, HC.2.1, Hregs.1, Hregs.2.2.1, Hregs.2.1, hRs, by rw [hRE, HC.2.1], hRw, hRγ, Hregs.2.2.2.2.2, by rw [HC.2.2]; exact Hmto⟩
  imod HG $$ %gs %lis %cid %mid %R Hup with ⟨⟨%Svc, Hserv⟩, HQ⟩
  -- `go gs.Serve(l)`
  wp_apply wp_fork $$ [Hserv]
  · wp_apply (wp_Serve gs lis addr Svc) $$ [$Hserv] as %serr -
    ipureintro; exact isPanic_intoVal serr
  (try wp_auto)
  iapply HΦ
  iright
  isplitr; · ipureintro; rfl
  iexists cid, mid, R
  iexact HQ

end proof

end etcdstart
end EtcdGrove
end Perennial
