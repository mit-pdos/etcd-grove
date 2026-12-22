/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/lib/etcdstart/ServeAt.lean` (#84 part 2, step C,
2026-12-05). Lean-first (no Rocq counterpart).

`Serve.wp_proof`'s steps (`Serve.lean`) with `net.Listen` at a set address (`net.Listen.specProto`): its open
listener goes to the ghost step's `grpcUpMAt` in place of `netListenerAt ∗ netAddrLeft`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.ServeAt
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Server
public import Spec.google_golang_org.grpc.KeepaliveEnforcementPolicy
public import Spec.net.ListenProto
public import Proof.go_etcd_io.etcd.client.v3.ServeLaws

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcdstart

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]

theorem Serve.wp_proofAtWith (extra : Loc → v3rpc.GrpcCfg GF → Loc → IProp GF)
    (wp_KEP : grpc.KeepaliveEnforcementPolicy.spec (GF := GF) (hG := hG))
    (wp_Server : ∀ [HasExt netExt] [ThreadBoundLe GF (2 ^ 30)],
      v3rpc.Server.withMaintenance (fun _ _ => iprop(True)) extra)
    (wp_ListenP : net.Listen.specProto (GF := GF) (hG := hG))
    (wp_Serve : grpc.Server.Serve.spec (GF := GF) (hG := hG))
    (h_grpcCfgOk_of_startedM : client.grpcCfgOk_of_startedM.law (GF := GF) (hG := hG))
    (h_raftKV_serverM : v3rpc.raftKV_serverM.law (GF := GF) (hG := hG)) :
    Serve.specAtWith extra := by
  intro hX π s addr P P' E ρ γr wl cfg Q
  wp_start as ⟨#Hzlg, %Hpure, #Haddr, #Hreq, #Hpin, #Hrd, #Hlb, #Hsf, HWR, Hlg3, Hbemu, Hgo, HG⟩
  obtain ⟨Htos, Hwpi, Hms, Hbuq, Hany, Htb, Hmto⟩ := Hpure
  haveI : ThreadBoundLe GF (2 ^ 30) := ⟨Nat.le_trans Htb (by decide)⟩
  ihave #Hwp := srvServeFacts_interval s E cfg $$ Hsf
  ihave #Heof : v3rpc.eofVar (GF := GF) $$ []
  · iapply v3rpc.eofVar_of_init
    iPkgInit
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Pv3 : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc $$ []
  · iPkgInit
  ihave #Pnet : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
  · iPkgInit
  (try wp_auto)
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
      Hextra, Hgsn, %HregsAll, #Has, #Hql, #Hlat, #Hq, #Hkvs, #Hws, %HR, #Hil, #Him, #Hiu, #HiuNR, #HilNR, #HimNR, #Hims, #His, Hlg4,
      Hbemu2, Hgo2, #Hics⟩
  · dsimp only
    iframe; iframe #
    ipureintro; simp [Hwpi]
  have Hregs := v3rpc.serverRegsOk_sub HregsAll
  -- `net.Listen("tcp", addr)` at the set address
  wp_apply (wp_ListenP go!"tcp" addr P P') $$ [] as %lis %lerr Hlis
  · iframe #; ipureintro; rfl
  icases Hlis with (⟨%Hlerr, Hlis⟩ | %Hlerr)
  rotate_left
  · cases lerr with
    | nil => exact absurd rfl Hlerr
    | ok ei => ?_
    wp_auto
    iapply HΦ; ileft; ipureintro; simp
  subst Hlerr
  wp_auto
  obtain ⟨hRs, hRE, hRw, hRγ, hRm⟩ := HR
  ihave #Hlu : grpcLeaseUp s C.A regs $$ []
  · iunfold grpcLeaseUp
    iexists ql, pl, lcid, lmid
    iframe #
    ipureintro; exact Hregs.2.2.2.1
  ihave Hup : grpcUpMAt ρ.kv.au s E ρ γr wl gs lis addr cid mid R extra $$ [Hgsn Hlg4 Hbemu2 Hgo2 Hlis Hextra]
  · iunfold grpcUpMAt
    iexists C, q, p, pw, pa, il, im, iu, ims, is, svcs, regs, sregs
    ihave Hregistered : iprop(∃ (ql pc pm : Loc),
        ⌜v3rpc.serverRegsOk q pw ql pc pa pm regs sregs⌝ ∗ extra s C pm) $$ [Hextra]
    · iexists ql, pc, pm; iframe Hextra; ipureintro; exact HregsAll
    iframe Hregistered; iframe; iframe #
    ipureintro
    exact ⟨HC.1, HC.2.1, Hregs.1, Hregs.2.2.1, Hregs.2.1, hRs, by rw [hRE, HC.2.1], hRw, hRγ, hRm, Hregs.2.2.2.2.2, by rw [HC.2.2]; exact Hmto⟩
  imod HG $$ %gs %lis %cid %mid %R Hup with ⟨⟨%Svc, Hserv⟩, HQ⟩
  wp_apply wp_fork $$ [Hserv]
  · wp_apply (wp_Serve gs lis addr Svc) $$ [$Hserv] as %serr -
    ipureintro; exact isPanic_intoVal serr
  (try wp_auto)
  iapply HΦ
  iright
  isplitr; · ipureintro; rfl
  iexists cid, mid, R
  iexact HQ

theorem Serve.wp_proofAt
    (wp_KEP : grpc.KeepaliveEnforcementPolicy.spec (GF := GF) (hG := hG))
    (wp_Server : ∀ [HasExt Net.netExt], v3rpc.Server.spec (GF := GF) (hG := hG))
    (wp_ListenP : net.Listen.specProto (GF := GF) (hG := hG))
    (wp_Serve : grpc.Server.Serve.spec (GF := GF) (hG := hG))
    (h_grpcCfgOk_of_startedM : client.grpcCfgOk_of_startedM.law (GF := GF) (hG := hG))
    (h_raftKV_serverM : v3rpc.raftKV_serverM.law (GF := GF) (hG := hG)) :
    Serve.specAt (GF := GF) (hG := hG) := by
  refine Serve.wp_proofAtWith _ wp_KEP ?_ wp_ListenP wp_Serve h_grpcCfgOk_of_startedM h_raftKV_serverM
  intro _ _ hms s C d gsl gvs hq hb
  iintro %Φ ⟨#Hp, ⟨-, #Hcfg⟩, Hpre⟩ HΦ
  iapply (wp_Server hms s C d gsl gvs hq hb) $$ [$Hp $Hcfg $Hpre]
  inext
  iintro %gs ⟨%q, %p, %pw, %pa, %ql, %pl, %pc, %pm, %il, %im, %iu, %ims, %is,
    %svcs, %regs, %sregs, %cid, %mid, %lcid, %lmid, %ws, Hpost⟩
  iapply HΦ
  iexists q, p, pw, pa, ql, pl, pc, pm, il, im, iu, ims, is, svcs, regs, sregs, cid, mid, lcid, lmid, ws
  isplitr
  · itrivial
  iexact Hpost

end proof

end etcdstart
end EtcdGrove
end Perennial
