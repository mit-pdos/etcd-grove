/- Lean-first (no Rocq counterpart).

#68 H2b: `antithesis.Collect`'s proof: `WellFormed(d)` (false: return), `Register()` (the deployment's
codec), `collector.New(n, CheckConfig(d), nil)` (a collector of the report protocol `P`, from its ghost at
the start), `rpc.NewServer()`, `srv.Register(s)` (the collector a receiver of the report service
`collSvc P`: `collRcv`, `collRcvLaws_of`; registered, so no error), `Accept` on a goroutine of its own at
the collector's listener (`hraftnet.Listen`; the service at its address: `collSS`, `collSvc_errOk`),
then the idle loop.
-/
module

public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.Collect
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.WellFormed
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.Register
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.CheckConfig
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.collector.New
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.Listen
public import Net.Spec.net.rpc.NewServer
public import Net.Spec.net.rpc.Server__Register
public import Net.Spec.net.rpc.Server__Accept
public import Perennial.Proof.time.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.antithesis

open EtcdGrove.HraftCheck EtcdGrove.HraftCollect
open github_com.hashicorp.raft.examples.hraftnet.rpctransport (ptrI)

attribute [local instance] GooseGlobalGS.gooseInvGS

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]
variable [π : Net.NetProtoGS]
variable [bvi : go.BasicIntoValInj] [net.rpc.Assumptions]

set_option goose.wp.extras true

theorem Collect.wp_proof (wp_WellFormed : WellFormed.spec (GF := GF))
    (wp_Register : Register.spec (GF := GF))
    (wp_CheckConfig : CheckConfig.spec (GF := GF))
    (wp_New : collector.New.spec (GF := GF))
    (wp_Report : collector.Collector.Report.spec (GF := GF))
    (wp_NewServer : net.rpc.NewServer.spec_owned (GF := GF) (hG := hG))
    (wp_SRegister : net.rpc.Server.Register.spec_fresh (GF := GF) (hG := hG))
    (wp_Listen : github_com.hashicorp.raft.examples.hraftnet.Listen.spec (GF := GF))
    (wp_Accept : net.rpc.Server.Accept.spec (GF := GF) (hG := hG)) :
    Collect.spec (GF := GF) := by
  intro P W v D dump hdump
  wp_start as ⟨#Hmu, Hun, #Henv, #Hd, %Htb, Hsh⟩
  wp_auto
  wp_apply (wp_WellFormed v D) $$ []
  · iframe #
  by_cases hwf : hraft_ant.wellFormed D
  rotate_left
  · rw [decide_eq_false hwf]
    wp_auto
    iapply HΦ
    ipureintro; exact hwf
  rw [decide_eq_true hwf]
  (try wp_auto)
  ispecialize Hsh $$ %hwf
  iunfold collShare at Hsh
  icases Hsh with ⟨%Hc, #Hlp, HG⟩
  obtain ⟨hlaws, hss⟩ := Hc
  -- the codec
  wp_apply +noauto wp_Register $$ [Hun] as #Hcs
  · iframe Hun; iframe #
  -- (helper sv) two counted steps' receipts and credits, for the collector's claim on the draw
  wp_pures
  wp_load
  wp_pure
  wp_pure
  wp_bind (App (Val (GoInstruction (FuncResolve _ _))) (Val _))
  iapply wp_go_step_receipt'
  case hv => exact isPanic_intoVal _
  inext
  iintro Hr1 Hlc1
  iapply wp_value'
  wp_pures
  wp_load
  wp_pure
  wp_pure
  wp_bind (App (Val (GoInstruction (FuncResolve _ _))) (Val _))
  iapply wp_go_step_receipt'
  case hv => exact isPanic_intoVal _
  inext
  iintro Hr2 Hlc2
  iapply wp_value'
  iapply fupd_wp
  iunfold drawClaim at HG
  imod HG $$ [Hlc1 Hlc2 Hr1 Hr2] with HG
  · iframe Hlc1 Hlc2
    iapply (receipt_add 1 1).2
    iframe Hr1 Hr2
  imodintro
  -- the collector
  ihave #Hk := Hd
  iunfold hraft_ant.deployRepr at Hk
  icases Hk with ⟨#Hkit, %Hcol⟩
  obtain ⟨hcol, -⟩ := Hcol
  iunfold hraft_dist.deployRepr at Hkit
  icases Hkit with ⟨#Hs, -⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hs
  rw [List.length_map] at Hls
  have hns := hwf.1.ns_le
  have hul : uint.Z v.Cluster'.Servers'.len = D.cluster.ns := by
    have h3 : ((sint.nat v.Cluster'.Servers'.len : Nat) : Int) = sint.Z v.Cluster'.Servers'.len :=
      Int.toNat_of_nonneg Hls.2
    have h4 : D.cluster.ns = sint.nat v.Cluster'.Servers'.len := Hls.1
    have : 0 ≤ sint.Z v.Cluster'.Servers'.len := Hls.2
    have : sint.Z v.Cluster'.Servers'.len = D.cluster.ns := by omega
    word
  have hnat : uint.nat v.Cluster'.Servers'.len = D.cluster.ns := by word
  (try wp_auto)
  wp_apply (wp_CheckConfig v D) $$ [] as %cp ⟨#Hcfg, %Hb⟩
  · iframe #; ipureintro; exact hwf
  (try wp_auto)
  wp_apply (wp_New P v.Cluster'.Servers'.len cp (hraft_ant.checkCfg D) dump) $$ [HG] as %s ⟨#Hcoll, %Hsnn⟩
  · iframe #
    rw [hnat]
    iframe HG
    ipureintro
    have h255 : hraft_dist.maxServers = 255 := rfl
    refine ⟨Hb, by omega, hdump⟩
  -- the net/rpc server and the collector registered
  wp_apply wp_NewServer as %srv ⟨%γs, %γo, #Hsrv, Hso⟩
  ihave #Hpc : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.collector $$ []
  · iPkgInit
  ihave HR := collRcv (collP P s) s (collSvc P) (collRcvLaws_of wp_Report P s) $$ []
  · isplitr; · ipureintro; exact Hsnn
    isplitr; · iexact Hcs
    unfold collP
    iframe #
    ipureintro; exact hlaws
  (try wp_auto)
  wp_apply (wp_SRegister srv γs γo ∅ antCodec (ptrI collector.Collector.ty s) (collSvc P) go!"Collector"
      (W8 67) go!"ollector" rfl (by decide)) $$ [Hso HR] as %e1 ⟨%He1, #Hreg, Hso⟩
  · iframe Hso; iframe #
    isplitr; · ipureintro; simp [GMap.mem_iff]
    iexact HR
  subst He1
  (try wp_auto)
  -- serve: `Listen` at the collector's address, `Accept` on a goroutine of its own
  rw [hcol]
  have haok : addrOk D.collector = true := hwf.2.2.1
  wp_apply (wp_Listen D.collector) as %lv ⟨%l, #Hli, Hnl, #Hla⟩
  · isplitr; · ipureintro; exact haok
    imodintro
    imod (net.rpc.rpcLisP_lis _ _ _ _) $$ Hlp with ⟨Ht, Hk⟩
    imodintro
    isplitl [Ht]
    · iapply (lisToks_addrOk _ haok).1 $$ Ht
    · iintro Ht
      iapply Hk
      iapply (lisToks_addrOk _ haok).2 $$ Ht
  iapply fupd_wp
  imod (lisInv_alloc ⊤ _ l D.collector true) $$ Hnl with #Hlinv
  imodintro
  ihave #Hon := netLisAt_on _ l _ $$ Hla
  (try wp_auto)
  wp_apply wp_fork $$ []
  · wp_apply (wp_Accept srv γs antCodec W D.collector lv l) $$ []
    · iframe #
      isplitr; · ipureintro; exact Htb
      isplitr; · iapply net.rpc.isServerO_any $$ Hsrv
      imodintro
      iintro %a ⟨%hok, %hacc⟩
      have ha : a = D.collector := ((lisAccepts_addrOk haok).1 hacc).symm
      subst ha
      isplitr
      · unfold net.rpc.rpcAddr
        iapply net.rpc.rpcLisP_addrOk _ _ _ _ haok $$ Hlp
      · unfold net.rpc.srvServes
        iintro !> %svc %S %HS
        have h := hss svc
        rw [HS] at h
        by_cases hc : svc = go!"Collector"
        · rw [if_pos hc] at h
          cases h
          subst hc
          iframe Hreg
          iapply collSvc_errOk
        · rw [if_neg hc] at h
          cases h
    itrivial
  (try wp_auto)
  wp_for
  wp_apply time.wp_Sleep
  wp_for_post
  iframe

end proof

end github_com.hashicorp.raft.examples.antithesis

end Perennial
