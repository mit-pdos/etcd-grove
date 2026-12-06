/-
Lean-first (no Rocq counterpart).

The proof of `dial`: `DialTimeout` until it succeeds (`dial_rdl_au` with the address's protocol);
the connection's end, fresh, with its read deadline unset, is `dialed`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dial
public import Net.Spec.net.DialTimeout
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.net.wire.Pkg
public import Net.Proof.net.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)
open Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

theorem dial.wp_proof (wp_DialTimeout : net.DialTimeout.spec (GF := GF) (hG := hG)) :
    dial.spec (GF := GF) (hG := hG) := by
  intro d
  wp_start as #Ha
  ihave #Hpoll : (isPkgInit (PROP := IProp GF) pkg_id.internal.poll) $$ []
  · iPkgInit
  ihave ⟨%ed, #Hed⟩ := github_com.mit_pdos.etcd_grove.examples.net.wire.ed_of_poll $$ Hpoll
  ihave #Hnet : (isPkgInit (PROP := IProp GF) pkg_id.net) $$ []
  · iPkgInit
  ihave #Hi : net.isInit $$ []
  · with_unfolding_all iapply isPkgInit_access (PROP := IProp GF) pkg_id.net $$ Hnet
  icases Hi with ⟨-, -, %p, #Het⟩
  unfold etcdapiAddr
  icases Ha with ⟨#Hap, #Hslots⟩
  ihave %Hok := addrTok_ok d.Server' $$ [Hap]
  · iapply addrProto_tok $$ Hap
  wp_auto
  wp_for
  wp_apply wp_DialTimeout go!"tcp" net.tcpNet_tcp d.Server' _ _ ed iprop(True)
      (fun cn => iprop(connEnd (Gg := hG.goose_globalGS) cn false reqP ansP [] [] ∗
        connFresh (Gg := hG.goose_globalGS) cn false ∗
        rdlTok (Gg := hG.goose_globalGS) cn false false)) $$ []
    as %c %err (⟨%Herr, %cn, #Hc, ⟨Hend, Hfresh, Hrdl⟩⟩ | ⟨-, %x, %e, -, #Herr, -⟩)
  · (try iframe Hnet)
    iframe Het Hed
    isplitr
    · ipureintro; exact Hok
    isplit
    · itrivial
    · iapply dial_rdl_au d.Server' reqP ansP $$ Hap
  · subst Herr
    wp_auto
    wp_for_post
    iapply HΦ
    unfold dialed
    iexists cn
    iframe
    iexact Hc
  · ihave %Hpe : ⌜∃ pe : Loc, err = interface.mkOk (go.GoType.PointerType net.OpError.ty) #pe⌝ $$ [Herr]
    · unfold net.opErr
      icases Herr with ⟨%pe, %nw, %h, -⟩
      ipureintro; exact ⟨pe, h.1⟩
    obtain ⟨pe, rfl⟩ := Hpe
    simp only [interface.mkOk]
    wp_auto
    wp_for_post
    iframe

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
