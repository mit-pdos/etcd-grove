/-
The proof of `grpc.ccResolverWrapper.eagerDial`
(`Spec/google_golang_org/grpc/ccResolverWrapper__eagerDial.lean`): each round dials with `dialAddr`'s spec
(the address's protocols admit the preface: `ccDialOk`, from `ccrDialOk`), closes a connection it made
(`Conn.Close`, `close_au`, its result ignored), then stops or, at the model's choice, reads `closed` under
the wrapper's mutex and goes round again unless it is set.
-/
module

public import Spec.google_golang_org.grpc.ccResolverWrapper__eagerDial
public import Spec.google_golang_org.grpc.ClientConn__dialAddr
public import Spec.google_golang_org.grpc.modelChoose
public import Net.Spec.net.Conn__Close
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]
variable [net.Assumptions]
variable [π : NetProtoGS]

theorem grpc.ccResolverWrapper.eagerDial.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_dialAddr : grpc.ClientConn.dialAddr.spec (GF := GF) (hG := hG))
    (wp_Close : net.Conn.Close.spec (GF := GF) (hG := hG))
    (wp_modelChoose : grpc.modelChoose.spec (GF := GF) (hG := hG)) :
    grpc.ccResolverWrapper.eagerDial.spec (GF := GF) (hG := hG) := by
  intro ccr cc addrs a
  wp_start as ⟨#Hccr, #Hdok, %Ha⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold ccrOk at Hccr
  icases Hccr with ⟨#Hcc, #Hmu⟩
  iunfold ccrDialOk at Hdok
  icases Hdok with ⟨%γ, %ics, %dopts, %Ok, #Hcore, #Hall⟩
  ihave #Hd := ccDialOk_of_mem addrs a.Addr' Ha.1 $$ Hall
  iunfold ccDialOk at Hd
  icases Hd with ⟨%Pc, %Ps, #Hap, #Hpre⟩
  try wp_auto
  ihave IH : iprop("ccr" ∷ ccr_ptr ↦ ccr ∗ "addr" ∷ addr_ptr ↦ a) $$ [ccr addr]
  · simp only [named]; iframe
  wp_for IH
  wp_apply wp_dialAddr cc γ addrs ics dopts Ok a Pc Ps $$ [] as %c %ai %err Hres
  · iframe #
    ipureintro; exact Ha
  icases Hres with (⟨%Hea, %cn, #Hc, -, Hsend, -, -⟩ | %Hfail)
  · obtain ⟨rfl, -⟩ := Hea
    try wp_auto
    ihave #Hcis := sendTok_connIs cn false Pc clientPrefaceBytes $$ Hsend
    iunfold net.isConn at Hc
    icases Hc with ⟨%t, %la, %ra, %hc, #Hca⟩
    rw [hc]
    try wp_auto
    wp_apply wp_Close t cn false a.Addr' la ra (fun _ => iprop(True)) $$ [] as %cerr -
    · iframe Hca
      imod close_au cn false $$ Hcis with ⟨%st, %dd, Hst, Hdd, Hcl⟩
      imodintro
      iexists st, dd
      iframe Hst Hdd
      iintro %r' %st' %d' %Hd Hst Hdd
      imod Hcl $$ %r' %st' %d' %Hd Hst Hdd with -
      imodintro
      itrivial
    try wp_auto
    wp_apply wp_modelChoose as %b -
    cases b
    · try wp_auto
      wp_for_post
      iapply HΦ; itrivial
    try wp_auto
    icases Hmu with ⟨%γHmu, #Hmu⟩
    wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
    iunfold ccrLockInv at HR
    icases HR with ⟨%closed, %sl0, %ads0, %e0, %ch, %γc, Hclosed, Haddrs, Hsl0, Hcap0, %Hads0, Herr,
      Hnotify, Hbc⟩
    try wp_auto
    wp_apply wp_Unlock $$ [$Hmu $Hlk Hclosed Haddrs Hsl0 Hcap0 Herr Hnotify Hbc]
    · inext; iunfold ccrLockInv; iexists closed, sl0, ads0, e0, ch, γc; iframe; ipureintro; exact Hads0
    try wp_auto
    wp_if_destruct
    · wp_for_post
      simp only [named]; iframe
    · wp_for_post
      iapply HΦ; itrivial
  · obtain ⟨-, -, d, rfl⟩ := Hfail
    try wp_auto
    wp_apply wp_modelChoose as %b -
    cases b
    · try wp_auto
      wp_for_post
      iapply HΦ; itrivial
    try wp_auto
    icases Hmu with ⟨%γHmu, #Hmu⟩
    wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
    iunfold ccrLockInv at HR
    icases HR with ⟨%closed, %sl0, %ads0, %e0, %ch, %γc, Hclosed, Haddrs, Hsl0, Hcap0, %Hads0, Herr,
      Hnotify, Hbc⟩
    try wp_auto
    wp_apply wp_Unlock $$ [$Hmu $Hlk Hclosed Haddrs Hsl0 Hcap0 Herr Hnotify Hbc]
    · inext; iunfold ccrLockInv; iexists closed, sl0, ads0, e0, ch, γc; iframe; ipureintro; exact Hads0
    try wp_auto
    wp_if_destruct
    · wp_for_post
      simp only [named]; iframe
    · wp_for_post
      iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
