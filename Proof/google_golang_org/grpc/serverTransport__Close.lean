/-
The proof of `grpc.serverTransport.Close` (`Spec/google_golang_org/grpc/serverTransport__Close.lean`):
under `t.mu`, the first call sets `closed` and closes the `done` broadcast channel (the lock invariant
then holds it closed); the connection's `Close` (`close_au`); the stream's end through `closeStream`,
its error a `connectionError` (`srvEndErr`).
-/
module

public import Spec.google_golang_org.grpc.serverTransport__Close
public import Spec.google_golang_org.grpc.serverTransportStream__closeStream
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
variable [π : NetProtoGS] [σs : NetSlotGS]
variable [package_sem : google_golang_org.grpc.Assumptions] [net_sem : net.Assumptions]

theorem grpc.serverTransport.Close.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_ConnClose : net.Conn.Close.spec (GF := GF) (hG := hG))
    (wp_closeStream : grpc.serverTransportStream.closeStream.spec (GF := GF) (hG := hG)) :
    grpc.serverTransport.Close.spec (GF := GF) (hG := hG) := by
  intro t Svc Ps sc γ ei
  wp_start as ⟨#Ht, #HE⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold srvTransIs at Ht
  icases Ht with ⟨%dch, %γd, #Hconn, #Hca, #Hcis, -, -, -, #Hdone, -, -, #Hmu, -⟩
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold srvConnLk at HR
  icases HR with ⟨%dr, %cl, %sp, Hdr, Hcl, Hsp, Hγ, Hbc, #Hs⟩
  (try wp_auto)
  cases cl with
  | true =>
    (try wp_auto)
    wp_apply wp_Unlock $$ [$Hmu $Hlk Hdr Hcl Hsp Hγ Hbc]
    · inext
      iunfold srvConnLk
      iexists dr, true, sp
      iframe
      iexact Hs
    (try wp_auto)
    iapply HΦ
    itrivial
  | false =>
    (try wp_auto)
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_apply wp_broadcast_chan_close dch γd iprop(True) $$ [Hbc] as Hbc
    · iframe Hbc
      imodintro; itrivial
    (try wp_auto)
    wp_apply wp_Unlock $$ [$Hmu $Hlk Hdr Hcl Hsp Hγ Hbc]
    · inext
      iunfold srvConnLk
      iexists dr, true, sp
      iframe
      iexact Hs
    (try wp_auto)
    wp_apply wp_ConnClose sc.c sc.cn true sc.a sc.la sc.ra
        (fun _ => endClosedLb (Gg := hG.goose_globalGS) sc.cn true) $$ [] as %cerr -
    · iframe Hca
      imod close_closed_au (Gg := hG.goose_globalGS) sc.cn true $$ Hcis with ⟨%st, %d, Hend, Hdir, Hk⟩
      imodintro
      iexists st, d
      iframe Hend Hdir
      iintro %cres %st' %d' %hco Hend Hdir
      imod Hk $$ %cres %st' %d' %hco Hend Hdir with ⟨-, Hc⟩
      imodintro
      iexact Hc
    (try wp_auto)
    by_cases hsp : sp = Loc.null
    · subst hsp
      (try wp_auto)
      iapply HΦ
      itrivial
    · icases Hs with (%hn | #HsH)
      · exact absurd hn hsp
      simp only [hsp, decide_false]
      (try wp_auto)
      iunfold _root_.Perennial.fmt.stringMethodSpec at HE
      wp_apply HE as %emsg
      (try wp_auto)
      wp_apply wp_closeStream $$ []
      · iframe HsH
        ipureintro; exact .inl ⟨emsg, rfl⟩
      (try wp_auto)
      iapply HΦ
      itrivial

end proof

end EtcdGrove
end Perennial
