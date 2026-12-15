/-
Proof of `Spec/google_golang_org/grpc/serverTransportStream__SendHeader.lean` over the model's body (#81
stage A11): `hdrMu` locked with a deferred unlock (`srvHdrLk`), `getState` (any state), `streamContextErr`,
grpc's `errIllegalHeaderWrite` (its package fact), `md.Len()` of the `nil` `md` (`0`: the header stays `nil`),
`writeHeaderLocked`, and on its `connectionError` the type assertion and `status.Error(codes.Unavailable, …)`.
-/
module

public import Spec.google_golang_org.grpc.serverTransportStream__SendHeader
public import Spec.google_golang_org.grpc.serverTransportStream__writeHeaderLocked
public import Spec.google_golang_org.grpc.serverTransportStream__getState
public import Spec.google_golang_org.grpc.serverTransportStream__streamContextErr
public import Spec.google_golang_org.grpc.metadata.MD__Len
public import Spec.google_golang_org.grpc.status.Error
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net go_etcd_io.etcd.cache.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.serverTransportStream.SendHeader.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_getState : grpc.serverTransportStream.getState.spec (GF := GF) (hG := hG))
    (wp_streamContextErr : grpc.serverTransportStream.streamContextErr.spec (GF := GF) (hG := hG))
    (wp_Len : metadata.MD.Len.spec (GF := GF) (hG := hG))
    (wp_writeHeaderLocked : grpc.serverTransportStream.writeHeaderLocked.spec (GF := GF) (hG := hG))
    (wp_Error : status.Error.spec (GF := GF) (hG := hG)) :
    grpc.serverTransportStream.SendHeader.spec (GF := GF) (hG := hG) := by
  intro s t Svc Ps sc γ csub ci cd dq Q
  wp_start as ⟨#Hsh, #Hmu, Hst, #Ht, Hcs, Hsc, Hctx, #Hci, #Hsok, Hupd⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcInit (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%eI, #HeI, %HeIok⟩, -⟩
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold srvHdrLk at HR
  icases HR with ⟨%hs, Hhd, Htr, Hhs⟩
  (try wp_auto)
  wp_apply (wp_getState s) $$ [] as %st
  · iframe #
  iintro -
  (try wp_auto)
  by_cases hdone : st = W32 3
  · -- the stream is done: `streamContextErr`
    simp only [hdone, decide_true]
    (try wp_auto)
    wp_apply (wp_streamContextErr s t Svc Ps sc γ ci cd dq dq) $$ [Hst Hctx] as %e ⟨Hst, Hctx, %He, -⟩
    · iframe #
      iframe
    (try wp_auto)
    wp_apply wp_Unlock $$ [$Hmu $Hlk Hhd Htr Hhs]
    · inext
      iunfold srvHdrLk
      iexists hs
      iframe
    (try wp_auto)
    iapply HΦ
    iframe
    isplitl []
    · ipureintro; right; exact He
    iright
    iframe Hupd
    ipureintro
    rcases He with ⟨d, rfl⟩ | ⟨l, rfl⟩ <;> (intro h; cases h)
  simp only [hdone, decide_false]
  (try wp_auto)
  cases hs
  · -- the header was not sent: mark it, `md.Len()` is `0`, `writeHeaderLocked`
    (try wp_auto)
    wp_apply (wp_Len md_ptr (DFrac.own 1) map.nil ∅ (DFrac.own 1)) $$ [md] as md
    · iframe
      ileft; ipureintro; exact ⟨rfl, rfl⟩
    rw [GMap.map_size_empty]
    (try wp_auto)
    wp_apply (wp_writeHeaderLocked s t Svc Ps sc γ csub ci cd dq (DFrac.own 1) Q)
      $$ [Hst Hcs Hsc Hhd Hctx Hupd] as %err ⟨Hst, Hcs, Hsc, Hhd, Hctx, Hf, %Herr⟩
    · iframe #
      iframe
    rcases Herr with rfl | ⟨d, rfl⟩
    · (try wp_auto)
      wp_apply wp_Unlock $$ [$Hmu $Hlk Hhd Htr Hhs]
      · inext
        iunfold srvHdrLk
        iexists true
        iframe
      (try wp_auto)
      iapply HΦ
      iframe
      ipureintro; left; rfl
    · (try wp_auto)
      wp_apply (wp_Error (W32 14) d) as %e ⟨%Hne, -, -, %Hty, %Hl, -, -⟩
      · ipureintro; simp only [google_golang_org.grpc.codes.OK]
        exact fun h => absurd (go.intoVal_inj h) (by decide)
      (try wp_auto)
      wp_apply wp_Unlock $$ [$Hmu $Hlk Hhd Htr Hhs]
      · inext
        iunfold srvHdrLk
        iexists true
        iframe
      (try wp_auto)
      iapply HΦ
      iframe
      ipureintro; right; exact srvEndErr_of_statusErr e Hne Hty Hl
  · -- the header was sent: `errIllegalHeaderWrite`
    (try wp_auto)
    wp_apply wp_Unlock $$ [$Hmu $Hlk Hhd Htr Hhs]
    · inext
      iunfold srvHdrLk
      iexists true
      iframe
    (try wp_auto)
    obtain ⟨Hne, -, Hty⟩ := HeIok
    iapply HΦ
    iframe
    isplitl []
    · ipureintro; right
      exact srvEndErr_of_statusErr eI Hne (fun ii h => (Hty ii h).1) (fun ii h => (Hty ii h).2)
    iright
    iframe Hupd
    ipureintro; exact Hne

end proof

end EtcdGrove
end Perennial
