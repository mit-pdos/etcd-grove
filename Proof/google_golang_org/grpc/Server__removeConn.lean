/-
The proof of `grpc.Server.removeConn` (`Spec/google_golang_org/grpc/Server__removeConn.lean`): under
`s.mu` (the overlay's fields, `srvMu_take`/`srvMu_give`), the delete from the address's map of
connections (and of the address's entry once it is empty: the entry's map is then dropped), and the
`Broadcast` on `s.cv`; nothing on a stopped server or an address with no entry.
-/
module

public import Spec.google_golang_org.grpc.Server__removeConn
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Spec.sync.Cond__Broadcast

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
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.Server.removeConn.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_Broadcast : sync.Cond.Broadcast.spec (GF := GF) (hG := hG)) :
    grpc.Server.removeConn.spec (GF := GF) (hG := hG) := by
  intro gs L addr st
  wp_start as #Hov
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold srvMuOverlay at Hov
  icases Hov with ⟨%γm, #Hmu, #Hinv, %cv, #Hcv, #Hcond⟩
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, -⟩
  imod srvMu_take γm gs L $$ Hinv Hlk with Hw
  iunfold srvMuW at Hw
  icases Hw with ⟨%cm, %dr, >Hc, Hcs, Hdr, HL⟩
  iunfold srvConnsOk at Hcs
  icases Hcs with (>%Hnil | ⟨%Mc, >HMc, Hb⟩)
  · -- stopped: `s.conns` is `nil`
    have hn : cm = map.nil := Hnil
    subst hn
    (try wp_auto)
    imod srvMu_give γm gs L $$ Hinv [Hc Hdr HL] with Hlk
    · inext
      iunfold srvMuW
      iexists map.nil, dr
      iframe
      iunfold srvConnsOk
      ileft; ipureintro; rfl
    wp_apply wp_Unlock $$ [$Hmu $Hlk]
    · itrivial
    (try wp_auto)
    iapply HΦ
    itrivial
  · (try wp_auto)
    (try wp_auto)
    wp_apply (wp_map_lookup1 (K := GoString) (V := Loc) go.string
      (go.GoType.MapType (go.GoType.PointerType google_golang_org.grpc.serverTransport.ty) go.bool)
      cm Mc addr) $$ HMc as HMc
    cases hk : Mc !! addr with
    | none =>
      try simp only [Option.getD_none]
      (try wp_auto)
      imod srvMu_give γm gs L $$ Hinv [Hc Hdr HL HMc Hb] with Hlk
      · inext
        iunfold srvMuW
        iexists cm, dr
        iframe
        iunfold srvConnsOk
        iright
        iexists Mc
        iframe
      wp_apply wp_Unlock $$ [$Hmu $Hlk]
      · itrivial
      (try wp_auto)
      iapply HΦ
      itrivial
    | some m =>
      try simp only [Option.getD_some]
      have hsl : get? Mc addr = some m := hk
      icases (BigSepM.bigSepM_delete hsl).1 $$ Hb with ⟨Hm, Hrest⟩
      icases Hm with ⟨%M, HM, Hin⟩
      ihave %Hmnn := ownMap_not_nil m M (DFrac.own 1) $$ HM
      (try wp_auto)
      wp_if_destruct
      · exfalso; exact Hmnn rfl
      (try wp_auto)
      wp_apply (wp_mapDelete_underlying (K := Loc) (V := Bool)
        (t := go.GoType.MapType (go.GoType.PointerType google_golang_org.grpc.serverTransport.ty)
          go.bool) m M st) $$ HM as HM
      (try wp_auto)
      wp_apply (wp_map_len (K := Loc) (V := Bool)
        (t := go.GoType.MapType (go.GoType.PointerType google_golang_org.grpc.serverTransport.ty)
          go.bool) m (GMap.delete st M) (DFrac.own 1)) $$ HM as HM
      (try wp_auto)
      wp_if_destruct
      · -- the address's last connection: its entry goes too
        (try wp_auto)
        wp_apply (wp_mapDelete_underlying (K := GoString) (V := Loc)
          (t := go.GoType.MapType go.string
            (go.GoType.MapType (go.GoType.PointerType google_golang_org.grpc.serverTransport.ty)
              go.bool)) cm Mc addr) $$ HMc as HMc
        (try wp_auto)
        wp_apply wp_Broadcast $$ [$Hcond]
        (try wp_auto)
        imod srvMu_give γm gs L $$ Hinv [Hc Hdr HL HMc Hrest] with Hlk
        · inext
          iunfold srvMuW
          iexists cm, dr
          iframe
          iunfold srvConnsOk
          iright
          iexists GMap.delete addr Mc
          iframe
        wp_apply wp_Unlock $$ [$Hmu $Hlk]
        · itrivial
        (try wp_auto)
        iapply HΦ
        itrivial
      · (try wp_auto)
        wp_apply wp_Broadcast $$ [$Hcond]
        (try wp_auto)
        imod srvMu_give γm gs L $$ Hinv [Hc Hdr HL HMc Hrest HM Hin] with Hlk
        · inext
          iunfold srvMuW
          iexists cm, dr
          iframe
          iunfold srvConnsOk
          iright
          iexists Mc
          iframe
          iapply (BigSepM.bigSepM_delete hsl).2
          isplitl [HM Hin]
          · iexists GMap.delete st M
            iframe
            iapply (BigSepM.bigSepM_subseteq (Φ := fun k (_ : Bool) => srvConnOk (GF := GF) k)
              (m₁ := M) (m₂ := GMap.delete st M)
              (Iris.Std.LawfulPartialMap.delete_subset_self (m := M) (i := st))) $$ Hin
          · iexact Hrest
        wp_apply wp_Unlock $$ [$Hmu $Hlk]
        · itrivial
        (try wp_auto)
        iapply HΦ
        itrivial

end proof

end EtcdGrove
end Perennial
