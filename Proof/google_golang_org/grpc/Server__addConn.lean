/-
The proof of `grpc.Server.addConn` (`Spec/google_golang_org/grpc/Server__addConn.lean`): under `s.mu`
(the overlay's fields, `srvMu_take`/`srvMu_give`), the connection `st` closed on a stopped server
(`errors.New`'s error has an `Error` method: `fmt.stringMethodSpec`); else drained if the server
drains, and inserted in its address's map, made (empty) when the address has none.
-/
module

public import Spec.google_golang_org.grpc.Server__addConn
public import Spec.google_golang_org.grpc.serverTransport__Close
public import Spec.google_golang_org.grpc.serverTransport__Drain
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Spec.errors.New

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

/-- The connections' inner map after `st` is inserted: `st`'s fact, and the others'. -/
theorem srvConns_insert (M : GMap Loc Bool) (st : Loc) :
    srvConnOk (GF := GF) st ∗ ([∗map] k ↦ _b ∈ M, srvConnOk (GF := GF) k) ⊢
      [∗map] k ↦ _b ∈ (<[st := true]> M), srvConnOk (GF := GF) k := by
  iintro ⟨#Hst, Hin⟩
  iapply (BigSepM.bigSepM_insert_delete).2
  isplitl []
  · iexact Hst
  iapply (BigSepM.bigSepM_subseteq (Φ := fun k (_ : Bool) => srvConnOk (GF := GF) k)
    (m₁ := M) (m₂ := GMap.delete st M)
    (Iris.Std.LawfulPartialMap.delete_subset_self (m := M) (i := st))) $$ Hin

theorem grpc.Server.addConn.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_New : _root_.Perennial.errors.New.spec (GF := GF) (hG := hG))
    (wp_Close : grpc.serverTransport.Close.spec (GF := GF) (hG := hG))
    (wp_Drain : grpc.serverTransport.Drain.spec (GF := GF) (hG := hG)) :
    grpc.Server.addConn.spec (GF := GF) (hG := hG) := by
  intro gs L addr st
  wp_start as ⟨#Hov, #Hst⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold srvMuOverlay at Hov
  icases Hov with ⟨%γm, #Hmu, #Hinv, -⟩
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, -⟩
  imod srvMu_take γm gs L $$ Hinv Hlk with Hw
  iunfold srvMuW at Hw
  icases Hw with ⟨%cm, %dr, >Hc, Hcs, >Hdr, HL⟩
  iunfold srvConnsOk at Hcs
  icases Hcs with (>%Hnil | ⟨%Mc, >HMc, Hb⟩)
  · -- stopped: `s.conns` is `nil`; `st` is closed
    have hn : cm = map.nil := Hnil
    subst hn
    (try wp_auto)
    wp_apply wp_New as %e ⟨%Hpe, #Herr⟩
    ihave #Hsm : _root_.Perennial.fmt.stringMethodSpec e go!"Error" $$ []
    · rw [_root_.Perennial.fmt.stringMethodSpec_unfold]
      imodintro
      iintro %Q HQ
      iapply Herr
      inext
      iapply HQ
    iunfold srvConnOk at Hst
    icases Hst with ⟨%Svc, %Ps, %sc, %γ, #Ht⟩
    (try wp_auto)
    wp_apply wp_Close $$ [$Ht $Hsm]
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
  · ihave %Hcnn := ownMap_not_nil cm Mc (DFrac.own 1) $$ HMc
    (try wp_auto)
    wp_if_destruct
    · exfalso; exact Hcnn rfl
    (try wp_auto)
    -- `if s.drain { st.Drain("") }`, then the rest on both paths
    iunfold srvConnOk at Hst
    icases Hst with ⟨%Svc, %Ps, %sc, %γ, #Ht⟩
    wp_if_destruct
    all_goals (try wp_auto)
    all_goals (try (wp_apply wp_Drain $$ [$Ht]))
    all_goals
      (try wp_auto)
      wp_apply (wp_map_lookup1 (K := GoString) (V := Loc) go.string
        (go.GoType.MapType (go.GoType.PointerType google_golang_org.grpc.serverTransport.ty) go.bool)
        cm Mc addr) $$ HMc as HMc
      cases hk : Mc !! addr with
      | none =>
        try simp only [Option.getD_none]
        (try wp_auto)
        wp_apply (wp_map_make1 (K := Loc) (V := Bool)
          (t := go.GoType.MapType (go.GoType.PointerType google_golang_org.grpc.serverTransport.ty)
            go.bool)
          (go.GoType.PointerType google_golang_org.grpc.serverTransport.ty) go.bool) as %m HM
        (try wp_auto)
        wp_apply (wp_mapInsert go.string cm Mc addr m) $$ HMc as HMc
        (try wp_auto)
        wp_apply (wp_map_lookup1 (K := GoString) (V := Loc) go.string
          (go.GoType.MapType (go.GoType.PointerType google_golang_org.grpc.serverTransport.ty)
            go.bool) cm (<[addr := m]> Mc) addr) $$ HMc as HMc
        try simp only [GMap.lookup_insert, Option.getD_some]
        (try wp_auto)
        wp_apply (wp_mapInsert (go.GoType.PointerType google_golang_org.grpc.serverTransport.ty)
          m (∅ : GMap Loc Bool) st true) $$ HM as HM
        (try wp_auto)
        imod srvMu_give γm gs L $$ Hinv [Hc Hdr HL HMc Hb HM] with Hlk
        · inext
          iunfold srvMuW
          iexists cm
          iframe
          iunfold srvConnsOk
          iright
          iexists <[addr := m]> Mc
          iframe
          have hn : get? Mc addr = none := hk
          iapply (BigSepM.bigSepM_insert hn).2
          iframe
          iapply srvConns_insert
          iframe
          isplitl []
          · iunfold srvConnOk; iexists Svc, Ps, sc, γ; iexact Ht
          iapply (BigSepM.bigSepM_empty_intro (P := (iprop(True) : IProp GF)))
          itrivial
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
        wp_apply (wp_map_lookup1 (K := GoString) (V := Loc) go.string
          (go.GoType.MapType (go.GoType.PointerType google_golang_org.grpc.serverTransport.ty)
            go.bool) cm Mc addr) $$ HMc as HMc
        rw [hk]
        try simp only [Option.getD_some]
        (try wp_auto)
        wp_apply (wp_mapInsert (go.GoType.PointerType google_golang_org.grpc.serverTransport.ty)
          m M st true) $$ HM as HM
        (try wp_auto)
        imod srvMu_give γm gs L $$ Hinv [Hc Hdr HL HMc Hrest HM Hin] with Hlk
        · inext
          iunfold srvMuW
          iexists cm
          iframe
          iunfold srvConnsOk
          iright
          iexists Mc
          iframe
          iapply (BigSepM.bigSepM_delete hsl).2
          iframe
          iapply srvConns_insert
          iframe
          iunfold srvConnOk; iexists Svc, Ps, sc, γ; iexact Ht
        wp_apply wp_Unlock $$ [$Hmu $Hlk]
        · itrivial
        (try wp_auto)
        iapply HΦ
        itrivial

end proof

end EtcdGrove
end Perennial
