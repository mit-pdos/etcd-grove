/- Lean-first (no Rocq counterpart).

The proof of `TCPTransport.returnConn.spec`: the connection's `used` time set, then under
`poolLock` either closed (the transport is shut down) or appended to its host's slice of the pool.
-/
module

public import Chord.Spec.github_com.armon.go_chord.TCPTransport__returnConn
public import Chord.Proof.github_com.armon.go_chord.NetErr
public import Perennial.Spec.time.Now
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Spec.sync.atomic.LoadInt32
public import Net.Spec.net.EmbeddedConn__Close
import all Chord.Proof.github_com.armon.go_chord.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.Std Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem TCPTransport.returnConn.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (wp_Now : time.Now.spec (GF := GF) (hG := hG))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_Close : net.conn.Close.spec (GF := GF) (hG := hG)) :
    TCPTransport.returnConn.spec (GF := GF) (hG := hG) := by
  intro ok t host o
  wp_start as ⟨#Hout, Hpc⟩
  iunfold isTCPOut at Hout
  icases Hout with ⟨%sock, %tmo, %mi, #Hsock, #Htmo, #Hmi, #Hshut, #Hmu, #Hnet, %Hsmall⟩
  iunfold pooledConn at Hpc
  icases Hpc with ⟨%cs, %used, %cn, %la, %ra, %qs, %rs, Ho, #Hc, Hsend, Hrecv, %Hqr⟩
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  imod machineClockLb_min with #Hclk
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply (wp_Now _) $$ [Hclk] as %now -
  · iframe Hclk
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock $$ [Hmu] as ⟨Hlk, Hpool⟩
  · iframe Hmu
  (try wp_auto)
  wp_apply wp_LoadInt32
  iinv Hshut with ⟨%x, >Hx⟩ Hcl
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists x
  iframe Hx
  iintro Hx
  imod Hmask
  imod Hcl $$ [Hx] with -
  · inext; iexists x; iexact Hx
  imodintro
  wp_auto
  wp_if_destruct
  · -- shut down: close the connection
    ihave #Hci := sendTok_connIs $$ Hsend
    wp_apply wp_Close cs cn false host la ra (fun _ => iprop(True))
      $$ [] as %err -
    · iframe Hc
      iapply close_true cn false $$ Hci
    wp_apply wp_Unlock $$ [Hlk Hpool]
    · iframe Hmu Hlk Hpool
    (try wp_auto)
    iapply HΦ
    itrivial
  (try wp_auto)
  iunfold poolInv at Hpool
  icases Hpool with ⟨%pm, %mv, Hpf, Hpm, Hconns⟩
  wp_auto
  wp_apply (wp_map_lookup2 (K := GoString) (V := GoSlice) go.string
    (go.GoType.SliceType (go.GoType.PointerType tcpOutConn.ty)) pm mv host) $$ [Hpm] as Hpm
  · iexact Hpm
  -- the host's pooled connections, out of the map (none: the nil slice)
  ihave Hhost : (∃ cs0 : List Loc, (mv !! host).getD (_root_.Perennial.zero_val GoSlice) ↦* cs0 ∗
      ownSliceCap Loc ((mv !! host).getD (_root_.Perennial.zero_val GoSlice)) (DFrac.own 1) ∗
      [∗list] o ∈ cs0, pooledConn ok host o) ∗
      ([∗map] h ↦ sl ∈ GMap.delete host mv, ∃ cs : List Loc, sl ↦* cs ∗
        ownSliceCap Loc sl (DFrac.own 1) ∗ [∗list] o ∈ cs, pooledConn ok h o) $$ [Hconns]
  · cases hk : mv !! host with
    | none =>
      isplitr [Hconns]
      · iexists []
        simp only [Option.getD_none]
        isplitr
        · iapply ownSlice_nil
        isplitr
        · iapply ownSliceCap_nil
        iapply BigSepL.bigSepL_nil.2
        itrivial
      iapply (BigSepM.bigSepM_subseteq (m₁ := mv) (m₂ := GMap.delete host mv)
        (Iris.Std.LawfulPartialMap.delete_subset_self (m := mv) (i := host))) $$ Hconns
    | some sl =>
      have hsl : get? mv host = some sl := hk
      icases (BigSepM.bigSepM_delete hsl).1 $$ Hconns with ⟨Hm, Hrest⟩
      simp only [Option.getD_some]
      iframe Hm Hrest
  icases Hhost with ⟨⟨%cs0, Hl, Hlc, Hcs0⟩, Hrest⟩
  (try wp_auto)
  wp_apply wp_slice_literal (V := Loc) [o]
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨Hosl, -⟩
  wp_apply (wp_slice_append _ cs0 _ [o] (DFrac.own 1)) $$ [Hl Hlc Hosl] as %sl' ⟨Hl, Hlc, -⟩
  · iframe Hl Hlc Hosl
  (try wp_auto)
  wp_apply (wp_mapInsert go.string pm mv host sl') $$ Hpm as Hpm
  (try wp_auto)
  wp_apply wp_Unlock $$ [Hlk Hpf Hpm Hcs0 Hrest Hl Hlc Ho Hsend Hrecv]
  · iframe Hmu Hlk
    inext
    iunfold poolInv
    iexists pm, <[host := sl']> mv
    iframe Hpf Hpm
    iapply (BigSepM.bigSepM_insert_delete).2
    iframe Hrest
    iexists cs0 ++ [o]
    iframe Hl Hlc
    iapply BigSepL.bigSepL_snoc.2
    iframe Hcs0
    iunfold pooledConn
    iexists cs, now, cn, la, ra, qs, rs
    iframe Ho Hc Hsend Hrecv
    ipureintro; exact Hqr
  (try wp_auto)
  iapply HΦ
  itrivial

end proof

end github_com.armon.go_chord

end Perennial
