/- Lean-first (no Rocq counterpart).

The proof of `LocalTransport.get.spec`: `vn.String()`, then a read lock borrowed from the reader
pool (`rwPool ltPoolN`) with the thread's token, the map `local` read, the read lock and the
token given back (in the deferred `RUnlock`).
-/
module

public import Chord.Spec.github_com.armon.go_chord.LocalTransport__get
public import Chord.Spec.github_com.armon.go_chord.Vnode__String
public import Chord.Proof.github_com.armon.go_chord.Defs
public import Perennial.Proof.sync.RWMutexThreads
import all Chord.Proof.github_com.armon.go_chord.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem LocalTransport.get.wp_proof
    (wp_String : Vnode.String.spec (GF := GF) (hG := hG))
    (wp_RLock : sync.rwmutex.RWMutex.RLock.spec (GF := GF) (hG := hG))
    (wp_RUnlock : sync.rwmutex.RWMutex.RUnlock.spec (GF := GF) (hG := hG)) :
    LocalTransport.get.spec (GF := GF) (hG := hG) := by
  intro ok r lt t vn
  wp_start as ⟨#Hlt, #Hvn, Htok⟩
  ihave #Hlt' : isLocalTr ok r lt t $$ [Hlt]
  · iexact Hlt
  iunfold isLocalTr at Hlt'
  icases Hlt' with ⟨%lm, #Hrem, #Hlm, #Hout, #Hrw⟩
  iunfold rwPool at Hrw
  icases Hrw with ⟨#Hguard, %γp, #Hpool⟩
  ihave #Hout' : isTCPOut ok t $$ [Hout]
  · iexact Hout
  iunfold isTCPOut at Hout'
  icases Hout' with ⟨%sock, %tmo, %mi, -, -, -, -, -, -, %Hsmall⟩
  iunfold vnodePtr at Hvn
  icases Hvn with ⟨%vv, %id, %Hnn, #Hvv, #Hid, %Hok⟩
  have hsz := Hsmall _ Hok
  simp only at hsz
  wp_auto_lc 2
  imod threadPool.borrow_lc ltPoolN γp _ ⊤ (fun _ _ => CoPset.mem_full) $$ [$Hlc1 $Hpool $Htok]
    with ⟨Hown, Hloan⟩
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply wp_String vn vv id (by omega) as %key -
  · iframe Hvv Hid
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_apply (sync.RWMutex.wp_RLock_of wp_RLock _ _) $$ [$Hown] as ⟨Hrl, HP⟩
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc2 HP with HP
  iunfold ltLockP at HP
  icases HP with ⟨%host, %mv, Hh, Hm, #He⟩
  wp_apply (wp_map_lookup2 (K := GoString) (V := Loc) go.string
    (go.GoType.PointerType localRPC.ty) lm mv key) $$ [Hm] as Hm
  · iexact Hm
  cases hk : mv !! key
  · simp only [Option.getD_none, Option.isSome_none]
    (try wp_auto)
    wp_apply +noauto (sync.RWMutex.wp_RUnlock_of wp_RUnlock _ _) $$ [Hrl Hh Hm] as Hown
    · iframe Hrl
      inext
      iunfold ltLockP
      iexists host, mv
      iframe Hh Hm He
    iapply fupd_wp
    imod threadPool.giveBack ltPoolN γp _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpool Hloan Hown]
      with Htok
    · iframe Hpool Hloan Hown
    imodintro
    wp_auto
    iapply HΦ
    iframe Htok
    ileft; ipureintro; rfl
  · rename_i rpc
    simp only [Option.getD_some, Option.isSome_some]
    ihave #Hrpc := (BigSepM.bigSepM_lookup (Φ := fun _ rpc => rpcEntry (GF := GF) (vnLocal ok r) rpc)
      hk) $$ He
    iunfold rpcEntry at Hrpc
    icases Hrpc with ⟨%lv, #Hrpc, #Hlv⟩
    iStructNamed Hrpc
    (try wp_auto)
    wp_apply +noauto (sync.RWMutex.wp_RUnlock_of wp_RUnlock _ _) $$ [Hrl Hh Hm] as Hown
    · iframe Hrl
      inext
      iunfold ltLockP
      iexists host, mv
      iframe Hh Hm He
    iapply fupd_wp
    imod threadPool.giveBack ltPoolN γp _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpool Hloan Hown]
      with Htok
    · iframe Hpool Hloan Hown
    imodintro
    wp_auto
    iapply HΦ
    iframe Htok
    iright
    isplitr
    · ipureintro; rfl
    iexists lv
    iframe Hlv
    ipureintro; rfl


end proof

end github_com.armon.go_chord

end Perennial
