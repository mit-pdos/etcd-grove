/- Lean-first (no Rocq counterpart).

The proof of `Ring.shutdownCh.spec`: `ring.shutdown` read under `ring.mu` (`ringMuInv`).
-/
module

public import Chord.Spec.github_com.armon.go_chord.Ring__shutdownCh
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
import all Chord.Proof.github_com.armon.go_chord.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem Ring.shutdownCh.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    Ring.shutdownCh.spec (GF := GF) (hG := hG) := by
  intro ok r
  wp_start as #Hsh
  unfold isRingShared isRingSharedAt
  icases Hsh with ⟨%lt, %t, %cfg, %cv, -, -, -, -, #Hmu, -⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock _ _ (ringMuInv (GF := GF) r) $$ [] as ⟨Hlk, Hinv⟩
  · iframe Hmu
  iunfold ringMuInv at Hinv
  icases Hinv with ⟨%sd, Hsd, #Hok⟩
  (try wp_auto)
  wp_apply wp_Unlock _ _ (ringMuInv (GF := GF) r) $$ [Hlk Hsd]
  · iframe Hmu Hlk
    inext
    iunfold ringMuInv
    iexists sd
    iframe Hsd Hok
  (try wp_auto)
  iapply HΦ
  iexact Hok

end proof

end github_com.armon.go_chord

end Perennial
