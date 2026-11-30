/-
(T1b, 2026-11-29) **The poison's mix premise holds**: `pzMixInvalid` (the crash-mode `poisonInvalidMeta`'s
premise, `Open/PoisonC.lean`: every per-byte mix of an invalid meta page and its poisoned page has an invalid
meta) from the plain side's `poison_mix_invalid` (`Open/PoisonPure.lean`); the crash side's poisoned page
`pzPage` is the plain side's `poisonImg`. Lean-first.
-/
module

public import Proof.go_etcd_io.bbolt.Open.PoisonC
public import Proof.go_etcd_io.bbolt.Open.PoisonPure

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace bbolt

section pure
variable [GooseExts]

theorem pzPage_eq (old : List w8) : pzPage old = poisonImg old := rfl

theorem pzMixInvalid_holds : pzMixInvalid := by
  intro old hl hinv q hq hmix
  have hl80 : 80 ≤ old.length := by omega
  have hpl : (poisonImg old).length = 4096 := by rw [poisonImg_length old hl80, hl]
  apply poison_mix_invalid old q hl80 (by rw [hq, hl]) hinv
  intro i
  by_cases hi : i < 4096
  · have hqi : q[i]? = some (xb q i) := by
      rw [List.getElem?_eq_getElem (by omega)]; congr 1
      exact (getD_eq_getElem' q i 0 (by omega)).symm
    have hoi : old[i]? = some (xb old i) := by
      rw [List.getElem?_eq_getElem (by omega)]; congr 1
      exact (getD_eq_getElem' old i 0 (by omega)).symm
    have hpi : (poisonImg old)[i]? = some (xb (poisonImg old) i) := by
      rw [List.getElem?_eq_getElem (by omega)]; congr 1
      exact (getD_eq_getElem' (poisonImg old) i 0 (by omega)).symm
    rcases hmix i hi with h | h
    · left; rw [hqi, hoi, h]
    · right; rw [hqi, hpi, h, pzPage_eq]
  · left
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

end pure

end bbolt
end EtcdGrove
end Perennial
