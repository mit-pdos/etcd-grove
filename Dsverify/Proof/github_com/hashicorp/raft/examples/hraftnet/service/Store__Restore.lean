/-
The proof of `service.Store.Restore` (adapted from dsverify-lab's hr3 `store__Restore.lean`, 241f27e):
the snapshot's bytes `b` (`snapP`) are `snapBytes es` for a committed prefix `es` ending with a
command: `Itoa |es|`, `|`, the encoded register. The parse finds the first `|` right after the
digits (no digit is `|`), `Atoi` gives back `|es|` (`strconv.Atoi_dec.spec`), and the encoded state
is non-empty; so no panic. The register becomes `regOf es`; the applied index moves from `k0` to
`|es|` (`k0 ≤ |es|`: `cmd_not_between`).
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.service.Store__Restore
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Dsverify.Spec.github_com.hashicorp.raft.examples.snapstore.ReadAll
public import Spec.strconv.Atoi_dec

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace github_com.hashicorp.raft.examples.hraftnet.service

open github_com.hashicorp.raft proto gprot

/-! ## The snapshot's bytes, pure -/

theorem fmtNat_digits (m : Nat) (hm : m < 2 ^ 62) :
    ∀ c ∈ _root_.Perennial.internal.strconv.fmtInt (W64 (m : Int)) (W64 10), 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  have hpos : ¬ sint.Z (W64 (m : Int)) < 0 := by word
  unfold _root_.Perennial.internal.strconv.fmtInt _root_.Perennial.internal.strconv.fmtUint
  rw [if_neg hpos, dif_pos (by decide)]
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  have hd10 := _root_.Perennial.internal.strconv.baseDigits_lt _ _ _ d hd
  have hd10' : d < 10 := by simpa using hd10
  unfold _root_.Perennial.internal.strconv.digitChar
  rw [if_pos hd10']
  constructor <;> simp <;> omega

theorem fmtNat_ne_nil (m : Nat) (hm : m < 2 ^ 62) :
    _root_.Perennial.internal.strconv.fmtInt (W64 (m : Int)) (W64 10) ≠ [] := by
  have hpos : ¬ sint.Z (W64 (m : Int)) < 0 := by word
  unfold _root_.Perennial.internal.strconv.fmtInt _root_.Perennial.internal.strconv.fmtUint
  rw [if_neg hpos, dif_pos (by decide)]
  simp only [ne_eq, List.map_eq_nil_iff]
  exact _root_.Perennial.internal.strconv.baseDigits_ne_nil _ _ _

theorem fmtNat_no_bar (m : Nat) (hm : m < 2 ^ 62) :
    ∀ c ∈ _root_.Perennial.internal.strconv.fmtInt (W64 (m : Int)) (W64 10), c ≠ W8 124 := by
  intro c hc h
  have := fmtNat_digits m hm c hc
  subst h
  simp at this

theorem encodeReg_ne_nil (r : Reg) : encodeReg r ≠ [] := by
  cases r <;> simp [encodeReg]

theorem snapBytes_split (es : RLog) :
    snapBytes es = _root_.Perennial.internal.strconv.fmtInt (W64 (es.length : Int)) (W64 10) ++
      [W8 124] ++ encodeReg (regOf es) := by
  unfold snapBytes
  rfl

/- hraft append: statement broken (its stage restates it)
theorem encodeReg_head (r : Reg) :
    (encodeReg r)[0]? = some (if r.isSome then W8 49 else W8 48) := by
  cases r <;> simp [encodeReg] <;> rfl
-/

/- hraft append: statement broken (its stage restates it)
theorem encodeReg_tail (r : Reg) : (encodeReg r).drop 1 = r.getD [] := by
  cases r <;> simp [encodeReg] <;> rfl
-/

theorem w64_succ (a b : w64) (h0 : 0 ≤ sint.Z a) (h : sint.Z a < sint.Z b) :
    sint.Z (a + W64 1) = sint.Z a + 1 ∧ sint.nat (a + W64 1) = sint.nat a + 1 := by
  constructor <;> word

theorem not_neg_of_nonneg (a : w64) (h : 0 ≤ sint.Z a) : ¬ (sint.Z a < sint.Z (W64 0)) := by
  rw [show sint.Z (W64 0) = 0 from rfl]; omega

theorem nonneg_of_lt62 (m : Nat) (h : m < 2 ^ 62) : 0 ≤ sint.Z (W64 (m : Int)) := by word

theorem sint_Z_lt (a : w64) : sint.Z a < 2 ^ 63 := by word

theorem sint_nat_eq (a : w64) (h0 : 0 ≤ sint.Z a) : (sint.nat a : Int) = sint.Z a :=
  Int.toNat_of_nonneg h0

end github_com.hashicorp.raft.examples.hraftnet.service

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.service.Assumptions]

open github_com.hashicorp.raft.examples.hraftnet.service github_com.hashicorp.raft
  github_com.hashicorp.raft.proto github_com.hashicorp.raft.gprot

set_option goose.wp.extras true
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

theorem github_com.hashicorp.raft.examples.hraftnet.service.Store.Restore.wp_proof
    (wp_Mutex_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Mutex_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_ReadAll : github_com.hashicorp.raft.examples.snapstore.ReadAll.spec (GF := GF) (hG := hG))
    (wp_Atoi : strconv.Atoi_dec.spec (GF := GF) (hG := hG)) :
    github_com.hashicorp.raft.examples.hraftnet.service.Store.Restore.spec (GF := GF) (hG := hG) := by
  sorry -- hraft append: re-proved by its stage (append/HANDOFF.md)

end proof

end Perennial
