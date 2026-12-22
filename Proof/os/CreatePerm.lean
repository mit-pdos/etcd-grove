/-
The Go model's permission checks (etcd-grove#88, coordinator-E 7460073313, option (a)): a create whose
`perm` denies the owner read or write, and a `mkdir` whose mode denies the owner read, write or search,
are stuck (`models/os/model.go`'s `modelCreatePerm`, `models/syscall/model.go`'s `Mkdir`). A defs
module: `os.CreatePermOk` is the premise of the `OpenFile` lemmas whose `flag` may or may not create
(a spec whose `flag` creates takes `perm &&& W32 0o600 = W32 0o600`, the `Mkdir` specs
`perm &&& W32 0o700 = W32 0o700`), `os.modelCreatePerm.wp_proof` steps over the check,
`os.CreatePermOk_of_noCreat` discharges the premise of an open without `O_CREAT`.
-/
module

public import Proof.os.Base
public import GooseLang.Ext.Fs.Impl

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- **The create's permissions grant the owner read and write**, if `flag` creates (`O_CREAT`, read
as the specs of `os.OpenFile` read it, on `flag ||| O_CLOEXEC`): the premise of every `os.OpenFile`
spec whose `flag` may hold `O_CREAT`. -/
def os.CreatePermOk (flag : w64) (perm : w32) : Prop :=
  (flag ||| W64 0x80000).toNat / Fs.O_CREAT % 2 = 1 → perm &&& W32 0o600 = W32 0o600

theorem os.CreatePermOk_of_noCreat {flag : w64} (perm : w32)
    (h : (flag ||| W64 0x80000).toNat / Fs.O_CREAT % 2 = 0) : os.CreatePermOk flag perm := by
  intro h1; omega

theorem os.CreatePermOk_of_perm (flag : w64) {perm : w32} (h : perm &&& W32 0o600 = W32 0o600) :
    os.CreatePermOk flag perm := fun _ => h

/-- `flag & O_CREATE != 0` is the specs' `O_CREAT` bit of `flag ||| O_CLOEXEC`. -/
theorem os.creat_bit_of_and {flag : w64} (h : flag &&& W64 64 ≠ W64 0) :
    (flag ||| W64 0x80000).toNat / Fs.O_CREAT % 2 = 1 := by
  have hb : flag.toNat.testBit 6 = true := by
    cases hc : flag.toNat.testBit 6
    · exfalso; apply h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      show flag.toNat &&& 2 ^ 6 = 0
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hi : 6 = i
      · subst hi; simp [hc]
      · simp [hi]
    · rfl
  show (flag ||| W64 0x80000).toNat / 2 ^ 6 % 2 = 1
  rw [BitVec.toNat_or]
  have h2 := (Nat.testBit_eq_decide_div_mod_eq (x := flag.toNat ||| (W64 0x80000).toNat) (i := 6)).symm
  rw [Nat.testBit_or, hb, Bool.true_or] at h2
  exact of_decide_eq_true h2

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- `modelCreatePerm(flag, perm)` does nothing, given `os.CreatePermOk`. -/
theorem os.modelCreatePerm.wp_proof (flag : w64) (perm : w32) (h : os.CreatePermOk flag perm) :
    {{ (True : IProp GF) }} (App (App (Val (@! os.modelCreatePerm)) (Val #flag)) (Val #perm))
      {{ RET #(); True }} := by
  wp_start as -
  try wp_auto
  by_cases hc : flag &&& W64 64 = W64 0
  · simp only [hc, decide_true, Bool.not_true]
    try wp_auto
    all_goals (iapply HΦ; try itrivial)
  · have hp := h (os.creat_bit_of_and hc)
    simp only [hc, decide_false, Bool.not_false]
    try wp_auto
    simp only [hp, decide_true, Bool.not_true]
    try wp_auto
    iapply HΦ; try itrivial

end proof

/-- `wp_create_perm h`: step over `modelCreatePerm(flag, perm)` at the head of `OpenFile`'s body,
given `h : os.CreatePermOk flag perm`. -/
macro "wp_create_perm" h:term : tactic => `(tactic| (
  try wp_auto
  wp_apply (os.modelCreatePerm.wp_proof _ _ $h)
  try wp_auto))

/-- `wp_create_perm_lit`: `wp_create_perm` for a literal `flag` without `O_CREAT`. -/
macro "wp_create_perm_lit" : tactic => `(tactic| (
  try wp_auto
  wp_apply (os.modelCreatePerm.wp_proof _ _ (os.CreatePermOk_of_noCreat _ (by decide)))
  try wp_auto))

end EtcdGrove
end Perennial
