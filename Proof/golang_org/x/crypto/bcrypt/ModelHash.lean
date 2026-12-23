/-
Facts of bcrypt's key rule (`bcrypt.keyOf`), and the one model the three bcrypt axioms are witnessed with:
a hash function `bcrypt.modelHash` that separates the passwords `"w-pw1"` and `"w-pw2"`, and the bodies of
`GenerateFromPassword` and `CompareHashAndPassword` over it. (2026-12-21, #101.) Lean-first.
-/
module

public import Spec.golang_org.x.crypto.bcrypt.Model
public import Proof.go_etcd_io.etcd.server.v3.auth.Base
public import Perennial.Proof.errors.NewVar

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

/-! ## The key -/

theorem bcrypt.keyOf_get (p : List w8) (i : Nat) (hi : i < 72) (hp : i ≤ p.length) :
    (bcrypt.keyOf p)[i]? = some ((p ++ [(0 : w8)]).getD i 0) := by
  simp [bcrypt.keyOf, hi, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hp)]

private theorem bcrypt.keyOf_len_le {p q : List w8} (hq0 : (0 : w8) ∉ q) (hq : q.length ≤ 72)
    (h : bcrypt.keyOf p = bcrypt.keyOf q) : q.length ≤ p.length := by
  apply Nat.le_of_not_lt; intro hlt
  have e := congrArg (·[p.length]?) h
  simp only [bcrypt.keyOf_get p p.length (by omega) (Nat.le_refl _),
    bcrypt.keyOf_get q p.length (by omega) (by omega)] at e
  simp [List.getD, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at e
  have hm := List.getElem_mem hlt
  rw [← e] at hm
  exact hq0 hm

/-- **Passwords of at most 72 bytes without a NUL have one key only if they are equal.** -/
theorem bcrypt.keyOf_inj {p q : List w8} (hp0 : (0 : w8) ∉ p) (hq0 : (0 : w8) ∉ q)
    (hp : p.length ≤ 72) (hq : q.length ≤ 72) (h : bcrypt.keyOf p = bcrypt.keyOf q) : p = q := by
  have hl : p.length = q.length :=
    Nat.le_antisymm (bcrypt.keyOf_len_le hp0 hp h.symm) (bcrypt.keyOf_len_le hq0 hq h)
  apply List.ext_getElem hl
  intro i h1 h2
  have e := congrArg (·[i]?) h
  simp only [bcrypt.keyOf_get p i (by omega) (by omega), bcrypt.keyOf_get q i (by omega) (by omega)] at e
  simpa [List.getD, List.getElem?_append_left h1, List.getElem?_append_left h2, h1, h2] using e

/-- **`noCollisionBy` is contradictory for two passwords with one key**, for every hash function: never
assume it of such a pair. -/
theorem bcrypt.not_noCollisionBy_of_keyOf_eq {H : Nat → List w8 → List w8 → List w8} {p q : List w8}
    (h : bcrypt.keyOf p = bcrypt.keyOf q) : ¬ bcrypt.noCollisionBy H p q :=
  fun hn => hn 4 (List.replicate 16 0) ⟨by decide, by decide, by simp⟩ (by rw [h])

/-! ## The model -/

/-- The model's hash: 31 bytes (bcrypt's length), all `.` but the last, `1` if the key's fifth byte is `'1'`, else `0`. It separates `"w-pw1"` and `"w-pw2"`. -/
def bcrypt.modelHash (_cost : Nat) (_salt k : List w8) : List w8 :=
  if k.getD 4 0 = (W8 49) then go!"..............................1" else go!"..............................0"

/-- The last byte of a model hash's stored form. -/
theorem bcrypt.record_modelHash_last {h : List w8} {cost : Nat} {salt k : List w8}
    (e : h = bcrypt.record cost salt (bcrypt.modelHash cost salt k)) :
    h[h.length - 1]? = some (if k.getD 4 0 = (W8 49) then W8 49 else W8 48) := by
  subst e
  unfold bcrypt.record bcrypt.modelHash
  split
  · rw [show (go!"..............................1" : List w8) = go!".............................." ++ [W8 49] from by decide, ← List.append_assoc]; simp
  · rw [show (go!"..............................0" : List w8) = go!".............................." ++ [W8 48] from by decide, ← List.append_assoc]; simp

/-- The model's verdict: the last byte is `'1'` exactly when the fifth byte of the password's key is. -/
theorem bcrypt.verdictBy_modelHash {h p : List w8} {x : w8} {ok : Prop} (hx : h[h.length - 1]? = some x)
    (hok : ok ↔ ((x = W8 49) ↔ ((bcrypt.keyOf p).getD 4 0 = W8 49))) :
    bcrypt.verdictBy bcrypt.modelHash h p ok := by
  intro cost salt k _ e
  have hl := bcrypt.record_modelHash_last e
  rw [hx] at hl
  have hl := Option.some.inj hl
  rw [hok, hl]
  unfold bcrypt.modelHash
  by_cases h1 : k.getD 4 0 = W8 49 <;> by_cases h2 : (bcrypt.keyOf p).getD 4 0 = W8 49 <;>
    simp only [h1, h2, ite_true, ite_false] <;> decide

/-- The fifth byte of a password's key. -/
def bcrypt.fifth (p : List w8) : w8 := (p ++ [(0 : w8)]).getD (4 % (p.length + 1)) 0

theorem bcrypt.keyOf_fifth (p : List w8) : (bcrypt.keyOf p).getD 4 0 = bcrypt.fifth p := by
  simp [bcrypt.keyOf, bcrypt.fifth, List.getD]

section models
variable [GooseExts] [GoGlobalContext]

/-- `a > b` on Go `int`s, as goose writes a comparison in a condition. -/
def bcrypt.gtIntE (a b : Expr) : Expr :=
  App (Val (GoInstruction (Convert go.untypedBool go.bool)))
    (App (Val (GoInstruction (GoOp GoGt go.int))) (Pair a b))

/-- Whether the fifth byte of the key of the password `s` (a string) is `'1'`: the byte is `s[4]`, or, the
key wrapping around, `s[0]`, `s[1]`, `s[0]` for a password of 3, 2, 1 bytes, or the NUL (0 or 4 bytes). -/
def bcrypt.modelBit : val :=
  λ: "s",
    let: "n" := FuncResolve go.len [go.string] #() "s" in
    if: #(W64 4) <⟨go.int⟩ "n" then Index go.string ("s", #(W64 4)) =⟨go.uint8⟩ #(W8 49) else
    if: "n" =⟨go.int⟩ #(W64 3) then Index go.string ("s", #(W64 0)) =⟨go.uint8⟩ #(W8 49) else
    if: "n" =⟨go.int⟩ #(W64 2) then Index go.string ("s", #(W64 1)) =⟨go.uint8⟩ #(W8 49) else
    if: "n" =⟨go.int⟩ #(W64 1) then Index go.string ("s", #(W64 0)) =⟨go.uint8⟩ #(W8 49) else
    #false

/-- **A model of `GenerateFromPassword`**: a password over 72 bytes, or a cost above 31 (signed), gives a nil hash and
an `errors.New` error; otherwise the stored form, at cost 10 and the zero salt, of the password's `bcrypt.modelHash`.
(Go returns `ErrPasswordTooLong` or an `InvalidCostError` in the first case and a real hash, at a random salt, in
the second; the spec allows the model's choices.) -/
def bcrypt.GenerateFromPassword.model : val :=
  LamV "pw" (Lam "cost"
    (If (bcrypt.gtIntE
          (App (App (Val (GoInstruction (FuncResolve go.len [go.GoType.SliceType go.byte]))) (Val #()))
            (Var "pw"))
          (Val #(W64 72)))
      (Pair (Val #(slice.nil : GoSlice))
        (App (Val _root_.Perennial.errors.New.impl) (Val #(go!"bcrypt: password length exceeds 72 bytes"))))
      (If (bcrypt.gtIntE (Var "cost") (Val #(W64 31)))
        (Pair (Val #(slice.nil : GoSlice))
          (App (Val _root_.Perennial.errors.New.impl) (Val #(go!"bcrypt: invalid cost"))))
        (If (App (Val bcrypt.modelBit)
              (App (Val (GoInstruction (Convert (go.GoType.SliceType go.byte) go.string))) (Var "pw")))
          (Pair (App (Val (GoInstruction (Convert go.string (go.GoType.SliceType go.byte))))
              (Val #(go!"$2a$10$....................................................1"))) (Val #GoInterface.nil))
          (Pair (App (Val (GoInstruction (Convert go.string (go.GoType.SliceType go.byte))))
              (Val #(go!"$2a$10$....................................................0"))) (Val #GoInterface.nil))))))

/-- **A model of `CompareHashAndPassword`**: no error iff the stored hash's last byte is `'1'` exactly when
the fifth byte of the password's key is (an empty hash: no error), otherwise an `errors.New` error. -/
def bcrypt.CompareHashAndPassword.model : val :=
  λ: "hash" "pw",
    let: "h" := Convert (go.SliceType go.byte) go.string "hash" in
    let: "b" := bcrypt.modelBit (Convert (go.SliceType go.byte) go.string "pw") in
    let: "m" := FuncResolve go.len [go.string] #() "h" in
    if: "m" =⟨go.int⟩ #(W64 0) then #GoInterface.nil else
    let: "l" := (Index go.string ("h", "m" -⟨go.int⟩ #(W64 1))) =⟨go.uint8⟩ #(W8 49) in
    if: "b" then
      (if: "l" then #GoInterface.nil else _root_.Perennial.errors.New.impl #(go!"bcrypt: mismatch"))
    else
      (if: "l" then _root_.Perennial.errors.New.impl #(go!"bcrypt: mismatch") else #GoInterface.nil)

end models

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem bcrypt.wp_modelBit (p : GoString) :
    {{ (True : IProp GF) }} (App (Val bcrypt.modelBit) (Val #p))
    {{ RET #(decide (bcrypt.fifth p = W8 49)); True }} := by
  iintro %Φ - HΦ
  unfold bcrypt.modelBit
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %Hlen
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩
  · rw [show decide (bcrypt.fifth ([] : List w8) = W8 49) = false by decide]
    wp_auto
    iapply HΦ; itrivial
  · rw [show bcrypt.fifth [a] = a by simp [bcrypt.fifth], show ((([a] : List w8).length : Nat) : Int) = 1 from rfl]
    wp_auto
    iapply HΦ; itrivial
  · rw [show bcrypt.fifth [a, b] = b by simp [bcrypt.fifth], show ((([a, b] : List w8).length : Nat) : Int) = 2 from rfl]
    wp_auto
    iapply HΦ; itrivial
  · rw [show bcrypt.fifth [a, b, c] = a by simp [bcrypt.fifth], show ((([a, b, c] : List w8).length : Nat) : Int) = 3 from rfl]
    wp_auto
    iapply HΦ; itrivial
  · rw [show decide (bcrypt.fifth [a, b, c, d] = W8 49) = false by simp [bcrypt.fifth], show ((([a, b, c, d] : List w8).length : Nat) : Int) = 4 from rfl]
    wp_auto
    iapply HΦ; itrivial
  · have h4 : sint.Z (W64 4) < sint.Z (W64 ((a :: b :: c :: d :: e :: t).length : Int)) := by
      simp only [List.length_cons] at Hlen ⊢; word
    have hf : bcrypt.fifth (a :: b :: c :: d :: e :: t) = e := by
      have h5 : 4 % ((a :: b :: c :: d :: e :: t).length + 1) = 4 :=
        Nat.mod_eq_of_lt (by simp only [List.length_cons]; omega)
      unfold bcrypt.fifth; rw [h5]; rfl
    rw [hf]
    simp only [decide_eq_true h4]
    wp_auto
    iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
