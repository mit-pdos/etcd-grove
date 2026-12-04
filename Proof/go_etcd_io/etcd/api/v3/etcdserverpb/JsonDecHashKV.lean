/-
**What the encoding/json model decodes into an `etcdserverpb.HashKVRequest`, on any bytes** (#85 hashkv2,
2026-12-04): `etcdserverpb.hkvDec`, a transcription of jsongen's generated decoder (`jdec_HashKVRequest`,
`jdecMember_HashKVRequest`, etcdserverpb's `json_model_gen.go`) step by step over the pure forms of
`models.lab/jsoncodec`'s helpers (`DecPure.lean`, `jsoncodec.intRes`), positions as `Nat`, as
`membership.memRunT` (`JsonDecMemberT.lean`) for a `Member`. The decoder writes only the `Revision` field
(`int64`, JSON name `revision`, `omitempty`): its state `HkvSt` is that field and whether an error was
recorded (a value of the wrong kind, or a number out of `int64`'s range or not an integer, which real
encoding/json reports after decoding the rest).

A step is `none` only outside a helper's spec; **on valid bytes it never is** (`hkvRun_some`, from
`ObjWalk.lean`'s walk over a valid object and `StrEnd.lean`): `HashKVRequest` has no field the model is
stuck on, so its decoding is total, `hkvDecode` (no premise). Pure, but `etcdserverpb.errOwn`, the heap
side of the error slot.
-/
module

public import Proof.encoding.json.ObjWalk
public import Proof.encoding.json.SliceLoop
public import Net.Proof.models_lab.jsoncodec.StrEnd
public import Net.Spec.models_lab.jsoncodec.Int
public import Net.Proof.models_lab.jsoncodec.DecPureSpecs
public import Net.Spec.models_lab.jsoncodec.Valid
public import Perennial.Spec.strings.EqualFold
public import GeneratedProof.go_etcd_io.etcd.api.v3.etcdserverpb

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI models_lab.jsoncodec

/-- The largest `int64`, `Int`'s `max` for an `int64` field. -/
abbrev etcdserverpb.maxI64 : Nat := 9223372036854775807

/-- `Int(b, i, maxInt64)`: value, status (`Set` 0, `Keep` 1, `TypeErr` 2) and the index after. -/
def etcdserverpb.jInt (bs : List w8) (i : Nat) : Option (w64 × w64 × Nat) :=
  match dAt bs i with
  | none => none
  | some (j, c) =>
    (dEnd bs j).map fun k =>
      (W64 (intRes c ((bs.drop j).take (JsonScan.scanL (bs.drop j) true).2) etcdserverpb.maxI64).1,
       W64 ((intRes c ((bs.drop j).take (JsonScan.scanL (bs.drop j) true).2)
          etcdserverpb.maxI64).2 : Int), k)

/-- A `HashKVRequest` being decoded: its `Revision`, and whether an error was recorded. -/
structure etcdserverpb.HkvSt where
  rev : w64
  err : Bool

open Classical in
/-- **`jdecMember_HashKVRequest(b, i, key, p, e)`**: the member's value decoded into `Revision` if the
key is `revision` (exactly, or under case folding), else skipped. -/
def etcdserverpb.hkvMember (bs : List w8) (i : Nat) (key : List w8) (st : etcdserverpb.HkvSt) :
    Option (etcdserverpb.HkvSt × Nat) :=
  if key = go!"revision" ∨ strings.equalFold key go!"revision" then
    (etcdserverpb.jInt bs i).map fun r =>
      (⟨if r.2.1 = W64 0 then r.1 else st.rev, st.err || decide (r.2.1 = W64 2)⟩, r.2.2)
  else if i ≤ bs.length then (dEnd bs (JsonScan.skipEnd bs i)).map fun k => (st, k)
  else none

/-- `jdec_HashKVRequest`'s member loop from `k` (after `{`, or after a `,`). -/
def etcdserverpb.hkvLoop (bs : List w8) :
    Nat → Nat → etcdserverpb.HkvSt → Option (etcdserverpb.HkvSt × Nat)
  | 0, _, _ => none
  | f + 1, k, st =>
    match dMem bs k with
    | none => none
    | some (key, k1) =>
      match etcdserverpb.hkvMember bs k1 key st with
      | none => none
      | some (st', k2) =>
        match dNext bs k2 with
        | none => none
        | some (more, k3) => if more then etcdserverpb.hkvLoop bs f k3 st' else some (st', k3)

/-- **`jdec_HashKVRequest(b, i, p, e)`**: the state after decoding the value at `i`, and the index
after it. -/
def etcdserverpb.hkvDec (bs : List w8) (i : Nat) (st : etcdserverpb.HkvSt) :
    Option (etcdserverpb.HkvSt × Nat) :=
  match dAt bs i with
  | none => none
  | some (j, c) =>
    if c = W8 110 then some (st, j + 4)
    else if c ≠ W8 123 then (dEnd bs j).map fun k => (⟨st.rev, true⟩, k)
    else
      match dEmpty bs j with
      | none => none
      | some (true, k) => some (st, k)
      | some (false, k) => etcdserverpb.hkvLoop bs (bs.length + 1) k st

/-- The decoding of `bs` into a `HashKVRequest` whose `Revision` is `r0`, from the start. -/
def etcdserverpb.hkvRun (r0 : w64) (bs : List w8) : Option etcdserverpb.HkvSt :=
  (etcdserverpb.hkvDec bs 0 ⟨r0, false⟩).map (·.1)

/-- **What decoding the valid bytes `bs` into a `HashKVRequest` whose `Revision` is `r0` gives**: the
`Revision` it leaves and whether an error was recorded (total: `hkvRun_some`; at bytes that are not
valid, which are never decoded, `r0` and an error). -/
def etcdserverpb.hkvDecode (r0 : w64) (bs : List w8) : etcdserverpb.HkvSt :=
  match etcdserverpb.hkvRun r0 bs with
  | some st => st
  | none => ⟨r0, true⟩

/-! ## Totality on valid bytes -/

theorem etcdserverpb.jInt_of {bs : List w8} {k j k2 : Nat} {c : w8} (ha : dAt bs k = some (j, c))
    (he : dEnd bs j = some k2) : ∃ x s, etcdserverpb.jInt bs k = some (x, s, k2) := by
  unfold etcdserverpb.jInt
  rw [ha]; dsimp only; rw [he]
  exact ⟨_, _, rfl⟩

theorem etcdserverpb.hkvMember_of {bs : List w8} {k1 : Nat} (key : List w8) (st : etcdserverpb.HkvSt)
    (h : objValOk bs k1) :
    ∃ st' k2, etcdserverpb.hkvMember bs k1 key st = some (st', k2) ∧ k1 < k2 ∧ objAfterOk bs k2 := by
  obtain ⟨j, c, k2, ha, he, hlt, hafter⟩ := obj_val bs k1 h
  obtain ⟨hk1, rfl, -, -⟩ := dAt_some ha
  unfold etcdserverpb.hkvMember
  by_cases hkey : key = go!"revision" ∨ strings.equalFold key go!"revision"
  · rw [if_pos hkey]
    obtain ⟨x, s, hj⟩ := etcdserverpb.jInt_of ha he
    rw [hj]
    exact ⟨_, k2, rfl, hlt, hafter⟩
  · rw [if_neg hkey, if_pos hk1, he]
    exact ⟨st, k2, rfl, hlt, hafter⟩

theorem etcdserverpb.hkvLoop_some (bs : List w8) :
    ∀ (f k : Nat) (eOK : Bool) (st : etcdserverpb.HkvSt), objKeyOk bs k eOK → bs.length - k < f →
      ∃ r, etcdserverpb.hkvLoop bs f k st = some r := by
  intro f
  induction f with
  | zero => intro k eOK st _ h; omega
  | succ f ih =>
    intro k eOK st hkey hf
    obtain ⟨key, k1, hm, hk1, hval⟩ := obj_key (fun bs j hj h => unqEnd_strL bs j hj h) bs k eOK hkey
    obtain ⟨st', k2, hmem, hk2, hafter⟩ := etcdserverpb.hkvMember_of key st hval
    obtain ⟨more, k3, hn, hk3, hk3l, hmore⟩ := obj_next bs k2 hafter
    simp only [etcdserverpb.hkvLoop, hm, hmem, hn]
    cases more with
    | false => exact ⟨_, rfl⟩
    | true =>
      simp only [↓reduceIte]
      have hkl : k ≤ bs.length := hkey.1
      exact ih k3 false st' (hmore rfl) (by omega)

theorem etcdserverpb.scanL_of_validL {bs : List w8} (h : validL bs) : (JsonScan.scanL bs true).1 = 0 :=
  encoding.json.scanF_done h.1

/-- **On valid bytes the decoding is never stuck.** -/
theorem etcdserverpb.hkvRun_some (r0 : w64) (bs : List w8) (h : validL bs) :
    etcdserverpb.hkvRun r0 bs = some (etcdserverpb.hkvDecode r0 bs) := by
  have hs := etcdserverpb.scanL_of_validL h
  suffices hx : ∃ r, etcdserverpb.hkvDec bs 0 ⟨r0, false⟩ = some r by
    obtain ⟨r, hr⟩ := hx
    unfold etcdserverpb.hkvDecode etcdserverpb.hkvRun
    rw [hr]; rfl
  obtain ⟨j, c, ha, he⟩ := top_at bs hs
  unfold etcdserverpb.hkvDec
  rw [ha]; dsimp only
  by_cases hn : c = W8 110
  · rw [if_pos hn]; exact ⟨_, rfl⟩
  rw [if_neg hn]
  by_cases hb : c ≠ W8 123
  · rw [if_pos hb, he]; exact ⟨_, rfl⟩
  rw [if_neg hb]
  have hb' : c = W8 123 := Classical.byContradiction hb
  subst hb'
  obtain ⟨e, k, hem, hkey⟩ := top_obj bs hs j ha
  rw [hem]
  cases e with
  | true => exact ⟨_, rfl⟩
  | false =>
    dsimp only
    have hk := (hkey rfl).1
    exact etcdserverpb.hkvLoop_some bs (bs.length + 1) k true _ (hkey rfl) (by omega)

/-- `validL` is the codec's `jsonValid` of the scanner (bytes in a slice: shorter than `2^63`). -/
theorem etcdserverpb.validL_iff_jsonValid (bs : List w8) (hl : bs.length < 2 ^ 63) :
    validL bs ↔ jsonValid JsonScan.scanF bs := by
  have hle := JsonScan.scanL_le bs true
  have hu : uint.nat (W64 ((JsonScan.scanL bs true).2 : Int)) = (JsonScan.scanL bs true).2 := by word
  have hsp : ∀ c, spaceB c = JsonScan.spB c := fun c => rfl
  constructor
  · intro ⟨h1, h2⟩
    unfold jsonValid
    refine ⟨h1, ?_, ?_⟩
    · simp only [JsonScan.scanF]; rw [hu]; exact hle
    · simp only [JsonScan.scanF]; rw [hu]
      intro c hc
      unfold JsonScan.skipEnd at h2
      have hpre := List.takeWhile_prefix JsonScan.spB (l := bs.drop (JsonScan.scanL bs true).2)
      have heq : (bs.drop (JsonScan.scanL bs true).2).takeWhile JsonScan.spB =
          bs.drop (JsonScan.scanL bs true).2 :=
        hpre.eq_of_length (by rw [List.length_drop]; omega)
      rw [← heq] at hc
      rw [hsp]
      exact JsonScan.mem_takeWhile' JsonScan.spB _ c hc
  · intro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    simp only [JsonScan.scanF] at h2 h3
    rw [hu] at h2 h3
    unfold JsonScan.skipEnd
    have hall : ∀ c ∈ bs.drop (JsonScan.scanL bs true).2, JsonScan.spB c = true :=
      fun c hc => by rw [← hsp]; exact h3 c hc
    have htw : ∀ (l : List w8), (∀ c ∈ l, JsonScan.spB c = true) → l.takeWhile JsonScan.spB = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a t ih =>
        intro hl
        rw [List.takeWhile_cons_of_pos (hl a (by simp)), ih (fun c hc => hl c (by simp [hc]))]
    rw [htw _ hall, List.length_drop]
    omega

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The decoder's error slot `*e`**: nil exactly while no error was recorded (`set = false`). -/
def etcdserverpb.errOwn (e : Loc) (set : Bool) : IProp GF :=
  iprop(∃ ev : GoInterface, e ↦ ev ∗ ⌜ev = interface.nil ↔ set = false⌝)

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

/-- `Int`'s spec over `jInt`: where it is `some r`, `Int(b, i, maxInt64)` returns `r`. -/
theorem etcdserverpb.wp_jInt (h : models_lab.jsoncodec.Int.spec (GF := GF) (hG := hG))
    (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (x s : w64) (k : Nat)
    (hs : etcdserverpb.jInt bs (uint.nat i) = some (x, s, k)) :
    {{ (b ↦*{dq} bs : IProp GF) }}
      (App (App (App (Val (@! models_lab.jsoncodec.Int')) (Val #b)) (Val #i))
        (Val #(W64 9223372036854775807)))
    {{ RET (PairV (PairV #x #s) #(W64 (k : Int))); b ↦*{dq} bs }} := by
  unfold etcdserverpb.jInt at hs
  cases ha : dAt bs (uint.nat i) with
  | none => rw [ha] at hs; cases hs
  | some jc =>
    obtain ⟨j, c⟩ := jc
    rw [ha] at hs
    obtain ⟨hi, rfl, hc, -⟩ := dAt_some ha
    dsimp only at hs
    cases he : dEnd bs (JsonScan.skipEnd bs (uint.nat i)) with
    | none => rw [he] at hs; cases hs
    | some k' =>
      rw [he] at hs
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      obtain ⟨-, hd, rfl⟩ := dEnd_some he
      have := h b dq bs i (W64 9223372036854775807) c (by decide) (by decide) hi hc hd
      rw [show uint.nat (W64 9223372036854775807) = etcdserverpb.maxI64 by decide] at this
      exact this

end proof

end EtcdGrove
end Perennial
