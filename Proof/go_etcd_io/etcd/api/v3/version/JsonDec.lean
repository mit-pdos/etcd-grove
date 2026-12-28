/-
**What the encoding/json model decodes into a `version.Versions`, on any bytes** (#102 item 11, 2026-12-22):
`version.verDecode`, a transcription of jsongen's generated decoder (`jdec_Versions`, `jdecMember_Versions`,
version's `json_model_gen.go`) step by step over the pure forms of `models.lab/jsoncodec`'s helpers
(`DecPure.lean`), its object walk the generic `etcdserverpb.objDec` (`JsonDecHashKVResp.lean`). The state `VerSt`
is the `Versions` and whether an error was recorded (a value of the wrong kind, which real encoding/json reports
after decoding the rest).

A step is `none` only outside a helper's spec; **on valid bytes it never is** (`verRun_some`; `objDec_some`, for
any struct whose member step is total): `Versions` has only string fields, so its decoding is total. The error slot
is `etcdserverpb.errOwn`. What the decoding of a member's `/version` answer gives is in `JsonRT.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.version.Json
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.JsonDecHashKVResp
public import Net.Spec.models_lab.jsoncodec.String
public import GeneratedProof.go_etcd_io.etcd.api.v3.version

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI models_lab.jsoncodec go_etcd_io.etcd.api.v3

/-- `String(b, i)`: contents, status (`Set` 0, `Keep` 1, `TypeErr` 2) and the index after. -/
def version.jStr (bs : List w8) (i : Nat) : Option (List w8 × w64 × Nat) :=
  match dAt bs i with
  | none => none
  | some (j, c) =>
    if c = W8 34 then some (unqFrom bs (j + 1), W64 0, unqEnd bs (j + 1) + 1)
    else (dEnd bs j).map fun k => ([], if c = W8 110 then W64 1 else W64 2, k)

section pure
variable [GooseExts]

/-- A `Versions` being decoded: its value, and whether an error was recorded. -/
structure version.VerSt where
  v : version.Versions
  err : Bool

/-- A string field, stored by `set` on `Set`. -/
def version.verS (bs : List w8) (i : Nat) (set : version.Versions → List w8 → version.Versions)
    (st : version.VerSt) : Option (version.VerSt × Nat) :=
  (version.jStr bs i).map fun r =>
    (⟨if r.2.1 = W64 0 then set st.v r.1 else st.v, st.err || decide (r.2.1 = W64 2)⟩, r.2.2)

open Classical in
/-- **`jdecMember_Versions(b, i, key, p, e)`**: the exact JSON names in field order, then the same names
under case folding, else the value skipped. -/
def version.verMember (bs : List w8) (i : Nat) (key : List w8) (st : version.VerSt) :
    Option (version.VerSt × Nat) :=
  if key = go!"etcdserver" then version.verS bs i (fun v y => { v with Server' := y }) st
  else if key = go!"etcdcluster" then version.verS bs i (fun v y => { v with Cluster' := y }) st
  else if key = go!"storage" then version.verS bs i (fun v y => { v with Storage' := y }) st
  else if strings.equalFold key go!"etcdserver" then
    version.verS bs i (fun v y => { v with Server' := y }) st
  else if strings.equalFold key go!"etcdcluster" then
    version.verS bs i (fun v y => { v with Cluster' := y }) st
  else if strings.equalFold key go!"storage" then
    version.verS bs i (fun v y => { v with Storage' := y }) st
  else etcdserverpb.skipMem bs i st

/-- **`jdec_Versions(b, i, p, e)`**. -/
def version.verDec (bs : List w8) (i : Nat) (st : version.VerSt) : Option (version.VerSt × Nat) :=
  etcdserverpb.objDec version.verMember (fun st => ⟨st.v, true⟩) bs i st

/-- **What decoding the valid bytes `bs` into a `Versions` `v` gives** (total: `verRun_some`; at bytes that
are not valid, which are never decoded, `v` and an error). -/
def version.verDecode (v : version.Versions) (bs : List w8) : version.VerSt :=
  match version.verDec bs 0 ⟨v, false⟩ with
  | some r => r.1
  | none => ⟨v, true⟩

/-! ## Totality on valid bytes -/

/-- **The generated object decoder of a struct whose member step is total on a valid object's values is
total on valid bytes.** -/
theorem version.objDec_some {S : Type} (mem : List w8 → Nat → List w8 → S → Option (S × Nat))
    (setErr : S → S) (bs : List w8) (st : S)
    (hmem : ∀ k1 key st, objValOk bs k1 →
      ∃ st' k2, mem bs k1 key st = some (st', k2) ∧ k1 < k2 ∧ objAfterOk bs k2)
    (hs : (JsonScan.scanL bs true).1 = 0) :
    ∃ r, etcdserverpb.objDec mem setErr bs 0 st = some r := by
  have hloop : ∀ (f k : Nat) (eOK : Bool) (st : S), objKeyOk bs k eOK → bs.length - k < f →
      ∃ r, etcdserverpb.objLoop mem bs f k st = some r := by
    intro f
    induction f with
    | zero => intro k eOK st _ h; omega
    | succ f ih =>
      intro k eOK st hkey hf
      obtain ⟨key, k1, hm, hk1, hval⟩ := obj_key (fun bs j hj h => unqEnd_strL bs j hj h) bs k eOK hkey
      obtain ⟨st', k2, hmm, hk2, hafter⟩ := hmem k1 key st hval
      obtain ⟨more, k3, hn, hk3, hk3l, hmore⟩ := obj_next bs k2 hafter
      simp only [etcdserverpb.objLoop, hm, hmm, hn]
      cases more with
      | false => exact ⟨_, rfl⟩
      | true =>
        simp only [↓reduceIte]
        have hkl : k ≤ bs.length := hkey.1
        exact ih k3 false st' (hmore rfl) (by omega)
  obtain ⟨j, c, ha, he⟩ := top_at bs hs
  unfold etcdserverpb.objDec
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
    exact hloop (bs.length + 1) k true _ (hkey rfl) (by omega)

/-- A complete string value ends where the decoder's string does. -/
theorem version.dEnd_str {bs : List w8} {j k : Nat} (hc : bs[j]? = some (W8 34))
    (he : dEnd bs j = some k) : unqEnd bs (j + 1) + 1 = k := by
  obtain ⟨-, hd, rfl⟩ := dEnd_some he
  have hj := lt_of_getElem? hc
  rw [JsonScan.drop_cons_of bs j _ hc] at hd ⊢
  unfold JsonScan.scanL at hd ⊢
  rw [JsonScan.goL_scalar (hs := by decide) (hc1 := by decide) (hc2 := by decide)
    (hc3 := by decide)] at hd ⊢
  simp only [JsonScan.scalarL, show (W8 34 : w8) = 34#8 by decide, ite_true, ne_eq] at hd ⊢
  have hsh := JsonScan.strL_shift j (bs.drop (j + 1)) (0 + 1)
  rw [show 0 + 1 + j = j + 1 by omega] at hsh
  by_cases h0 : (JsonScan.strL (bs.drop (j + 1)) (0 + 1)).1 = 0
  · simp only [h0, not_true_eq_false, ite_false] at hd ⊢
    rw [unqEnd_strL bs (j + 1) (by omega) (by rw [hsh]; exact h0), hsh]
    simp only []; omega
  · simp only [h0, not_false_eq_true, ite_true] at hd

theorem version.jStr_of {bs : List w8} {k j k2 : Nat} {c : w8} (ha : dAt bs k = some (j, c))
    (he : dEnd bs j = some k2) : ∃ x s, version.jStr bs k = some (x, s, k2) := by
  obtain ⟨-, rfl, hc, -⟩ := dAt_some ha
  unfold version.jStr
  rw [ha]; dsimp only
  by_cases hq : c = W8 34
  · subst hq
    rw [if_pos rfl, version.dEnd_str hc he]
    exact ⟨_, _, rfl⟩
  · rw [if_neg hq, he]
    exact ⟨_, _, rfl⟩

theorem version.verMember_of {bs : List w8} (k1 : Nat) (key : List w8) (st : version.VerSt)
    (h : objValOk bs k1) :
    ∃ st' k2, version.verMember bs k1 key st = some (st', k2) ∧ k1 < k2 ∧ objAfterOk bs k2 := by
  obtain ⟨j, c, k2, ha, he, hlt, hafter⟩ := obj_val bs k1 h
  obtain ⟨x, s, hj⟩ := version.jStr_of ha he
  have hS : ∀ set, ∃ st', version.verS bs k1 set st = some (st', k2) := by
    intro set; unfold version.verS; rw [hj]; exact ⟨_, rfl⟩
  have hK : etcdserverpb.skipMem bs k1 st = some (st, k2) := by
    obtain ⟨hk1, rfl, -, -⟩ := dAt_some ha
    unfold etcdserverpb.skipMem; rw [if_pos hk1, he]; rfl
  suffices hx : ∃ st', version.verMember bs k1 key st = some (st', k2) by
    obtain ⟨st', h'⟩ := hx; exact ⟨st', k2, h', hlt, hafter⟩
  unfold version.verMember
  repeat' split
  all_goals first | exact hS _ | exact ⟨_, hK⟩

/-- **On valid bytes the decoding is never stuck.** -/
theorem version.verRun_some (v : version.Versions) (bs : List w8) (h : validL bs) :
    ∃ k, version.verDec bs 0 ⟨v, false⟩ = some (version.verDecode v bs, k) := by
  obtain ⟨r, hr⟩ := version.objDec_some version.verMember (fun st => ⟨st.v, true⟩) bs ⟨v, false⟩
    version.verMember_of (etcdserverpb.scanL_of_validL h)
  have hr' : version.verDec bs 0 ⟨v, false⟩ = some r := hr
  refine ⟨r.2, ?_⟩
  unfold version.verDecode
  rw [hr']

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

/-- `String`'s spec over `jStr`: where it is `some r`, `String(b, i)` returns `r`. -/
theorem version.wp_jStr (h : models_lab.jsoncodec.String.spec (GF := GF) (hG := hG))
    (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (y : List w8) (s : w64) (k : Nat)
    (hs : version.jStr bs (uint.nat i) = some (y, s, k)) :
    {{ (b ↦*{dq} bs : IProp GF) }}
      (App (App (Val (@! models_lab.jsoncodec.String)) (Val #b)) (Val #i))
    {{ RET (PairV (PairV #y #s) #(W64 (k : Int))); b ↦*{dq} bs }} := by
  unfold version.jStr at hs
  cases ha : dAt bs (uint.nat i) with
  | none => rw [ha] at hs; cases hs
  | some jc =>
    obtain ⟨j, c⟩ := jc
    rw [ha] at hs
    obtain ⟨hi, rfl, hc, -⟩ := dAt_some ha
    dsimp only at hs
    by_cases hq : c = W8 34
    · rw [if_pos hq] at hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      have := h b dq bs i c hi hc (fun hne => absurd hq hne)
      rw [if_pos hq] at this
      exact this
    · rw [if_neg hq] at hs
      cases he : dEnd bs (JsonScan.skipEnd bs (uint.nat i)) with
      | none => rw [he] at hs; cases hs
      | some k' =>
        rw [he] at hs
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        obtain ⟨-, hd, rfl⟩ := dEnd_some he
        have := h b dq bs i c hi hc (fun _ => hd)
        rw [if_neg hq] at this
        exact this

end proof

end EtcdGrove
end Perennial
