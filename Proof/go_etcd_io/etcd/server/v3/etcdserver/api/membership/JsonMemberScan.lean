/-
**The scanner accepts `json.Marshal` of any member** (member-rt, 2026-12-04, R2 of `notes/recover-proof.md`,
"Next session"): `membership.memValid (memberEncB pn mm)` for every member, whatever its strings
(`membership.memValid_encB`). The scanner lemmas of `FlatObj.lean` (`full_v`, `mem_head`,
`scanL_jobj`), over values whose strings the scanner's string loop reads through (`strOkQ`: the bytes
`quoteFrom` writes, jsoncodec's `QuoteRT.lean`) instead of plain ones; `memberEncB pn mm` is the object of
`memberMsQ pn mm`. Pure.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonRoundTrip
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonMemberEnc
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonDecMemberT
public import Net.Proof.models_lab.jsoncodec.QuoteRT

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open JsonScan

/-! ## `memberEncB` as an object -/

/-- The members `json.Marshal` writes for a member (`memberEncB`). -/
def membership.memberMsQ (pn : Bool) (mm : apply.MemberM) : List (List w8 × membership.JVal) :=
  [(go!"id", .num mm.id.toNat),
   (go!"peerURLs", if pn && decide (mm.peerURLs = []) then .null
      else .arr (mm.peerURLs.map (models_lab.jsoncodec.quoteFrom · 0)))] ++
  (if mm.isLearner then [(go!"isLearner", .bool true)] else []) ++
  (if mm.name = [] then [] else [(go!"name", .str (models_lab.jsoncodec.quoteFrom mm.name 0))]) ++
  (if mm.clientURLs = [] then [] else
    [(go!"clientURLs", .arr (mm.clientURLs.map (models_lab.jsoncodec.quoteFrom · 0)))])

theorem membership.jsonStrs_eq : ∀ xs : List GoString,
    membership.jsonStrs xs = membership.jstrs (xs.map (models_lab.jsoncodec.quoteFrom · 0))
  | [] => rfl
  | [x] => by simp [membership.jsonStrs, membership.jstrs, models_lab.jsoncodec.jsonQuote, membership.jquoted]
  | x :: y :: ys => by
    have ih := membership.jsonStrs_eq (y :: ys)
    rw [List.map_cons] at ih
    rw [membership.jsonStrs, List.map_cons, List.map_cons, membership.jstrs, ih]
    all_goals simp [models_lab.jsoncodec.jsonQuote, membership.jquoted]

theorem membership.memberEncB_eq_jobj (pn : Bool) (mm : apply.MemberM) :
    membership.memberEncB pn mm = membership.jobj (membership.memberMsQ pn mm) := by
  unfold membership.memberEncB membership.jobj membership.memberMsQ
  simp only [List.cons_append, List.nil_append, List.singleton_append]
  rw [membership.jmembers_cons']
  simp only [membership.jmemT, membership.jmemT_append]
  have hq : ∀ x : List w8, models_lab.jsoncodec.jsonQuote x =
      membership.jquoted (models_lab.jsoncodec.quoteFrom x 0) := by
    intro x; simp [models_lab.jsoncodec.jsonQuote, membership.jquoted]
  have hsl : ∀ (b : Bool) (xs : List GoString), membership.jsonStrSlice b xs =
      (if b then membership.JVal.null else
        membership.JVal.arr (xs.map (models_lab.jsoncodec.quoteFrom · 0))).json := by
    intro b xs
    cases b
    · simp [membership.jsonStrSlice, membership.JVal.json, membership.jsonStrs_eq]
    · simp [membership.jsonStrSlice, membership.JVal.json]
  rw [hsl, models_lab.jsoncodec.decU64_eq_decN]
  by_cases h1 : mm.isLearner <;> by_cases h2 : mm.name = [] <;> by_cases h3 : mm.clientURLs = [] <;>
    simp [h1, h2, h3, membership.jmemT, membership.JVal.json, membership.jquoted, hq, hsl] <;> decide

theorem membership.memberMsQ_ok (pn : Bool) (mm : apply.MemberM) :
    membership.msOkQ (membership.memberMsQ pn mm) := by
  have hstr : ∀ xs : List GoString,
      ∀ x ∈ xs.map (models_lab.jsoncodec.quoteFrom · 0), membership.strOkQ x := by
    intro xs x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact membership.quoteFrom_okQ y
  intro p hp
  unfold membership.memberMsQ at hp
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with ((⟨rfl | rfl⟩ | hp) | hp) | hp
  · exact ⟨by unfold membership.plainStr JsonScan.okB; dsimp only; decide, trivial⟩
  · refine ⟨by unfold membership.plainStr JsonScan.okB; dsimp only; decide, ?_⟩
    split
    · trivial
    · exact hstr _
  · split at hp
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp; subst hp
      exact ⟨by unfold membership.plainStr JsonScan.okB; dsimp only; decide, trivial⟩
    · cases hp
  · split at hp
    · cases hp
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp; subst hp
      exact ⟨by unfold membership.plainStr JsonScan.okB; dsimp only; decide, membership.quoteFrom_okQ _⟩
  · split at hp
    · cases hp
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp; subst hp
      exact ⟨by unfold membership.plainStr JsonScan.okB; dsimp only; decide, hstr _⟩

/-- **The scanner takes `json.Marshal` of any member whole**: `Valid` accepts it. -/
theorem membership.scanL_encB (pn : Bool) (mm : apply.MemberM) :
    scanL (membership.memberEncB pn mm) true = (0, (membership.memberEncB pn mm).length) := by
  rw [membership.memberEncB_eq_jobj]
  exact membership.scanL_jobjQ _ (membership.memberMsQ_ok pn mm)

theorem membership.memValid_encB (pn : Bool) (mm : apply.MemberM) :
    membership.memValid (membership.memberEncB pn mm) := by
  have h := membership.scanL_encB pn mm
  unfold membership.memValid JsonScan.scanF
  rw [h]
  refine ⟨rfl, ?_⟩
  unfold JsonScan.skipEnd
  simp

end EtcdGrove
end Perennial
