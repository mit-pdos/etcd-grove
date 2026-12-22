/-
The round trip of a member record through the encoding/json model (#24 J2, for #34's bootstrap): the
JSON `json.Marshal(*Member)` writes (`membership.memberJsonM`, the bytes of `memberJson` at a non-nil
peer-URL slice) decodes, by `membership.ccDecode`, into a zero `ConfigChangeContext`, back to the
member with `IsPromote` false (`membership.ccDecode_memberJsonM`), when its name and URLs are plain
(`membership.memberPlain`: `JsonScan.plainEnc` bytes, written as they are).

The general facts it rests on (in `Net/Proof/models_lab/jsoncodec/FlatObj.lean` since 2026-12-22): the scanner (`JsonScan.scanL`) accepts the compact JSON of any object
of plain keys and values (`membership.scanL_jobj`); the JSON of such objects is injective
(`membership.jobj_inj`), so `ccDecode` of the JSON of an object it covers is that object's decoding
(`membership.ccDecode_jobj`). The scanner lemmas follow the `dsv-vr` kit's
`Dsverify/.../go_vsr/Proof/jsoncodec/ScanLemmas.lean` and `Inj.lean` (`full_v`, `split_v`,
`split_q`, `decN_inj`), over membership's flat values (`JVal`: no nested objects; booleans and
`null`). Pure.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonDec
public import Net.Proof.models_lab.jsoncodec.Scan.Steps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Json

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open JsonScan

/-! ## `ccDecode` of an object's JSON -/

theorem membership.ccSet_ok {k : List w8} {v : membership.JVal} {r r' : membership.CcM}
    (h : membership.ccSet k v r = some r') : membership.plainStr k ∧ v.ok := by
  refine ⟨membership.ccSet_key_plain h, ?_⟩
  unfold membership.ccSet at h
  cases v with
  | str s =>
    by_cases h4 : k = go!"name"
    · subst h4
      simp only [show (go!"name" : List w8) ≠ go!"id" by decide,
        show (go!"name" : List w8) ≠ go!"peerURLs" by decide,
        show (go!"name" : List w8) ≠ go!"isLearner" by decide, ite_false, ite_true] at h
      simp only [membership.JVal.ok]
      by_cases hp : membership.plainStr s
      · exact hp
      · rw [if_neg hp] at h; cases h
    · simp only [membership.strsOf, h4, ite_false, Option.map_none] at h
      repeat (first | (split at h <;> try cases h) | cases h)
  | arr xs =>
    simp only [membership.JVal.ok]
    by_cases hp : ∀ x ∈ xs, membership.plainStr x
    · exact hp
    · simp only [membership.strsOf] at h
      rw [if_neg hp] at h
      repeat (first | (split at h <;> try cases h) | cases h)
  | _ => simp [membership.JVal.ok]

theorem membership.ccFold_ok (ms : List (List w8 × membership.JVal)) (r r' : membership.CcM)
    (h : membership.ccFold ms r = some r') : membership.msOk ms := by
  induction ms generalizing r with
  | nil => intro p hp; cases hp
  | cons p ms ih =>
    obtain ⟨k, v⟩ := p
    simp only [membership.ccFold] at h
    cases hs : membership.ccSet k v r with
    | none => rw [hs] at h; cases h
    | some r1 =>
      rw [hs] at h
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact membership.ccSet_ok hs
      · exact ih r1 h q hq

theorem membership.ccObjOk_msOk {ms : List (List w8 × membership.JVal)}
    (h : membership.ccObjOk ms) : membership.msOk ms := by
  obtain ⟨-, hs⟩ := h
  cases hf : membership.ccFold ms membership.ccZero with
  | none => rw [hf] at hs; cases hs
  | some r => exact membership.ccFold_ok ms _ r hf

/-- **`ccDecode` of the JSON of an object it covers is that object's decoding.** -/
theorem membership.ccDecode_jobj (ms : List (List w8 × membership.JVal))
    (h : membership.ccObjOk ms) :
    membership.ccDecode (membership.jobj ms) = membership.ccFold ms membership.ccZero := by
  have hok := membership.ccObjOk_msOk h
  have hh : JsonScan.scanL (membership.jobj ms) true = (0, (membership.jobj ms).length) ∧
      ∃ ms', membership.ccObjOk ms' ∧ membership.jobj ms' = membership.jobj ms :=
    ⟨membership.scanL_jobj ms hok, ms, h, rfl⟩
  unfold membership.ccDecode
  rw [dif_pos hh]
  have hc := Classical.choose_spec hh.2
  rw [membership.jobj_inj _ _ (membership.ccObjOk_msOk hc.1) hok hc.2]

/-! ## A member's JSON -/

/-- The name and every URL of the member are plain (`JsonScan.plainEnc` bytes, which the encoder
writes as they are). -/
def membership.memberPlain (m : apply.MemberM) : Prop :=
  (∀ c ∈ m.name, plainEnc c) ∧ (∀ u ∈ m.peerURLs, ∀ c ∈ u, plainEnc c) ∧
    (∀ u ∈ m.clientURLs, ∀ c ∈ u, plainEnc c)

/-- The members of `json.Marshal(*Member)`'s object, at a non-nil peer-URL slice: `id`,
`peerURLs`, `isLearner` if set, `name` if not empty, `clientURLs` if any. -/
def membership.memberMs (m : apply.MemberM) : List (List w8 × membership.JVal) :=
  [(go!"id", .num (uint.nat m.id)), (go!"peerURLs", .arr m.peerURLs)] ++
    (if m.isLearner then [(go!"isLearner", .bool true)] else []) ++
    (if m.name = [] then [] else [(go!"name", .str m.name)]) ++
    (if m.clientURLs = [] then [] else [(go!"clientURLs", .arr m.clientURLs)])

/-- **`json.Marshal(*Member)` of a member record** whose peer-URL slice is not nil (and whose
client-URL slice is not nil when it holds some): `memberJson` of a value with these fields
(`membership.memberJson_eq_M`). -/
def membership.memberJsonM (m : apply.MemberM) : List w8 := membership.jobj (membership.memberMs m)

theorem membership.plainEnc_okB {c : w8} (h : plainEnc c) : okB c := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  refine ⟨h1, h2, ?_, ?_⟩
  · intro e; subst e; exact h3 rfl
  · intro e; subst e; exact h4 rfl

theorem membership.ccFold_append (a b : List (List w8 × membership.JVal)) (r : membership.CcM) :
    membership.ccFold (a ++ b) r = (membership.ccFold a r).bind (membership.ccFold b) := by
  induction a generalizing r with
  | nil => rfl
  | cons p a ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.cons_append, membership.ccFold]
    cases membership.ccSet k v r with
    | none => rfl
    | some r1 => simp only [Option.bind_some]; exact ih r1

theorem membership.ccFold_memberMs (m : apply.MemberM) (h : membership.memberPlain m)
    (hpn : m.peerNil = false) :
    membership.ccFold (membership.memberMs m) membership.ccZero = some ⟨m, false⟩ := by
  obtain ⟨hn, hp, hc⟩ := h
  have pn : membership.plainStr m.name := fun c hc' => membership.plainEnc_okB (hn c hc')
  have pp : ∀ x ∈ m.peerURLs, membership.plainStr x :=
    fun x hx c hc' => membership.plainEnc_okB (hp x hx c hc')
  have pc : ∀ x ∈ m.clientURLs, membership.plainStr x :=
    fun x hx c hc' => membership.plainEnc_okB (hc x hx c hc')
  have hid : uint.nat m.id < 2 ^ 64 := by word
  have hid2 : W64 ((uint.nat m.id : Nat) : Int) = m.id := by word
  obtain ⟨id, ps, il, nm, cs, pnl⟩ := m
  simp only at pn pp pc hid hid2 hpn
  subst hpn
  unfold membership.memberMs
  simp only [membership.ccFold_append]
  simp only [membership.ccFold, membership.ccSet, ite_true, hid, hid2, membership.strsOf,
    Option.map_some, Option.bind_some]
  rw [if_pos pp]
  simp only [Option.map_some, Option.bind_some]
  cases il <;> by_cases hnm : nm = [] <;> by_cases hcs : cs = [] <;>
    simp [hnm, hcs, membership.ccFold, membership.ccSet, membership.strsOf, membership.ccZero,
      if_pos pn, if_pos pc, membership.JVal.isNull]

theorem membership.memberMs_ccObjOk (m : apply.MemberM) (h : membership.memberPlain m) :
    membership.ccObjOk (membership.memberMs m) := by
  refine ⟨?_, by
    have e := membership.ccFold_memberMs { m with peerNil := false } h rfl
    show (membership.ccFold (membership.memberMs { m with peerNil := false })
      membership.ccZero).isSome = true
    rw [e]; rfl⟩
  unfold membership.memberMs
  cases m.isLearner <;> by_cases hnm : m.name = [] <;> by_cases hcs : m.clientURLs = [] <;>
    simp only [hnm, hcs, ite_true, ite_false, Bool.false_eq_true, List.nil_append, List.append_nil,
      List.cons_append, List.map_cons, List.map_nil] <;> decide

/-- **The round trip**: `json.Unmarshal` of `json.Marshal(*Member)` into a zero
`ConfigChangeContext` gives back the member, `IsPromote` false, when its strings are plain. -/
theorem membership.ccDecode_memberJsonM (m : apply.MemberM) (h : membership.memberPlain m)
    (hpn : m.peerNil = false) :
    membership.ccDecode (membership.memberJsonM m) = some ⟨m, false⟩ := by
  unfold membership.memberJsonM
  rw [membership.ccDecode_jobj _ (membership.memberMs_ccObjOk m h), membership.ccFold_memberMs m h hpn]

theorem membership.ccContextOf_memberJsonM (m : apply.MemberM) (h : membership.memberPlain m) :
    membership.ccContextOf (membership.memberJsonM m) = some (m.id, false) := by
  have e : membership.memberJsonM m = membership.memberJsonM { m with peerNil := false } := rfl
  have e2 := membership.ccDecode_memberJsonM { m with peerNil := false } h rfl
  unfold membership.ccContextOf; rw [e, e2]; rfl

theorem membership.ccMemberOf_memberJsonM (m : apply.MemberM) (h : membership.memberPlain m)
    (hpn : m.peerNil = false) :
    membership.ccMemberOf (membership.memberJsonM m) = m := by
  unfold membership.ccMemberOf; rw [membership.ccDecode_memberJsonM m h hpn]; rfl

/-! ## The encoder's bytes -/

theorem membership.jsonStrs_plain (xs : List GoString) (h : ∀ u ∈ xs, ∀ c ∈ u, plainEnc c) :
    membership.jsonStrs xs = membership.jstrs xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [membership.jsonStrs_cons, membership.jstrs_cons,
      models_lab.jsoncodec.jsonQuote_plain x (h x (by simp)), ih (fun u hu => h u (by simp [hu]))]
    simp [membership.jquoted]

theorem membership.jsonStrSlice_plain (xs : List GoString) (h : ∀ u ∈ xs, ∀ c ∈ u, plainEnc c) :
    membership.jsonStrSlice false xs = (membership.JVal.arr xs).json := by
  simp [membership.jsonStrSlice, membership.JVal.json, membership.jsonStrs_plain xs h]

/-- **`memberJsonM` is the encoder's bytes** (`json.Marshal(*Member)`, `memberJson`) of a member
value whose fields are `m`'s, at a non-nil peer-URL slice (and a non-nil client-URL slice when it
holds some). -/
theorem membership.memberJson_eq_M [GooseExts]
    (v : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member) (ps cs : List GoString)
    (hp : v.RaftAttributes'.PeerURLs' ≠ slice.nil) (hc : cs ≠ [] → v.Attributes'.ClientURLs' ≠ slice.nil)
    (h : membership.memberPlain ⟨v.ID', ps, v.RaftAttributes'.IsLearner', v.Attributes'.Name', cs, false⟩) :
    membership.memberJson v ps cs =
      membership.memberJsonM ⟨v.ID', ps, v.RaftAttributes'.IsLearner', v.Attributes'.Name', cs, false⟩ := by
  obtain ⟨hn, hps, hcs⟩ := h
  simp only at hn hps hcs
  have hq := models_lab.jsoncodec.jsonQuote_plain _ hn
  unfold membership.memberJson membership.memberFieldsJson membership.memberJsonM membership.jobj
    membership.memberMs
  simp only [decide_eq_false hp, membership.jsonStrSlice_plain ps hps,
    models_lab.jsoncodec.decU64_eq_decN]
  by_cases hcs0 : cs = []
  · subst hcs0
    rcases hb : v.RaftAttributes'.IsLearner' with _ | _ <;>
      by_cases hnm : v.Attributes'.Name' = [] <;>
      simp [hnm, hq, membership.jmembers, membership.jquoted, membership.JVal.json]
  · rw [decide_eq_false (hc hcs0), membership.jsonStrSlice_plain cs hcs]
    rcases hb : v.RaftAttributes'.IsLearner' with _ | _ <;>
      by_cases hnm : v.Attributes'.Name' = [] <;>
      simp [hnm, hcs0, hq, membership.jmembers, membership.jquoted, membership.JVal.json]

end EtcdGrove
end Perennial
