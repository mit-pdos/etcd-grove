/-
**What `getVersion`'s decoding of a member's `/version` answer gives** (#102 item 11, 2026-12-22):
`version.verDecode_body`: from the zero `Versions`, the valid bytes `b`, a prefix of an answer `w` a member may give
(`version.versionsBodyOk`), decoded without an error give this build's server version, or none. If `w`'s first
non-space byte is not `{`, `b` decodes to nothing (`null`) or to an error; else `w` is a prefix of a
`version.versionsJson v`, no proper prefix of which is valid (`JsonScan.container_prefix_eq`), and on the whole of
it (`versionsJson_scan`: one value) the decoder reads `v`'s strings back (`verDec_versionsJson`), over the object
toolkit of `HashKVRespJsonRT.lean` (`hkvR.objDec_jobj`). Pure. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.version.JsonDec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVRespJsonRT
public import Proof.encoding.json.ScanAppend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open models_lab.jsoncodec go_etcd_io.etcd.api.v3

section pure
variable [GooseExts]

/-- `versionsJson`'s members: plain keys, each value one JSON string. -/
def version.verMs (v : version.Versions) : List (List w8 × List w8) :=
  [(go!"etcdserver", jsonQuote v.Server'), (go!"etcdcluster", jsonQuote v.Cluster'),
   (go!"storage", jsonQuote v.Storage')]

theorem version.versionsJson_ms (v : version.Versions) :
    version.versionsJson v = hkvJObj (version.verMs v) := by
  rw [hkvJObj_fields]
  simp [version.versionsJson, version.verMs, hkvJFields, hkvJMember]

theorem version.jsonQuote_quoted (s : List w8) :
    jsonQuote s = membership.jquoted (quoteFrom s 0) := by
  simp [jsonQuote, membership.jquoted]

/-- **The scanner takes `json.Marshal` of a `Versions` whole.** -/
theorem version.versionsJson_scan (v : version.Versions) :
    JsonScan.scanL (version.versionsJson v) true = (0, (version.versionsJson v).length) := by
  have h : version.versionsJson v = membership.jobj
      [(go!"etcdserver", .str (quoteFrom v.Server' 0)), (go!"etcdcluster", .str (quoteFrom v.Cluster' 0)),
       (go!"storage", .str (quoteFrom v.Storage' 0))] := by
    unfold membership.jobj
    rw [membership.jmembers_cons']
    simp [version.versionsJson, membership.jmemT, membership.JVal.json, version.jsonQuote_quoted,
      membership.jquoted]
  rw [h]
  apply membership.scanL_jobjQ
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    exact ⟨hkvR.plain_lit _ (by dsimp only; decide), membership.quoteFrom_okQ _⟩

/-- `versionsJson v`'s member step, on its three keys. -/
def version.verStep (v : version.Versions) : List w8 → version.VerSt → version.VerSt := fun key st =>
  if key = go!"etcdserver" then ⟨{ st.v with Server' := quoteDec v.Server' 0 }, st.err⟩
  else if key = go!"etcdcluster" then ⟨{ st.v with Cluster' := quoteDec v.Cluster' 0 }, st.err⟩
  else ⟨{ st.v with Storage' := quoteDec v.Storage' 0 }, st.err⟩

theorem version.verS_at {bs X : List w8} {j : Nat} (s : List w8)
    (set : version.Versions → List w8 → version.Versions) (st : version.VerSt)
    (h : bs.drop j = jsonQuote s ++ X) :
    version.verS bs j set st = some (⟨set st.v (quoteDec s 0), st.err⟩, j + (jsonQuote s).length) := by
  have hj : version.jStr bs j = some (quoteDec s 0, W64 0, j + (jsonQuote s).length) :=
    membership.jStr_at s h
  unfold version.verS
  rw [hj]
  simp [show ¬ ((W64 0 : w64) = W64 2) by decide]

theorem version.ver_decOk (bs : List w8) (v : version.Versions) :
    hkvR.decOk version.verMember bs (version.verStep v) (version.verMs v) := by
  intro m hm
  have hq : ∀ s : List w8, ∃ c t, jsonQuote s = c :: t ∧ JsonScan.spB c = false := by
    intro s
    exact ⟨W8 34, quoteFrom s 0 ++ [W8 34], by simp [jsonQuote], by decide⟩
  simp only [version.verMs, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · refine ⟨hkvR.plain_lit _ (by dsimp only; decide), hq _, fun j X st h _ => ?_⟩
    dsimp only at h ⊢
    unfold version.verMember version.verStep
    rw [if_pos rfl, if_pos rfl]
    exact version.verS_at _ _ st h
  · refine ⟨hkvR.plain_lit _ (by dsimp only; decide), hq _, fun j X st h _ => ?_⟩
    dsimp only at h ⊢
    unfold version.verMember version.verStep
    rw [if_neg (by decide), if_pos rfl, if_neg (by decide), if_pos rfl]
    exact version.verS_at _ _ st h
  · refine ⟨hkvR.plain_lit _ (by dsimp only; decide), hq _, fun j X st h _ => ?_⟩
    dsimp only at h ⊢
    unfold version.verMember version.verStep
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl, if_neg (by decide), if_neg (by decide)]
    exact version.verS_at _ _ st h

/-- **The generated decoder reads `json.Marshal` of a `Versions` back**: no error, its three strings as the
string decoder gives them (`quoteDec`). -/
theorem version.verDec_versionsJson (v v0 : version.Versions) :
    version.verDecode v0 (version.versionsJson v) =
      ⟨⟨quoteDec v.Server' 0, quoteDec v.Cluster' 0, quoteDec v.Storage' 0⟩, false⟩ := by
  unfold version.verDecode version.verDec
  rw [hkvR.objDec_jobj _ _ (version.versionsJson v) [] 0 _ (version.verStep v) (version.verMs v)
    (by rw [version.versionsJson_ms]; simp) (version.ver_decOk _ v)]
  have k1 : (go!"etcdcluster" = go!"etcdserver") = False := by decide
  have k2 : (go!"storage" = go!"etcdserver") = False := by decide
  have k3 : (go!"storage" = go!"etcdcluster") = False := by decide
  simp only [version.verMs, version.verStep, List.foldl_cons, List.foldl_nil, k1, k2, k3, ↓reduceIte]

/-- The first non-space byte of `b` is that of any list it is a prefix of. -/
theorem version.head_dropWhile {b w : List w8} {c : w8} (hp : b <+: w)
    (hc : b[JsonScan.skipEnd b 0]? = some c) : (w.dropWhile JsonScan.spB).head? = some c := by
  obtain ⟨t, rfl⟩ := hp
  have hns := JsonScan.skipEnd_ns b 0 c hc
  have hsk : JsonScan.skipEnd b 0 = (b.takeWhile JsonScan.spB).length := by simp [JsonScan.skipEnd]
  rw [hsk] at hc
  have hlt := lt_of_getElem? hc
  have hd : ∀ l : List w8, l.dropWhile JsonScan.spB = l.drop (l.takeWhile JsonScan.spB).length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => by_cases ha : JsonScan.spB a = true <;> simp [ha, ih]
  rw [hd, JsonScan.apL_tw _ b t hlt, List.head?_drop, JsonScan.apL_get t hc]

/-- **What a member's `/version` answer decodes to**: see the file header. -/
theorem version.verDecode_body {b w : List w8} (hv : validL b)
    (he : (version.verDecode (zero_val version.Versions) b).err = false) (hp : b <+: w)
    (hw : version.versionsBodyOk w) :
    (version.verDecode (zero_val version.Versions) b).v.Server' = go!"3.8.0-alpha.0" ∨
      (version.verDecode (zero_val version.Versions) b).v.Server' = go!"" := by
  have hs := etcdserverpb.scanL_of_validL hv
  rcases hw with hw | ⟨v, hsv, hw⟩
  · right
    obtain ⟨j, c, ha, hend⟩ := top_at b hs
    obtain ⟨-, rfl, hc, -⟩ := dAt_some ha
    have hne : c ≠ W8 123 := by
      rintro rfl; exact hw (version.head_dropWhile hp hc)
    unfold version.verDecode version.verDec etcdserverpb.objDec at he ⊢
    rw [ha] at he ⊢
    dsimp only at he ⊢
    by_cases hn : c = W8 110
    · rw [if_pos hn]; rfl
    · rw [if_neg hn, if_pos hne, hend] at he
      cases he
  · left
    have hb : b = version.versionsJson v := by
      have hj : version.versionsJson v = 123#8 :: (version.versionsJson v).tail := by
        simp [version.versionsJson]
      have hfull := version.versionsJson_scan v
      have hp' := hp.trans hw
      rw [hj] at hfull hp' ⊢
      exact JsonScan.container_prefix_eq (Or.inr rfl) hfull hp' hs
    rw [hb, version.verDec_versionsJson]
    dsimp only
    rw [hsv]
    exact quoteDec_utf8_0 _ (by decide)

end pure

end EtcdGrove
end Perennial
