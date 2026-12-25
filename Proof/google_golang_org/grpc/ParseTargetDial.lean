/-
**What `url.Parse` gives of grpc's dial targets** (#81 nc, 2026-12-03; pure): the facts
`initParsedTargetAndResolverBuilder`'s proof needs of `url.Parse`'s model (`Proof/net/url/ParseDefs.lean`),
for the three forms of `NewClient`'s targets (`dialTargetOk`, `Proof/google_golang_org/grpc/InvDial.lean`):

* `scheme:///z` for a lower-case scheme (`grpcSchemeOk`): no host, its path `/` and `z`'s part before
  its query (`parseF_schemeRoot`); so `passthrough:///a` parses to the scheme `passthrough` and the
  endpoint `a` (`parseURL_passthrough`), for `a` of `passthroughByteOk` bytes;
* a target whose first byte is a digit parses with no scheme, or not at all (`parseURL_digit_scheme`);
* `scheme://h/p` (`grpcTargetHostOk`): it parses to the scheme `scheme`, or not at all, and then neither
  does grpc's fallback `ds:///scheme://h/p` for any lower-case default scheme `ds`
  (`parseURL_hostTarget_ok`, `parseURL_hostTarget_fallback`), and neither reaches a branch the model
  excludes (`parseOk`).
-/
module

public import Proof.google_golang_org.grpc.ParseOkDial
public import Proof.net.url.ParseLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace net.url

/-! ### One-byte separators after a prefix that does not hold them -/

theorem index_single_append (p s : GoString) (c : w8) (hp : c ∉ p) :
    internal.bytealg.index (p ++ s) [c] =
      if 0 ≤ internal.bytealg.index s [c] then internal.bytealg.index s [c] + p.length else -1 := by
  have h := internal.bytealg.index_drop (p ++ s) [c] p.length (fun k hk hpre => by
    rw [internal.bytealg.singleton_prefix_drop, List.getElem?_append_left hk] at hpre
    exact hp (List.mem_of_getElem? hpre))
  rw [h, List.drop_left]

theorem cut_single_append (p s : GoString) (c : w8) (hp : c ∉ p) :
    internal.stringslite.cut (p ++ s) [c] =
      (p ++ (internal.stringslite.cut s [c]).1, (internal.stringslite.cut s [c]).2.1,
        (internal.stringslite.cut s [c]).2.2) := by
  unfold internal.stringslite.cut
  rw [index_single_append p s c hp]
  rcases internal.bytealg.index_cases s [c] with ⟨i, hi, -, -⟩ | ⟨hi, -⟩
  · rw [hi]
    simp only [Int.natCast_nonneg, ↓reduceIte, List.length_singleton]
    have h1 : ((i : Int) + (p.length : Int)).toNat = p.length + i := by omega
    rw [h1, List.take_append, List.drop_append, List.take_of_length_le (by omega),
      List.drop_of_length_le (by omega)]
    simp only [Nat.add_sub_cancel_left, List.nil_append, show p.length + i + 1 - p.length = i + 1 by omega]
    rw [ite_eq_left (by omega)]
    simp only [Int.toNat_natCast]
  · rw [hi]
    simp

theorem count_single_append (p s : GoString) (c : w8) (hp : c ∉ p) :
    strings.count (p ++ s) [c] = strings.count s [c] := by
  unfold strings.count
  simp only [reduceCtorEq, ↓reduceIte]
  rw [strings.countOcc_single c _ (p ++ s) (Nat.le_refl _), strings.countOcc_single c _ s (Nat.le_refl _),
    List.count_append, List.count_eq_zero.2 hp, Nat.zero_add]

theorem suffix_single_append (p s : GoString) (c : w8) (hp : c ∉ p) :
    [c] <:+ (p ++ s) ↔ [c] <:+ s := by
  rw [List.singleton_suffix_iff_getLast?_eq_some, List.singleton_suffix_iff_getLast?_eq_some,
    List.getLast?_append]
  cases hs : s.getLast? with
  | some x => simp
  | none =>
    simp only [Option.none_or, reduceCtorEq, iff_false]
    intro hl
    exact hp (List.mem_of_getLast? hl)

/-- The query split of a rest whose prefix holds no `?`. -/
theorem queryOf_append (p s : GoString) (hp : W8 63 ∉ p) :
    queryOf (p ++ s) = (p ++ (queryOf s).1, (queryOf s).2) := by
  unfold queryOf
  have hsuf := suffix_single_append p s (W8 63) hp
  have hcnt := count_single_append p s (W8 63) hp
  have hq : go!"?" = [W8 63] := rfl
  have hc := cut_single_append p s (W8 63) hp
  rw [← hq] at hsuf hcnt hc
  by_cases h : go!"?" <:+ s ∧ strings.count s go!"?" = 1
  · have hne : s ≠ [] := by
      rintro rfl; have := h.1.length_le; simp at this
    rw [ite_eq_left (by rw [hsuf, hcnt]; exact h), ite_eq_left h, List.dropLast_append_of_ne_nil hne]
  · rw [ite_eq_right (by rw [hsuf, hcnt]; exact h), ite_eq_right h]
    dsimp only
    rw [hc]

theorem queryOf_nil : queryOf [] = ([], [], false) := by
  unfold queryOf
  rw [ite_eq_right (by simp)]
  have h : internal.bytealg.index [] go!"?" = -1 := by decide
  simp [internal.stringslite.cut, h]

/-! ### `unescape` in path mode, over bytes without `%` -/

theorem unescCheck_path_append (p x : GoString) (h : ∀ c ∈ p, c ≠ W8 37) :
    unescCheck mPath (p ++ x) = unescCheck mPath x := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    have hc : c ≠ W8 37 := h c List.mem_cons_self
    have ih' := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    rw [List.cons_append]
    conv => lhs; unfold unescCheck
    have hb : (c == W8 37) = false := by simpa using hc
    rw [ite_eq_right (by rw [hb]; decide)]
    have e1 : (mPath == mHost) = false := rfl
    have e2 : (mPath == mZone) = false := rfl
    simp only [e1, e2, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih', ite_self]

theorem unescDecode_path_noPct (s : GoString) (h : ∀ c ∈ s, c ≠ W8 37) :
    unescDecode mPath s = s := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    have hc : c ≠ W8 37 := h c List.mem_cons_self
    have ih' := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    unfold unescDecode
    have hb : (c == W8 37) = false := by simpa using hc
    rw [ite_eq_right (by rw [hb]; decide)]
    split
    · rename_i h43
      have : c = W8 43 := by simpa using h43
      subst this
      rw [ih']; rfl
    · rw [ih']

theorem unescapeF_path_noPct (s : GoString) (h : ∀ c ∈ s, c ≠ W8 37) :
    unescapeF s mPath = .ok s := by
  unfold unescapeF
  rw [show s = s ++ [] from (List.append_nil s).symm, unescCheck_path_append s [] h]
  simp only [List.append_nil]
  rw [show unescCheck mPath [] = none from rfl, unescDecode_path_noPct s h]

/-- `setPath` fails on `p ++ x`, for a `p` without `%`, exactly when it fails on `x`. -/
theorem setRawF_path_append_none (p x : GoString) (h : ∀ c ∈ p, c ≠ W8 37) :
    setRawF (p ++ x) mPath = none ↔ setRawF x mPath = none := by
  unfold setRawF unescapeF
  rw [unescCheck_path_append p x h]
  cases unescCheck mPath x <;> simp

/-! ### Schemes -/

theorem grpcSchemeOk_byte (s : GoString) (h : EtcdGrove.grpcSchemeOk s) :
    ∀ c ∈ s, isLetter c = true ∨ isSchemeRest c = true := by
  intro c hc
  have hz : uint.Z c = (c.toNat : Int) := rfl
  rcases h.2.2 c hc with h1 | h1 | h1 | h1 | h1
  · left; simp only [isLetter, hz, decide_eq_true_eq]
    rw [BitVec.le_def, BitVec.le_def] at h1; left; simp at h1; omega
  · right; simp only [isSchemeRest, hz, decide_eq_true_eq]
    rw [BitVec.le_def, BitVec.le_def] at h1; left; simp at h1; omega
  · right; simp only [isSchemeRest, decide_eq_true_eq]; right; left; exact h1
  · right; simp only [isSchemeRest, decide_eq_true_eq]; right; right; left; exact h1
  · right; simp only [isSchemeRest, decide_eq_true_eq]; right; right; right; exact h1

private theorem getSchemeAux_colon (raw r : GoString) :
    ∀ (u : List w8) (i : Nat), 0 < i → (∀ c ∈ u, isLetter c = true ∨ isSchemeRest c = true) →
      getSchemeAux raw i (u ++ 58#8 :: r) = some (raw.take (i + u.length), raw.drop (i + u.length + 1))
  | [], i, hi, _ => by
    simp only [List.nil_append, List.length_nil, Nat.add_zero]
    unfold getSchemeAux
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by omega)]
  | c :: u, i, hi, hu => by
    rw [List.cons_append]
    unfold getSchemeAux
    have ih := getSchemeAux_colon raw r u (i + 1) (by omega) (fun d hd => hu d (List.mem_cons_of_mem _ hd))
    rw [show i + (c :: u).length = i + 1 + u.length by simp; omega]
    rcases hu c List.mem_cons_self with h | h
    · rw [ite_eq_left h, ih]
    · by_cases hl : isLetter c = true
      · rw [ite_eq_left hl, ih]
      · rw [ite_eq_right hl, ite_eq_left h, ite_eq_right (by omega), ih]

theorem getSchemeF_colon (s r : GoString) (h : EtcdGrove.grpcSchemeOk s) :
    getSchemeF (s ++ 58#8 :: r) = some (s, r) := by
  obtain ⟨hne, hfirst, hall⟩ := h
  obtain ⟨c, u, rfl⟩ : ∃ c u, s = c :: u := by
    cases s with
    | nil => exact absurd rfl hne
    | cons c u => exact ⟨c, u, rfl⟩
  have hc : isLetter c = true := by
    have hz : uint.Z c = (c.toNat : Int) := rfl
    have h1 := hfirst c (by simp)
    simp only [isLetter, hz, decide_eq_true_eq]
    rw [BitVec.le_def, BitVec.le_def] at h1; left; simp at h1; omega
  have hb := grpcSchemeOk_byte (c :: u) ⟨hne, hfirst, hall⟩
  unfold getSchemeF
  rw [List.cons_append]
  unfold getSchemeAux
  rw [ite_eq_left hc, getSchemeAux_colon _ r u 1 (by omega) (fun d hd => hb d (List.mem_cons_of_mem _ hd))]
  have e1 : (c :: (u ++ 58#8 :: r)).take (1 + u.length) = c :: u := by
    rw [show 1 + u.length = u.length + 1 by omega, List.take_succ_cons, List.take_left]
  have e2 : (c :: (u ++ 58#8 :: r)).drop (1 + u.length + 1) = r := by
    rw [show 1 + u.length + 1 = u.length + 1 + 1 by omega, List.drop_succ_cons,
      show u ++ 58#8 :: r = (u ++ [58#8]) ++ r by simp,
      show u.length + 1 = (u ++ [58#8]).length by simp, List.drop_left]
  rw [e1, e2]

theorem lowerAscii_schemeOk (s : GoString) (h : EtcdGrove.grpcSchemeOk s) : lowerAscii s = s := by
  unfold lowerAscii
  conv => rhs; rw [← List.map_id s]
  apply List.map_congr_left
  intro c hc
  unfold lowerByte
  rw [ite_eq_right]
  · rfl
  · rintro ⟨h1, h2⟩
    rw [BitVec.le_def] at h1 h2
    rcases h.2.2 c hc with h3 | h3 | h3 | h3 | h3
    · rw [BitVec.le_def, BitVec.le_def] at h3; simp at h1 h2 h3; omega
    · rw [BitVec.le_def, BitVec.le_def] at h3; simp at h1 h2 h3; omega
    · subst h3; revert h1; decide
    · subst h3; revert h1; decide
    · subst h3; revert h1; decide

theorem containsCTL_append (p s : GoString) : containsCTL (p ++ s) = (containsCTL p || containsCTL s) := by
  simp [containsCTL, List.any_append]

theorem containsCTL_schemeOk (s : GoString) (h : EtcdGrove.grpcSchemeOk s) : containsCTL s = false := by
  unfold containsCTL
  rw [List.any_eq_false]
  intro c hc
  unfold ctlByte
  simp only [decide_eq_true_eq, not_or]
  rcases h.2.2 c hc with h3 | h3 | h3 | h3 | h3
  · rw [BitVec.le_def, BitVec.le_def] at h3
    constructor
    · rw [BitVec.lt_def]; simp at h3 ⊢; omega
    · rintro rfl; revert h3; decide
  · rw [BitVec.le_def, BitVec.le_def] at h3
    constructor
    · rw [BitVec.lt_def]; simp at h3 ⊢; omega
    · rintro rfl; revert h3; decide
  · subst h3; decide
  · subst h3; decide
  · subst h3; decide

/-! ### `ds:///z`: an empty authority -/

theorem parseAuthorityF_nil (sch : GoString) : parseAuthorityF sch [] = .ok (none, []) := by
  have h1 : strings.lastIndex [] go!"@" = -1 := by decide
  have h2 : strings.lastIndex [] go!"[" = -1 := by decide
  have h3 : internal.bytealg.index [] go!":" = -1 := by decide
  unfold parseAuthorityF parseHostF
  simp only [h1]
  rfl

/-- The record `parse` makes of `ds:///z` before `setPath`. -/
def schemeRootRec (ds z : GoString) : URLRec :=
  { scheme := ds, rawQuery := (queryOf z).snd.fst, forceQuery := (queryOf z).snd.snd, user := none, host := [] }

/-- **`ds:///z`, `ds` a lower-case scheme**: no control byte, the URL with the scheme `ds`, no user,
an empty host and the path of `/` and the part of `z` before its query (through `setPath`); or an
error, for a control byte in `z`. -/
theorem parseF_schemeRoot (ds z : GoString) (h : EtcdGrove.grpcSchemeOk ds) :
    parseF (ds ++ go!":///" ++ z) =
      if containsCTL z then .err
      else withPath (schemeRootRec ds z) (W8 47 :: (queryOf z).fst) := by
  unfold parseF
  have hctl : containsCTL (ds ++ go!":///" ++ z) = containsCTL z := by
    rw [containsCTL_append, containsCTL_append, containsCTL_schemeOk ds h]
    rfl
  rw [hctl]
  by_cases hz : containsCTL z = true
  · rw [ite_eq_left hz, ite_eq_left hz]
  rw [ite_eq_right hz, ite_eq_right hz]
  have hne : ds ≠ [] := h.1
  rw [ite_eq_right (by
    intro he
    have := congrArg List.length he
    simp at this
    cases ds with
    | nil => exact hne rfl
    | cons _ _ => simp at this; omega)]
  rw [show ds ++ go!":///" ++ z = ds ++ 58#8 :: (go!"///" ++ z) by simp,
    getSchemeF_colon ds _ h]
  dsimp only
  rw [lowerAscii_schemeOk ds h, queryOf_append go!"///" z (by decide)]
  unfold parseRest
  dsimp only
  rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_left ⟨Or.inl hne, by simp⟩]
  have hidx : internal.bytealg.index (List.drop 2 (go!"///" ++ (queryOf z).1)) go!"/" = 0 :=
    internal.bytealg.index_eq_of _ _ 0 (by simp) (by intro j hj; omega)
  rw [hidx]
  simp only [show (0 : Int) ≤ 0 from Int.le_refl 0, ↓reduceIte, Int.toNat_zero, List.take_zero,
    List.drop_zero]
  rw [parseAuthorityF_nil]
  simp only [URes.bind]
  rfl

theorem parseF_schemeRoot_not_excluded (ds z : GoString) (h : EtcdGrove.grpcSchemeOk ds) :
    (parseF (ds ++ go!":///" ++ z)).isExcluded = false := by
  rw [parseF_schemeRoot ds z h]
  split
  · rfl
  · exact withPath_not_excluded _ _

/-- The scheme of what `withPath` makes is its record's. -/
theorem withPath_scheme (r r' : URLRec) (rest : GoString) (h : withPath r rest = .ok r') :
    r'.scheme = r.scheme := by
  unfold withPath at h
  split at h
  · cases h; rfl
  · cases h

theorem withPath_path (r r' : URLRec) (rest : GoString) (h : withPath r rest = .ok r')
    (hp : ∀ c ∈ rest, c ≠ W8 37) : r'.path = rest ∧ r'.opaque' = r.opaque' := by
  unfold withPath setRawF at h
  rw [unescapeF_path_noPct rest hp] at h
  cases h
  exact ⟨rfl, rfl⟩

theorem unescDecode_host_noPct (s : GoString) (h : ∀ c ∈ s, c ≠ W8 37) :
    unescDecode mHost s = s := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    have hc : c ≠ W8 37 := h c List.mem_cons_self
    have ih' := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    unfold unescDecode
    have hb : (c == W8 37) = false := by simpa using hc
    rw [ite_eq_right (by rw [hb]; decide)]
    split
    · rename_i h43
      have : c = W8 43 := by simpa using h43
      subst this
      rw [ih']; rfl
    · rw [ih']

theorem lastIndex_single_neg (s : GoString) (c : w8) (hc : c ∉ s) : strings.lastIndex s [c] = -1 := by
  have hb := lastIndex_bounds s [c]
  refine Classical.byContradiction fun hne => ?_
  have h0 : 0 ≤ strings.lastIndex s [c] := by omega
  have := lastIndex_found s [c] h0
  rw [internal.bytealg.singleton_prefix_drop] at this
  exact hc (List.mem_of_getElem? this)

theorem index_single_neg (s : GoString) (c : w8) (hc : c ∉ s) : internal.bytealg.index s [c] = -1 :=
  internal.bytealg.index_eq_neg _ _ (fun j hj => by
    rw [internal.bytealg.singleton_prefix_drop] at hj
    exact hc (List.mem_of_getElem? hj))

/-- `withPath` fails on `p1 ++ z` exactly when it fails on `p2 ++ z`, for prefixes without `%`. -/
theorem withPath_err_iff (r r' : URLRec) (p1 p2 z : GoString) (h1 : ∀ c ∈ p1, c ≠ W8 37)
    (h2 : ∀ c ∈ p2, c ≠ W8 37) : withPath r (p1 ++ z) = .err ↔ withPath r' (p2 ++ z) = .err := by
  have e : ∀ (q : URLRec) (s : GoString), withPath q s = .err ↔ setRawF s mPath = none := by
    intro q s
    unfold withPath
    split <;> simp_all
  rw [e, e, setRawF_path_append_none p1 z h1, setRawF_path_append_none p2 z h2]

/-- The end of `url.Parse` (the fragment) fails or not whatever the record. -/
theorem fragBind_err (f : GoString) (r r' : URLRec)
    (h : (if f = [] then URes.ok r else match setRawF f mFragment with
      | some (a, b) => URes.ok { r with fragment := a, rawFragment := b }
      | none => URes.err) = URes.err) :
    (if f = [] then URes.ok r' else match setRawF f mFragment with
      | some (a, b) => URes.ok { r' with fragment := a, rawFragment := b }
      | none => URes.err) = URes.err := by
  split at h
  · cases h
  · rw [ite_eq_right (by assumption)]
    split at h
    · cases h
    · rfl

theorem parseURL_scheme_of (raw : GoString) (r : URLRec) (h : parseURL raw = .ok r) :
    ∃ r0, parseF (internal.stringslite.cut raw go!"#").1 = .ok r0 ∧ r.scheme = r0.scheme := by
  unfold parseURL at h
  dsimp only at h
  cases hF : parseF (internal.stringslite.cut raw go!"#").1 with
  | ok r0 =>
    refine ⟨r0, rfl, ?_⟩
    rw [hF] at h
    simp only [URes.bind] at h
    split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h
  | err => rw [hF] at h; cases h
  | excluded => rw [hF] at h; cases h

theorem parseRest_scheme (sch : GoString) (q : GoString × GoString × Bool) (r : URLRec)
    (h : parseRest sch q = .ok r) : r.scheme = sch := by
  unfold parseRest at h
  dsimp only at h
  split at h
  · cases h; rfl
  split at h
  · cases h
  split at h
  · cases hA : parseAuthorityF sch _ with
    | ok uh => rw [hA] at h; simp only [URes.bind] at h; exact withPath_scheme _ _ _ h
    | err => rw [hA] at h; cases h
    | excluded => rw [hA] at h; cases h
  · exact withPath_scheme _ _ _ h

end net.url

namespace EtcdGrove

open net.url

/-- The bytes of a passthrough address. -/
theorem passthroughByteOk_facts (b : w8) (hb : passthroughByteOk b) :
    b ≠ W8 35 ∧ b ≠ W8 63 ∧ b ≠ W8 37 ∧ ctlByte b = false := by
  unfold passthroughByteOk at hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; revert hb; decide
  · rintro rfl; revert hb; decide
  · rintro rfl; revert hb; decide
  · unfold ctlByte
    simp only [decide_eq_false_iff_not, not_or]
    constructor
    · rw [BitVec.lt_def]; simp; omega
    · rintro rfl; revert hb; decide

theorem grpcSchemeOk_passthrough : grpcSchemeOk go!"passthrough" := by
  unfold grpcSchemeOk
  refine ⟨by simp, ?_, ?_⟩ <;> decide

/-- **`passthrough:///a`** parses to the scheme `passthrough`, the path `/a` and no opaque part. -/
theorem parseURL_passthrough (a : GoString) (hb : ∀ b ∈ a, passthroughByteOk b) :
    ∃ r : URLRec, parseURL (go!"passthrough:///" ++ a) = .ok r ∧ r.scheme = go!"passthrough" ∧
      r.path = W8 47 :: a ∧ r.opaque' = [] := by
  have hf := fun b (h : b ∈ a) => passthroughByteOk_facts b (hb b h)
  unfold parseURL
  have hcut : internal.stringslite.cut (go!"passthrough:///" ++ a) go!"#" =
      (go!"passthrough:///" ++ a, [], false) := by
    rw [show go!"#" = [W8 35] from rfl, cut_single_append _ a (W8 35) (by decide)]
    have : internal.stringslite.cut a [W8 35] = (a, [], false) := by
      unfold internal.stringslite.cut
      rw [internal.bytealg.index_eq_neg _ _ (fun j hj => by
        rw [internal.bytealg.singleton_prefix_drop] at hj
        exact (hf _ (List.mem_of_getElem? hj)).1 rfl)]
      rfl
    rw [this]
  rw [hcut]
  dsimp only
  have hpre : go!"passthrough:///" ++ a = go!"passthrough" ++ go!":///" ++ a := by simp
  rw [hpre, parseF_schemeRoot _ a grpcSchemeOk_passthrough]
  have hctl : containsCTL a = false := by
    unfold containsCTL; rw [List.any_eq_false]; intro c hc; simp [(hf c hc).2.2.2]
  have hq : queryOf a = (a, [], false) := by
    have := queryOf_append a [] (fun hm => (hf _ hm).2.1 rfl)
    rw [List.append_nil] at this
    rw [this, queryOf_nil, List.append_nil]
  rw [ite_eq_right (by rw [hctl]; decide), hq]
  dsimp only
  have hnp : ∀ c ∈ W8 47 :: a, c ≠ W8 37 := by
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · decide
    · exact (hf c hc).2.2.1
  unfold withPath setRawF
  rw [unescapeF_path_noPct _ hnp]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-! ### A target whose first byte is a digit -/

/-- **A target whose first byte is a digit parses with no scheme** (or not at all). -/
theorem parseURL_digit_scheme (b : w8) (t : GoString) (hb : 48 ≤ b.toNat ∧ b.toNat ≤ 57) (r : URLRec)
    (h : parseURL (b :: t) = .ok r) : r.scheme = [] := by
  obtain ⟨r0, hF, hs⟩ := parseURL_scheme_of _ r h
  rw [hs]
  have hpre := cut_fst_prefix (b :: t) go!"#"
  generalize (internal.stringslite.cut (b :: t) go!"#").1 = x at hpre hF
  unfold parseF at hF
  split at hF
  · cases hF
  split at hF
  · cases hF; rfl
  have hsch : getSchemeF x = some ([], x) := by
    cases x with
    | nil => rfl
    | cons c u =>
      have hc : c = b := (List.cons_prefix_cons.1 hpre).1
      subst hc
      have hz : uint.Z c = (c.toNat : Int) := rfl
      have h1 : isLetter c = false := by
        simp only [isLetter, hz, decide_eq_false_iff_not]; omega
      have h2 : isSchemeRest c = true := by
        simp only [isSchemeRest, hz, decide_eq_true_eq]; left; omega
      simp [getSchemeF, getSchemeAux, h1, h2]
  rw [hsch] at hF
  dsimp only at hF
  have := parseRest_scheme _ _ _ hF
  rw [this]
  rfl

/-! ### `scheme://h/p`: a host -/

theorem hostByte_not (b : w8) (hb : grpcHostByteOk b) :
    b ≠ 35#8 ∧ b ≠ 63#8 ∧ b ≠ 37#8 ∧ b ≠ 47#8 ∧ b ≠ 64#8 ∧ b ≠ 91#8 ∧ b ≠ 58#8 := by
  unfold grpcHostByteOk at hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; revert hb; decide)

theorem schemeByte_not (s : GoString) (hs : grpcSchemeOk s) (b : w8) (hb : b ∈ s) :
    b ≠ 35#8 ∧ b ≠ 63#8 ∧ b ≠ 37#8 := by
  rcases hs.2.2 b hb with h3 | h3 | h3 | h3 | h3
  · rw [BitVec.le_def, BitVec.le_def] at h3
    refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; revert h3; decide)
  · rw [BitVec.le_def, BitVec.le_def] at h3
    refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; revert h3; decide)
  · subst h3; decide
  · subst h3; decide
  · subst h3; decide

theorem hostByte_noEsc (b : w8) (hb : grpcHostByteOk b) : shouldEscapeRef b mHost = false := by
  have hb' := hb
  unfold grpcHostByteOk at hb
  unfold shouldEscapeRef
  rcases hb with h | h | h | h | h | h
  · rw [ite_eq_left (by simp [inR, Nat.ble_eq]; omega)]
  · rw [ite_eq_left (by simp [inR, Nat.ble_eq]; omega)]
  · rw [ite_eq_left (by simp [inR, Nat.ble_eq]; omega)]
  · have : b = 45#8 := BitVec.eq_of_toNat_eq (by simp [h])
    subst this; decide
  · have : b = 46#8 := BitVec.eq_of_toNat_eq (by simp [h])
    subst this; decide
  · have : b = 95#8 := BitVec.eq_of_toNat_eq (by simp [h])
    subst this; decide

theorem unescCheck_host_ok (s : GoString) (hs : ∀ c ∈ s, grpcHostByteOk c) :
    unescCheck mHost s = none := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    have hc := hs c List.mem_cons_self
    have ih' := ih (fun d hd => hs d (List.mem_cons_of_mem _ hd))
    unfold unescCheck
    have hb : (c == W8 37) = false := by
      have := (hostByte_not c hc).2.2.1
      simpa using this
    rw [ite_eq_right (by rw [hb]; decide)]
    simp only [hostByte_noEsc c hc, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ih', ite_self]

theorem hostTail_host (h : GoString) (hh : ∀ b ∈ h, grpcHostByteOk b) : hostTail h = .ok h := by
  unfold hostTail unescapeF
  rw [unescCheck_host_ok h hh]
  dsimp only
  rw [unescDecode_host_noPct h (fun c hc => by
    have := (hostByte_not c (hh c hc)).2.2.1
    simpa using this)]

theorem parseAuthorityF_host (sch h : GoString) (hh : ∀ b ∈ h, grpcHostByteOk b) :
    parseAuthorityF sch h = .ok (none, h) := by
  have h1 : strings.lastIndex h go!"@" = -1 :=
    lastIndex_single_neg h _ (fun hm => (hostByte_not _ (hh _ hm)).2.2.2.2.1 rfl)
  have h2 : strings.lastIndex h go!"[" = -1 :=
    lastIndex_single_neg h _ (fun hm => (hostByte_not _ (hh _ hm)).2.2.2.2.2.1 rfl)
  have h3 : internal.bytealg.index h go!":" = -1 :=
    index_single_neg h _ (fun hm => (hostByte_not _ (hh _ hm)).2.2.2.2.2.2 rfl)
  unfold parseAuthorityF parseHostF
  simp [h1, h2, h3, hostTail_host h hh, URes.bind]

/-- The record `parse` makes of `scheme://h/y` before `setPath`. -/
def hostRec (scheme h y : GoString) : URLRec :=
  { scheme := scheme, rawQuery := (queryOf y).snd.fst, forceQuery := (queryOf y).snd.snd, user := none, host := h }

/-- **`scheme://h/y`**: the URL with the scheme `scheme`, no user, the host `h` and the path of `/` and
the part of `y` before its query; or an error, for a control byte. -/
theorem parseF_hostTarget (scheme h y : GoString) (hs : grpcSchemeOk scheme) (hne : h ≠ [])
    (hh : ∀ b ∈ h, grpcHostByteOk b) :
    parseF (scheme ++ go!"://" ++ h ++ go!"/" ++ y) =
      if containsCTL (scheme ++ go!"://" ++ h ++ go!"/" ++ y) then .err
      else withPath (hostRec scheme h y) (47#8 :: (queryOf y).fst) := by
  unfold parseF
  by_cases hz : containsCTL (scheme ++ go!"://" ++ h ++ go!"/" ++ y) = true
  · rw [ite_eq_left hz, ite_eq_left hz]
  rw [ite_eq_right hz, ite_eq_right hz]
  rw [ite_eq_right (by
    intro he
    have := congrArg List.length he
    simp at this
    omega)]
  rw [show scheme ++ go!"://" ++ h ++ go!"/" ++ y = scheme ++ 58#8 :: (go!"//" ++ h ++ go!"/" ++ y) by simp,
    getSchemeF_colon _ _ hs]
  dsimp only
  rw [lowerAscii_schemeOk _ hs, queryOf_append (go!"//" ++ h ++ go!"/") y (by
    intro hm
    simp only [List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · revert hm; decide
    · exact (hostByte_not _ (hh _ hm)).2.1 rfl
    · revert hm; decide)]
  unfold parseRest
  dsimp only
  rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_left ⟨Or.inl hs.1, by simp⟩]
  have hd : List.drop 2 (go!"//" ++ h ++ go!"/" ++ (queryOf y).fst) = h ++ 47#8 :: (queryOf y).fst := by
    simp
  rw [hd]
  have hj : internal.bytealg.index (h ++ 47#8 :: (queryOf y).fst) go!"/" = h.length := by
    rw [show go!"/" = [47#8] from rfl, index_single_append h _ (47#8)
      (fun hm => (hostByte_not _ (hh _ hm)).2.2.2.1 rfl),
      internal.bytealg.index_eq_of _ _ 0 (by simp) (by intro j hj; omega)]
    simp
  rw [hj]
  simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, List.take_left, List.drop_left]
  rw [parseAuthorityF_host _ h hh]
  rfl

/-- **The facts of a `scheme://h/p` target** (`grpcTargetHostOk`, a lower-case scheme): it is `parseOk`;
it parses to the scheme `scheme`, or not at all; and when it does not, neither does grpc's fallback
`ds:///target` (`initParsedTargetAndResolverBuilder`) for a lower-case default scheme `ds`, which is
`parseOk` too. -/
theorem parseURL_hostTarget (scheme target : GoString) (hs : grpcSchemeOk scheme)
    (ht : grpcTargetHostOk scheme target) :
    parseOk target ∧ (∀ r, parseURL target = .ok r → r.scheme = scheme) ∧
      (parseURL target = .err → ∀ ds, grpcSchemeOk ds →
        parseOk (ds ++ go!":///" ++ target) ∧ parseURL (ds ++ go!":///" ++ target) = .err) := by
  obtain ⟨h, p, hne, hh, rfl⟩ := ht
  have hP35 : (35#8 : w8) ∉ scheme ++ go!"://" ++ h ++ go!"/" := by
    intro hm
    simp only [List.mem_append] at hm
    rcases hm with ((hm | hm) | hm) | hm
    · exact (schemeByte_not _ hs _ hm).1 rfl
    · revert hm; decide
    · exact (hostByte_not _ (hh _ hm)).1 rfl
    · revert hm; decide
  have hP37 : ∀ c ∈ 47#8 :: (scheme ++ go!"://" ++ h ++ go!"/"), c ≠ W8 37 := by
    intro c hm
    have e : (W8 37 : w8) = 37#8 := rfl
    rw [e]
    simp only [List.mem_cons, List.mem_append] at hm
    rcases hm with hm | ((hm | hm) | hm) | hm
    · subst hm; decide
    · exact (schemeByte_not _ hs _ hm).2.2
    · rcases hm with rfl | rfl | rfl | hm <;> first | decide | simp at hm
    · exact (hostByte_not _ (hh _ hm)).2.2.1
    · rcases hm with rfl | hm <;> first | decide | simp at hm
  have hP63 : (63#8 : w8) ∉ scheme ++ go!"://" ++ h ++ go!"/" := by
    intro hm
    simp only [List.mem_append] at hm
    rcases hm with ((hm | hm) | hm) | hm
    · exact (schemeByte_not _ hs _ hm).2.1 rfl
    · revert hm; decide
    · exact (hostByte_not _ (hh _ hm)).2.1 rfl
    · revert hm; decide
  obtain ⟨P, hPdef⟩ : ∃ P, P = scheme ++ go!"://" ++ h ++ go!"/" := ⟨_, rfl⟩
  rw [show scheme ++ go!"://" ++ h ++ go!"/" ++ p = P ++ p by rw [hPdef]]
  rw [← hPdef] at hP35 hP37 hP63
  have hcut : internal.stringslite.cut (P ++ p) go!"#" =
      (P ++ (internal.stringslite.cut p go!"#").1, (internal.stringslite.cut p go!"#").2) := by
    rw [show go!"#" = [35#8] from rfl, cut_single_append P p (35#8) hP35]
  obtain ⟨y, hy⟩ : ∃ y, y = (internal.stringslite.cut p go!"#").1 := ⟨_, rfl⟩
  obtain ⟨fr, hfr⟩ : ∃ fr, fr = (internal.stringslite.cut p go!"#").2 := ⟨_, rfl⟩
  rw [← hy, ← hfr] at hcut
  have hA1 : parseF (P ++ y) = if containsCTL (P ++ y) then .err
      else withPath (hostRec scheme h y) (47#8 :: (queryOf y).fst) := by
    rw [hPdef]
    exact parseF_hostTarget scheme h y hs hne hh
  have hA2 : ∀ ds, grpcSchemeOk ds → parseF (ds ++ go!":///" ++ (P ++ y)) =
      if containsCTL (P ++ y) then .err
      else withPath (schemeRootRec ds (P ++ y)) ((47#8 :: P) ++ (queryOf y).fst) := by
    intro ds hds
    rw [parseF_schemeRoot ds (P ++ y) hds, queryOf_append P y hP63]
    rfl
  have hex1 : (parseF (P ++ y)).isExcluded = false := by
    rw [hA1]; split
    · rfl
    · exact withPath_not_excluded _ _
  refine ⟨?_, ?_, ?_⟩
  · apply parseOk_of_parseF
    rw [hcut]
    exact hex1
  · intro r hr
    obtain ⟨r0, hF, hs0⟩ := parseURL_scheme_of _ r hr
    rw [hcut] at hF
    dsimp only at hF
    rw [hA1] at hF
    split at hF
    · cases hF
    · rw [hs0, withPath_scheme _ _ _ hF]
      rfl
  · intro herr ds hds
    have hcut2 : internal.stringslite.cut (ds ++ go!":///" ++ (P ++ p)) go!"#" =
        (ds ++ go!":///" ++ (P ++ y), fr) := by
      have hQ35 : (35#8 : w8) ∉ ds ++ go!":///" ++ P := by
        intro hm
        simp only [List.mem_append] at hm
        rcases hm with (hm | hm) | hm
        · exact (schemeByte_not _ hds _ hm).1 rfl
        · revert hm; decide
        · exact hP35 hm
      rw [show ds ++ go!":///" ++ (P ++ p) = (ds ++ go!":///" ++ P) ++ p by simp,
        show go!"#" = [35#8] from rfl, cut_single_append _ p (35#8) hQ35]
      simp [hy, hfr]
    have hex2 : (parseF (ds ++ go!":///" ++ (P ++ y))).isExcluded = false := by
      rw [hA2 ds hds]; split
      · rfl
      · exact withPath_not_excluded _ _
    refine ⟨?_, ?_⟩
    · apply parseOk_of_parseF
      rw [hcut2]
      exact hex2
    · unfold parseURL at herr ⊢
      rw [hcut] at herr
      rw [hcut2]
      dsimp only at herr ⊢
      cases hF : parseF (P ++ y) with
      | excluded => rw [hF] at hex1; cases hex1
      | err =>
        have hG : parseF (ds ++ go!":///" ++ (P ++ y)) = .err := by
          rw [hA2 ds hds]
          rw [hA1] at hF
          split
          · rfl
          · rename_i hc
            rw [ite_eq_right hc] at hF
            have := (withPath_err_iff (hostRec scheme h y) (schemeRootRec ds (P ++ y)) [47#8]
              (47#8 :: P) (queryOf y).fst (by intro c hm; simp at hm; subst hm; decide) hP37).1 hF
            exact this
        rw [hG]
        rfl
      | ok r0 =>
        rw [hF] at herr
        simp only [URes.bind] at herr
        cases hG : parseF (ds ++ go!":///" ++ (P ++ y)) with
        | excluded => rw [hG] at hex2; cases hex2
        | err => rfl
        | ok r1 =>
          simp only [URes.bind]
          exact fragBind_err _ r0 r1 herr

/-! ### Loopback targets (#102, 2026-12-25: `dialLoopback`, `grpcConnDirect`) -/

theorem mem_bytesSplit (c : w8) :
    ∀ (s : List w8) (b : w8), b ∈ s → b = c ∨ ∃ p ∈ bytesSplit c s, b ∈ p
  | [], b, h => by cases h
  | x :: s, b, h => by
    unfold bytesSplit
    have ih := mem_bytesSplit c s
    cases hs : bytesSplit c s with
    | nil =>
      rcases List.mem_cons.1 h with rfl | h
      · right; exact ⟨[b], by simp, by simp⟩
      · rcases ih b h with h | ⟨p, hp, -⟩
        · left; exact h
        · rw [hs] at hp; cases hp
    | cons p ps =>
      dsimp only
      rcases List.mem_cons.1 h with rfl | h
      · by_cases hbc : b = c
        · left; exact hbc
        · right; rw [if_neg hbc]; exact ⟨b :: p, by simp, by simp⟩
      · rcases ih b h with h | ⟨q, hq, hbq⟩
        · left; exact h
        · right; rw [hs] at hq
          split
          · exact ⟨q, List.mem_cons_of_mem _ hq, hbq⟩
          · rcases List.mem_cons.1 hq with rfl | hq
            · exact ⟨x :: q, by simp, by simp [hbq]⟩
            · exact ⟨q, List.mem_cons_of_mem _ hq, hbq⟩

private theorem decFold_digits (s : List w8) : ∀ acc : Option Nat,
    (s.foldl (fun acc c => acc.bind fun n =>
      if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (10 * n + (c.toNat - 48)) else none) acc).isSome = true →
    acc.isSome = true ∧ ∀ b ∈ s, 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  induction s with
  | nil => intro acc h; exact ⟨h, by simp⟩
  | cons c s ih =>
    intro acc h
    obtain ⟨h1, h2⟩ := ih _ h
    cases acc with
    | none => simp at h1
    | some n =>
      by_cases hc : 48 ≤ c.toNat ∧ c.toNat ≤ 57
      · refine ⟨rfl, ?_⟩
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact hc
        · exact h2 b hb
      · simp only [Option.bind_some, if_neg hc] at h1; cases h1

private theorem decNumeral_digits (s : List w8) (p : Nat → Bool) (h : (decNumeral? s).any p = true) :
    ∀ b ∈ s, passthroughByteOk b := by
  have hs : (decNumeral? s).isSome = true := by
    cases hd : decNumeral? s with
    | none => rw [hd] at h; cases h
    | some n => rfl
  unfold decNumeral? at hs
  split at hs
  · cases hs
  · intro b hb
    have := (decFold_digits s _ hs).2 b hb
    unfold passthroughByteOk; omega

/-- A numeric loopback literal's bytes are digits, `.` and `:`. -/
theorem netAddrLit_bytes (a : List w8) (h : netAddrLit a = true) : ∀ b ∈ a, passthroughByteOk b := by
  unfold netAddrLit at h
  split at h
  next host port hs =>
    split at h
    next o₁ o₂ o₃ o₄ ho =>
      simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2, h3, h4⟩, -⟩, hp⟩ := h
      intro b hb
      rcases mem_bytesSplit (W8 58) a b hb with rfl | ⟨p, hpm, hbp⟩
      · unfold passthroughByteOk; decide
      rw [hs] at hpm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl
      · rcases mem_bytesSplit (W8 46) _ b hbp with rfl | ⟨q, hqm, hbq⟩
        · unfold passthroughByteOk; decide
        rw [ho] at hqm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
        rcases hqm with rfl | rfl | rfl | rfl
        · exact decNumeral_digits _ _ h1 b hbq
        · exact decNumeral_digits _ _ h2 b hbq
        · exact decNumeral_digits _ _ h3 b hbq
        · exact decNumeral_digits _ _ h4 b hbq
      · exact decNumeral_digits _ _ hp b hbp
    next => cases h
  next => cases h

theorem passthrough_noSlash (a : GoString) (h : ∀ b ∈ a, passthroughByteOk b) : (47#8 : w8) ∉ a := by
  intro hm
  have := h _ hm
  unfold passthroughByteOk at this
  revert this; decide

/-- What follows the last `/` is the same in two splits of one string. -/
theorem lastSlash_inj (x y a b : GoString) (ha : (47#8 : w8) ∉ a) (hb : (47#8 : w8) ∉ b)
    (h : x ++ 47#8 :: a = y ++ 47#8 :: b) : a = b := by
  rcases List.append_eq_append_iff.1 h with ⟨z, hz, h2⟩ | ⟨z, hz, h2⟩
  · cases z with
    | nil => simpa using h2
    | cons c z =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact absurd (by rw [h2.2]; simp) ha
  · cases z with
    | nil => simpa using h2.symm
    | cons c z =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact absurd (by rw [h2.2]; simp) hb

/-- A target with no `/` is a loopback one only as the literal itself. -/
theorem dialLoopback_noSlash (t : GoString) (h : dialLoopback t) (ht : ∀ b ∈ t, passthroughByteOk b) :
    netAddrLit t = true := by
  obtain ⟨a, ha, rfl | ⟨s, g, -, -, rfl⟩⟩ := h
  · exact ha
  · exact absurd (by simp) (passthrough_noSlash _ ht)

/-- A target `x/a'`, with no `/` in `a'`, is a loopback one only if `a'` is the literal. -/
theorem dialLoopback_slash (x a' : GoString) (h : dialLoopback (x ++ go!"/" ++ a'))
    (ha' : ∀ b ∈ a', passthroughByteOk b) : netAddrLit a' = true := by
  have e : ∀ u v : GoString, u ++ go!"/" ++ v = u ++ 47#8 :: v := fun u v => by simp
  obtain ⟨a, ha, h | ⟨s, g, -, -, h⟩⟩ := h
  · have := passthrough_noSlash _ (netAddrLit_bytes _ ha)
    rw [← h] at this
    exact absurd (by simp) this
  · rw [e, e] at h
    rw [lastSlash_inj _ _ _ _ (passthrough_noSlash _ ha') (passthrough_noSlash _ (netAddrLit_bytes _ ha)) h]
    exact ha

/-- **`scheme://h/a`, `a` of `passthroughByteOk` bytes, parses, if it does, to the path `/a`** (also with an
empty host). -/
theorem parseURL_slash_path (s h a : GoString) (hs : grpcSchemeOk s) (hh : ∀ b ∈ h, grpcHostByteOk b)
    (ha : ∀ b ∈ a, passthroughByteOk b) (r : URLRec)
    (hr : parseURL (s ++ go!"://" ++ h ++ go!"/" ++ a) = .ok r) : r.path = W8 47 :: a := by
  have hf := fun b (h : b ∈ a) => passthroughByteOk_facts b (ha b h)
  have hfrag : W8 35 ∉ s ++ go!"://" ++ h ++ go!"/" ++ a := by
    intro hm
    simp only [List.mem_append] at hm
    rcases hm with (((hm | hm) | hm) | hm) | hm
    · exact (schemeByte_not _ hs _ hm).1 rfl
    · revert hm; decide
    · exact (hostByte_not _ (hh _ hm)).1 rfl
    · revert hm; decide
    · exact (hf _ hm).1 rfl
  have hq : queryOf a = (a, [], false) := by
    have := queryOf_append a [] (fun hm => (hf _ hm).2.1 rfl)
    rw [List.append_nil] at this
    rw [this, queryOf_nil, List.append_nil]
  have hF : ∃ (c : Bool) (q : URLRec), parseF (s ++ go!"://" ++ h ++ go!"/" ++ a) =
      if c = true then .err else withPath q (W8 47 :: a) := by
    by_cases hne : h = []
    · subst hne
      have e : s ++ go!"://" ++ [] ++ go!"/" ++ a = s ++ go!":///" ++ a := by simp
      rw [e, parseF_schemeRoot s a hs, hq]
      exact ⟨_, _, rfl⟩
    · rw [parseF_hostTarget s h a hs hne hh, hq]
      exact ⟨_, _, rfl⟩
  obtain ⟨c, q, hF⟩ := hF
  have hnp : ∀ c ∈ W8 47 :: a, c ≠ W8 37 := by
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · decide
    · exact (hf c hc).2.2.1
  unfold parseURL internal.stringslite.cut at hr
  rw [show go!"#" = [W8 35] from rfl, index_single_neg _ _ hfrag, ite_eq_right (by decide)] at hr
  dsimp only at hr
  rw [hF] at hr
  cases c with
  | true => simp [URes.bind] at hr
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hr
    cases hw : withPath q (W8 47 :: a) with
    | ok r' =>
      rw [hw] at hr
      simp only [URes.bind, ↓reduceIte, URes.ok.injEq] at hr
      subst hr
      exact (withPath_path q r' _ hw hnp).1
    | err => rw [hw] at hr; simp [URes.bind] at hr
    | excluded => rw [hw] at hr; simp [URes.bind] at hr

section endpoint
variable [GooseExts]

/-- The endpoint of a parsed target whose path is `/a`: `a`. -/
theorem targetEndpoint_slash (r : URLRec) (ul : Loc) (a : GoString) (h : r.path = W8 47 :: a) :
    targetEndpoint (google_golang_org.grpc.resolver.Target.mk (r.val ul)) = a := by
  unfold targetEndpoint strings.trimPrefix
  have e : (W8 47 : w8) = 47#8 := rfl
  simp only [URLRec.val, h, e]
  simp

/-- **The endpoint of a loopback target that holds a `/` is the literal**, once it parses. -/
theorem dialLoopback_endpoint (t : GoString) (h : dialLoopback t) (hsl : (47#8 : w8) ∈ t) (r : URLRec)
    (ul : Loc) (hr : parseURL t = .ok r) :
    netAddrLit (targetEndpoint (google_golang_org.grpc.resolver.Target.mk (r.val ul))) = true := by
  obtain ⟨a, ha, rfl | ⟨s, g, hs, hg, rfl⟩⟩ := h
  · exact absurd hsl (passthrough_noSlash _ (netAddrLit_bytes _ ha))
  · rw [targetEndpoint_slash r ul a (parseURL_slash_path s g a hs hg (netAddrLit_bytes _ ha) r hr)]
    exact ha

end endpoint

end EtcdGrove

end Perennial
