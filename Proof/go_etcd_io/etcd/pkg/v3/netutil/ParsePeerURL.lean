/-
**What `url.Parse` gives of a plain peer URL string** (m1-adv, 2026-12-11; pure): for `s = http://host:port`
(`types.plainPeerURL`), `url.Parse`'s model (`Proof/net/url/ParseDefs.lean`) returns the URL of scheme `http`,
host `host:port` and nothing else (`netutil.parseURL_plainPeer`), never an excluded branch
(`netutil.parseOk_plainPeer`); its Go value is `types.parsedPeerURL s` (`netutil.parsedPeerURL_val`), which fixes
every field (`netutil.parsedPeerURL_unique`). `netutil.stringsToURLs`'s proof parses each string with it. The host
has one `:`, so `parseHost` checks the port (`validOptionalPort` of `:` and digits) and unescapes the host in host
mode, where `:` is not escaped. Lean-first.
-/
module

public import Proof.net.url.ParseDefs
public import Proof.net.url.ParseLemmas
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open _root_.Perennial.net.url

namespace netutil

/-- A byte of a plain `host:port`: a host byte, `:` or a digit (`types.plainHostPort_mem`). -/
private def hpByte (c : w8) : Prop := http.urlHostByte c ∨ c = 58 ∨ types.digitByte c

private instance (c : w8) : Decidable (hpByte c) := by unfold hpByte; infer_instance

private theorem hpByte_range (c : w8) (hc : hpByte c) : 45 ≤ c.toNat ∧ c.toNat ≤ 122 := by
  unfold hpByte http.urlHostByte types.digitByte at hc
  rcases hc with (h | h | h | h | h) | h | h
  all_goals first | omega | (subst h; decide)

private theorem hpByte_not (c : w8) (hc : hpByte c) :
    c ≠ 35#8 ∧ c ≠ 63#8 ∧ c ≠ 37#8 ∧ c ≠ 47#8 ∧ c ≠ 64#8 ∧ c ≠ 91#8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; revert hc; decide)

private theorem hpByte_ctl (c : w8) (hc : hpByte c) : ctlByte c = false := by
  have hr := hpByte_range c hc
  unfold ctlByte
  apply decide_eq_false
  rintro (h | h)
  · rw [BitVec.lt_def] at h
    have : (W8 32).toNat = 32 := by decide
    omega
  · subst h
    have : (W8 127).toNat = 127 := by decide
    omega

private theorem hpByte_noEsc (c : w8) (hc : hpByte c) : shouldEscapeRef c mHost = false := by
  unfold hpByte http.urlHostByte types.digitByte at hc
  unfold shouldEscapeRef
  rcases hc with (h | h | h | h | h) | h | h
  · rw [ite_eq_left (by simp [inR, Nat.ble_eq]; omega)]
  · rw [ite_eq_left (by simp [inR, Nat.ble_eq]; omega)]
  · rw [ite_eq_left (by simp [inR, Nat.ble_eq]; omega)]
  · have : c = 46#8 := BitVec.eq_of_toNat_eq (by simp [h])
    subst this; decide
  · have : c = 45#8 := BitVec.eq_of_toNat_eq (by simp [h])
    subst this; decide
  · subst h; decide
  · rw [ite_eq_left (by simp [inR, Nat.ble_eq]; omega)]

private theorem unescCheck_host_hp (s : GoString) (hs : ∀ c ∈ s, hpByte c) :
    unescCheck mHost s = none := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    have hc := hs c List.mem_cons_self
    have ih' := ih (fun d hd => hs d (List.mem_cons_of_mem _ hd))
    unfold unescCheck
    have hb : (c == W8 37) = false := by
      have := (hpByte_not c hc).2.2.1
      simpa using this
    rw [ite_eq_right (by rw [hb]; decide)]
    simp only [hpByte_noEsc c hc, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ih', ite_self]

private theorem unescDecode_host_hp (s : GoString) (h : ∀ c ∈ s, c ≠ W8 37) :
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

private theorem hostTail_hp (h : GoString) (hh : ∀ c ∈ h, hpByte c) : hostTail h = .ok h := by
  unfold hostTail unescapeF
  rw [unescCheck_host_hp h hh]
  dsimp only
  rw [unescDecode_host_hp h (fun c hc => (hpByte_not c (hh c hc)).2.2.1)]

private theorem lastIndex_single_neg' (s : GoString) (c : w8) (hc : c ∉ s) :
    strings.lastIndex s [c] = -1 := by
  have hb := lastIndex_bounds s [c]
  refine Classical.byContradiction fun hne => ?_
  have h0 : 0 ≤ strings.lastIndex s [c] := by omega
  have := lastIndex_found s [c] h0
  rw [internal.bytealg.singleton_prefix_drop] at this
  exact hc (List.mem_of_getElem? this)

private theorem index_single_neg' (s : GoString) (c : w8) (hc : c ∉ s) :
    internal.bytealg.index s [c] = -1 :=
  internal.bytealg.index_eq_neg _ _ (fun j hj => by
    rw [internal.bytealg.singleton_prefix_drop] at hj
    exact hc (List.mem_of_getElem? hj))

/-- `lastIndex` of a byte that occurs once, at `i`. -/
private theorem lastIndexFrom_single_unique (s : GoString) (c : w8) (i : Nat) (hi : s[i]? = some c)
    (hu : ∀ j, s[j]? = some c → j = i) : ∀ n, i ≤ n → strings.lastIndexFrom s [c] n = i
  | 0, hn => by
    have : i = 0 := by omega
    subst this
    unfold strings.lastIndexFrom
    rw [if_pos (by simpa [internal.bytealg.singleton_prefix_drop] using
      (internal.bytealg.singleton_prefix_drop s c 0).2 hi)]
    rfl
  | n + 1, hn => by
    unfold strings.lastIndexFrom
    by_cases hp : [c] <+: s.drop (n + 1)
    · rw [if_pos hp]
      have := hu _ ((internal.bytealg.singleton_prefix_drop s c _).1 hp)
      omega
    · rw [if_neg hp]
      have hin : i ≠ n + 1 := by
        rintro rfl; exact hp ((internal.bytealg.singleton_prefix_drop s c _).2 hi)
      exact lastIndexFrom_single_unique s c i hi hu n (by omega)

/-- `validOptionalPort` of `:` and digits. -/
private theorem validOptionalPort_digits (d : GoString) (hd : ∀ c ∈ d, types.digitByte c) :
    validOptionalPortF (58#8 :: d) = true := by
  unfold validOptionalPortF
  simp only [decide_eq_true_eq]
  refine ⟨rfl, ?_⟩
  rw [List.all_eq_true]
  intro e he
  obtain ⟨hl, he2⟩ := go.runes_mem d e he
  obtain ⟨b, hb⟩ : ∃ b, d[e.1]? = some b := ⟨_, List.getElem?_eq_getElem hl⟩
  have hbd := hd b (List.mem_of_getElem? hb)
  unfold types.digitByte at hbd
  have hz : uint.Z b = (b.toNat : Int) := rfl
  rw [go.decodeRune_ascii d e.1 b hb (by rw [hz]; omega)] at he2
  rw [he2]
  unfold portRune
  simp only [decide_eq_true_eq, hz]
  have : sint.Z (W32 (b.toNat : Int)) = (b.toNat : Int) := by
    have : (b.toNat : Int) < 2 ^ 31 := by omega
    word
  rw [this]
  omega

end netutil

section thms
variable [GooseExts] [GoGlobalContext]

/-- **`url.Parse` of `http://host:port`**: the URL of scheme `http` and that host, nothing else. -/
theorem netutil.parseURL_plainPeer (s : GoString) (hs : types.plainPeerURL s) :
    _root_.Perennial.net.url.parseURL s =
      .ok ({ scheme := go!"http", host := s.drop 7 } : _root_.Perennial.net.url.URLRec) := by
  obtain ⟨hpre, hhp⟩ := hs
  have hsd : s = go!"http://" ++ s.drop 7 := by
    obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 hpre
    rw [← ht]; simp
  generalize s.drop 7 = h at hsd hhp ⊢
  subst hsd
  have hmem : ∀ c ∈ h, netutil.hpByte c := fun c hc => types.plainHostPort_mem h hhp c hc
  have hnot := fun c hc => netutil.hpByte_not c (hmem c hc)
  -- the colon
  have hhp' := hhp
  unfold types.plainHostPort http.urlHostOk at hhp'
  generalize hi : h.idxOf (58 : w8) = i at hhp'
  obtain ⟨hi0, hi1, htake, hdrop⟩ := hhp'
  have hhi : h[i]? = some 58 := by
    have hlt : h.idxOf (58 : w8) < h.length := by omega
    rw [List.getElem?_eq_getElem (by omega)]
    congr 1
    have := List.getElem_idxOf hlt
    simp only [hi] at this
    exact this
  have hcol : ∀ j, h[j]? = some 58 → j = i := by
    intro j hj
    rcases Nat.lt_trichotomy j i with hlt | heq | hgt
    · exfalso
      have hm : (58 : w8) ∈ h.take i := List.mem_iff_getElem?.2 ⟨j, by rw [List.getElem?_take]; simp [hlt, hj]⟩
      have := htake _ hm
      revert this; decide
    · exact heq
    · exfalso
      have hm : (58 : w8) ∈ h.drop (i + 1) :=
        List.mem_iff_getElem?.2 ⟨j - (i + 1), by rw [List.getElem?_drop]; rw [show i + 1 + (j - (i + 1)) = j by omega]; exact hj⟩
      have := hdrop _ hm
      revert this; decide
  have hidx : internal.bytealg.index h go!":" = (i : Int) :=
    internal.bytealg.index_eq_of _ _ i ((internal.bytealg.singleton_prefix_drop _ _ _).2 hhi)
      (fun j hj hp => by have := hcol j ((internal.bytealg.singleton_prefix_drop _ _ _).1 hp); omega)
  have hlast : strings.lastIndex h go!":" = (i : Int) :=
    netutil.lastIndexFrom_single_unique h 58 i hhi hcol h.length (by omega)
  have hdropi : h.drop i = 58#8 :: h.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons (by omega)]
    congr 1
    have := hhi
    rw [List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  -- the authority
  have hH : parseHostF go!"http" h = .ok h := by
    have h2 : strings.lastIndex h go!"[" = -1 :=
      netutil.lastIndex_single_neg' h _ (fun hm => (hnot _ hm).2.2.2.2.2 rfl)
    have hv : validOptionalPortF (h.drop i) = true := by
      rw [hdropi]
      exact netutil.validOptionalPort_digits _ (fun c hc => hdrop c hc)
    unfold parseHostF
    simp only [h2, hidx, hlast]
    simp [hv, netutil.hostTail_hp h hmem, URes.bind]
  have hA : parseAuthorityF go!"http" h = .ok (none, h) := by
    have h1 : strings.lastIndex h go!"@" = -1 :=
      netutil.lastIndex_single_neg' h _ (fun hm => (hnot _ hm).2.2.2.2.1 rfl)
    unfold parseAuthorityF
    simp only [h1]
    simp [hH, URes.bind]
  -- `#`, `?`, `/` and control bytes
  have hcut : internal.stringslite.cut (go!"http://" ++ h) go!"#" = (go!"http://" ++ h, [], false) := by
    unfold internal.stringslite.cut
    rw [netutil.index_single_neg' _ _ (by
      rw [List.mem_append]; exact fun hm => hm.elim (by decide) (fun hm => (hnot _ hm).1 rfl))]
    rfl
  unfold parseURL
  rw [hcut]
  dsimp only
  have hctl : containsCTL (go!"http://" ++ h) = false := by
    unfold containsCTL
    rw [List.any_append, Bool.or_eq_false_iff]
    refine ⟨by decide, ?_⟩
    rw [List.any_eq_false]
    intro c hc
    rw [netutil.hpByte_ctl c (hmem c hc)]
    decide
  have hF : parseF (go!"http://" ++ h) =
      .ok ({ scheme := go!"http", host := h } : _root_.Perennial.net.url.URLRec) := by
    unfold parseF
    rw [ite_eq_right (by rw [hctl]; decide)]
    rw [ite_eq_right (by
      intro he
      have := congrArg List.length he
      simp at this)]
    have hsch : getSchemeF (go!"http://" ++ h) = some (go!"http", go!"//" ++ h) := by
      simp (config := { decide := true }) [getSchemeF, getSchemeAux]
    rw [hsch]
    dsimp only
    have hlow : lowerAscii go!"http" = go!"http" := by decide
    have hq : queryOf (go!"//" ++ h) = (go!"//" ++ h, [], false) := by
      unfold queryOf
      rw [if_neg]
      · have : internal.stringslite.cut (go!"//" ++ h) [63#8] = (go!"//" ++ h, [], false) := by
          unfold internal.stringslite.cut
          rw [netutil.index_single_neg' _ _ (by
            rw [List.mem_append]; exact fun hm => hm.elim (by decide) (fun hm => (hnot _ hm).2.1 rfl))]
          rfl
        simp only [this]
      · rintro ⟨hsuf, -⟩
        have := hsuf.subset (List.mem_singleton_self _)
        simp only [List.mem_append] at this
        rcases this with hm | hm
        · revert hm; decide
        · exact (hnot _ hm).2.1 rfl
    rw [hlow, hq]
    unfold parseRest
    dsimp only
    rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_left ⟨Or.inl (by decide), by simp⟩]
    have hd2 : List.drop 2 (go!"//" ++ h) = h := by simp
    rw [hd2]
    have hj : internal.bytealg.index h go!"/" = -1 :=
      netutil.index_single_neg' h _ (fun hm => (hnot _ hm).2.2.2.1 rfl)
    rw [hj]
    simp only [show ¬ ((-1 : Int) ≥ 0) from by omega, ↓reduceIte]
    rw [hA]
    simp [URes.bind, withPath, setRawF, unescapeF, unescCheck, unescDecode, escapeF]
  rw [hF]
  rfl

/-- **`http://host:port` is `parseOk`**. -/
theorem netutil.parseOk_plainPeer (s : GoString) (hs : types.plainPeerURL s) :
    _root_.Perennial.net.url.parseOk s := by
  unfold parseOk
  rw [netutil.parseURL_plainPeer s hs]
  rfl

/-- **The Go value of that parse** (no user: `User` nil) is `types.parsedPeerURL s`. -/
theorem netutil.parsedPeerURL_val (s : GoString) (hs : types.plainPeerURL s) :
    types.parsedPeerURL s
      (({ scheme := go!"http", host := s.drop 7 } : _root_.Perennial.net.url.URLRec).val null) := by
  obtain ⟨hpre, hhp⟩ := hs
  have hsd : s = go!"http://" ++ s.drop 7 := by
    obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 hpre
    rw [← ht]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hhp, hsd⟩
  all_goals first | rfl | (simp [URLRec.val, stringToGoString]) | (show stringToGoString "" = []; unfold stringToGoString; simp [String.toUTF8])

/-- **`types.parsedPeerURL s` fixes the URL.** -/
theorem netutil.parsedPeerURL_unique (s : GoString) (u v : _root_.Perennial.net.url.URL)
    (hu : types.parsedPeerURL s u) (hv : types.parsedPeerURL s v) : u = v := by
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, -, u12⟩ := hu
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, -, v12⟩ := hv
  have hH : u.Host' = v.Host' := List.append_cancel_left (u12.symm.trans v12)
  cases u; cases v
  simp_all

/-- **The URL `url.Parse` makes of a plain peer URL string** `s` (`http://host:port`, `types.plainPeerURL`): scheme
`http`, the host `s.drop 7`, no user, nothing else (`netutil.parseURL_plainPeer`; `stringsToURLs`' elements). -/
def netutil.peerURLOf (s : GoString) : _root_.Perennial.net.url.URL :=
  ({ scheme := go!"http", host := s.drop 7 } : _root_.Perennial.net.url.URLRec).val null

theorem netutil.peerURLOf_parsed (s : GoString) (hs : types.plainPeerURL s) :
    types.parsedPeerURL s (netutil.peerURLOf s) :=
  netutil.parsedPeerURL_val s hs

end thms

end EtcdGrove
end Perennial
