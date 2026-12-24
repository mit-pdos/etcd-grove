/-
**Proved** (2026-12-23, #102 item 12; a trust-boundary axiom before, with the same statement): `types.NewURLs`
(`client/pkg/types/urls.go:28`) of a non-empty list of plain peer URL strings, over `strings.TrimSpace`, `url.Parse`,
`net.SplitHostPort`, `URL.String` and `sort.Sort`. Each string is trimmed (nothing to trim), parsed
(`netutil.parseURL_plainPeer`: scheme `http`, its host, no path), its host split at the one colon, and stored; `us.Sort()`
then permutes the slice (`sort.Sort` for a `Less` that answers anything: the spec promises no order). The slice is freshly
made, so it has fewer than `2^47` elements (`urlSlice_length_lt`), what `sort.Sort`'s spec asks. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.types.NewURLs
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLs__Len
public import Spec.net.url.Parse
public import Spec.net.url.URL__String
public import Spec.sort.SortAnyLess
public import Net.Spec.net.SplitHostPort
public import Perennial.Spec.strings.TrimSpace
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.ParsePeerURL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SliceCellsBound
public import Perennial.Proof.slices.SortBasics

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

/-- `strings.TrimSpace` keeps a plain peer URL string: it starts with `h` and ends with a digit. -/
theorem types.trimSpace_plainPeer (s : GoString) (hs : types.plainPeerURL s) : strings.trimSpace s = s := by
  obtain ⟨hpre, hh⟩ := hs
  obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 hpre
  apply strings.trimSpace_eq_self
  · intro b hb
    rw [← hr] at hb
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
    subst hb
    decide
  · intro b hb
    have hd : types.digitByte b := by
      unfold types.plainHostPort http.urlHostOk at hh
      obtain ⟨-, h1, -, hd⟩ := hh
      apply hd
      generalize List.idxOf (58 : w8) (s.drop 7) = i at h1
      rw [List.drop_drop]
      rw [List.length_drop] at h1
      have h2 : (s.drop (7 + (i + 1))).getLast? = some b := by
        rw [List.getLast?_drop, ite_eq_right (by omega)]; exact hb
      exact List.mem_of_getLast? h2
    unfold types.digitByte at hd
    have hb58 : b.toNat < 58 := by omega
    have key : ∀ n : Fin 58, 48 ≤ n.val → uint.Z (BitVec.ofNat 8 n.val) < 0x80 ∧
        strings.isAsciiSpace (BitVec.ofNat 8 n.val) = false := by decide
    have := key ⟨b.toNat, hb58⟩ hd.1
    simpa using this

private theorem types.set_same {α : Type} (l : List α) (i : Nat) (a : α) (h : l[i]? = some a) : l.set i a = l := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.set_getElem_self hi

/-- The loop's store: the first zero element becomes the next URL. -/
private theorem types.set_next {α : Type} (A : List α) (n : Nat) (z v : α) (hn : 0 < n) :
    (A ++ List.replicate n z).set A.length v = (A ++ [v]) ++ List.replicate (n - 1) z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.replicate_succ, List.set_cons_zero]
  simp

/-- A plain `host:port`, split at its one colon. -/
theorem types.plainHostPort_split (h : GoString) (hp : types.plainHostPort h) :
    ∃ host port : GoString, h = host ++ W8 58 :: port ∧
      ∀ c ∈ host ++ port, c ≠ W8 58 ∧ c ≠ W8 91 ∧ c ≠ W8 93 := by
  unfold types.plainHostPort http.urlHostOk at hp
  obtain ⟨h0, h1, ht, hd⟩ := hp
  have hlt : h.idxOf (58 : w8) < h.length := by omega
  refine ⟨h.take (h.idxOf 58), h.drop (h.idxOf 58 + 1), ?_, ?_⟩
  · have e : h[h.idxOf (58 : w8)] = W8 58 := List.getElem_idxOf hlt
    conv => lhs; rw [← List.take_append_drop (h.idxOf (58 : w8)) h, List.drop_eq_getElem_cons hlt, e]
  · intro c hc
    have hr : ∀ x : Nat, c = BitVec.ofNat 8 x → x < 256 → c.toNat = x := by
      intro x hx hx'; rw [hx, BitVec.toNat_ofNat]; omega
    have h3 : c.toNat ≠ 58 ∧ c.toNat ≠ 91 ∧ c.toNat ≠ 93 := by
      rcases List.mem_append.1 hc with hc | hc
      · have := ht c hc
        unfold http.urlHostByte at this
        omega
      · have := hd c hc
        omega
    exact ⟨fun e => h3.1 (hr 58 e (by omega)), fun e => h3.2.1 (hr 91 e (by omega)),
      fun e => h3.2.2 (hr 93 e (by omega))⟩

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.types.Assumptions]

/-- A URL's points-to holds the cell of its `ForceQuery` field. -/
theorem types.url_forceQueryCell (l : Loc) (v : _root_.Perennial.net.url.URL) :
    typedPointsto (GF := GF) l v (DFrac.own 1) ⊢
      (heapPointsto (structFieldRef _root_.Perennial.net.url.URL go!"ForceQuery" l) (DFrac.own 1)
        (#v.ForceQuery') : IProp GF) := by
  refine (typedPointsto_split l v _).trans ?_
  simp only [TypedPointsto.typedPointstoDef]
  iintro ⟨-, -, -, -, -, -, -, -, -, H, -⟩
  ihave H := typedPointsto_split _ _ _ $$ H
  iExactEq H; rfl

/-- **A fully owned slice of URLs has fewer than `2^47` elements.** -/
theorem types.urlSlice_length_lt (s : GoSlice) (vs : List _root_.Perennial.net.url.URL) :
    (s ↦* vs : IProp GF) ⊢ ⌜(vs.length : Int) < maxAddr⌝ :=
  ownSlice_length_lt_maxAddr_of_cellsF _ _ types.url_forceQueryCell s vs

/-- What the sort keeps: the URLs, each the parse of one of the strings `ss`. -/
def types.urlsR (p : Loc) (sl : GoSlice) (ss : List GoString) (n : Nat) (l : List _root_.Perennial.net.url.URL) :
    IProp GF :=
  iprop(p ↦ sl ∗ sl ↦* l ∗ ⌜l.length = n ∧ ∀ u ∈ l, ∃ s ∈ ss, types.plainPeerURL s ∧ u = netutil.peerURLOf s⌝)

/-- `*URLs`' `sort.Interface` over such a slice: `Len`, `Less` (`us[i].String() < us[j].String()`), `Swap`. -/
theorem types.urls_sorter
    (hLen : types.URLs.Len.spec (GF := GF) (hG := hG))
    (hStr : _root_.Perennial.net.url.URL.String.spec (GF := GF) (hG := hG))
    (p : Loc) (sl : GoSlice) (ss : List GoString) (n : Nat) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types ⊢
      sorterAnySpec (interface.mk (go.GoType.PointerType go_etcd_io.etcd.client.pkg.v3.types.URLs.ty) #p)
        (types.urlsR p sl ss n) := by
  iintro #Hpkg
  ihave #Hurl : isPkgInit (PROP := IProp GF) pkg_id.net.url $$ []
  · iPkgInit
  unfold sorterAnySpec types.urlsR
  isplitr
  · imodintro
    iintro %l
    iintro !> %Φ ⟨Hp, Hs, %Hl⟩ HΦ
    wp_method_call
    wp_auto
    wp_apply hLen $$ [Hs] as Hs
    · iframe #; iexact Hs
    iapply HΦ
    iframe
    ipureintro; exact Hl
  isplitr
  · imodintro
    iintro %l %i %j %a %b %Hij
    iintro !> %Φ ⟨Hp, Hs, %Hl⟩ HΦ
    obtain ⟨hi, hj, ha, hb⟩ := Hij
    ihave %Hlen := ownSlice_len _ _ _ $$ Hs
    have hilt := (List.getElem?_eq_some_iff.1 ha).1
    have hjlt := (List.getElem?_eq_some_iff.1 hb).1
    have Hbi : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z sl.len := ⟨hi, by have := Hlen.1; word⟩
    have Hbj : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len := ⟨hj, by have := Hlen.1; word⟩
    have hf : ∀ u ∈ l, u.Scheme' ≠ [] ∧ u.Opaque' = [] ∧ u.User' = null ∧ u.OmitHost' = false ∧
        u.Fragment' = [] := by
      intro u hu
      obtain ⟨s, -, hs, rfl⟩ := Hl.2 u hu
      obtain ⟨h1, h2, h3, h4, -, -, -, -, h9, -⟩ := netutil.peerURLOf_parsed s hs
      have he : stringToGoString "" = [] := by simp [stringToGoString]
      rw [he] at h2 h4
      exact ⟨by rw [h1]; decide, h2, h3, h9, h4⟩
    wp_method_call
    wp_auto
    wp_method_call
    wp_auto
    try simp only [Hbi, _root_.and_self, ite_true]
    try wp_auto
    ihave ⟨Hu, Hcl⟩ := (ownSlice_elem_acc (sint.Z i) a sl (DFrac.own 1) l hi ha) $$ Hs
    wp_apply (hStr _ (DFrac.own 1) a (hf a (List.mem_of_getElem? ha)).1 (hf a (List.mem_of_getElem? ha)).2.1
      (hf a (List.mem_of_getElem? ha)).2.2.1 (hf a (List.mem_of_getElem? ha)).2.2.2.1
      (hf a (List.mem_of_getElem? ha)).2.2.2.2) $$ [$Hu] as Hu
    try wp_auto
    ihave Hs := Hcl $$ %a Hu
    rw [show l.set (sint.Z i).toNat a = l from types.set_same l _ a ha]
    try simp only [Hbj, _root_.and_self, ite_true]
    try wp_auto
    ihave ⟨Hu, Hcl⟩ := (ownSlice_elem_acc (sint.Z j) b sl (DFrac.own 1) l hj hb) $$ Hs
    wp_apply (hStr _ (DFrac.own 1) b (hf b (List.mem_of_getElem? hb)).1 (hf b (List.mem_of_getElem? hb)).2.1
      (hf b (List.mem_of_getElem? hb)).2.2.1 (hf b (List.mem_of_getElem? hb)).2.2.2.1
      (hf b (List.mem_of_getElem? hb)).2.2.2.2) $$ [$Hu] as Hu
    try wp_auto
    ihave Hs := Hcl $$ %b Hu
    rw [show l.set (sint.Z j).toNat b = l from types.set_same l _ b hb]
    iapply HΦ
    iframe
    ipureintro; exact Hl
  imodintro
  iintro %l %i %j %a %b %Hij
  iintro !> %Φ ⟨Hp, Hs, %Hl⟩ HΦ
  obtain ⟨hi, hj, ha, hb⟩ := Hij
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  have hilt := (List.getElem?_eq_some_iff.1 ha).1
  have hjlt := (List.getElem?_eq_some_iff.1 hb).1
  have Hbi : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z sl.len := ⟨hi, by have := Hlen.1; word⟩
  have Hbj : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len := ⟨hj, by have := Hlen.1; word⟩
  wp_method_call
  wp_auto
  wp_method_call
  wp_auto
  try simp only [Hbi, _root_.and_self, ite_true]
  (try wp_auto)
  try simp only [Hbj, _root_.and_self, ite_true]
  (try wp_auto)
  try simp only [Hbj, _root_.and_self, ite_true]
  wp_apply wp_load_slice_index sl (sint.Z j) l (DFrac.own 1) b hj $$ [Hs] as Hs
  · iframe; ipureintro; exact hb
  (try wp_auto)
  try simp only [Hbi, _root_.and_self, ite_true]
  wp_apply wp_load_slice_index sl (sint.Z i) l (DFrac.own 1) a hi $$ [Hs] as Hs
  · iframe; ipureintro; exact ha
  (try wp_auto)
  wp_apply wp_store_slice_index sl (sint.Z i) l b $$ [Hs] as Hs
  · iframe; ipureintro; exact ⟨hi, by have := Hlen.1; word⟩
  (try wp_auto)
  wp_apply wp_store_slice_index sl (sint.Z j) _ a $$ [Hs] as Hs
  · iframe; ipureintro; exact ⟨hj, by simp only [List.length_set]; have := Hlen.1; word⟩
  (try wp_auto)
  iapply HΦ
  iframe Hp Hs
  ipureintro
  have hp : l.Perm ((l.set (sint.nat i) b).set (sint.nat j) a) :=
    slices.swap_perm l (sint.nat j) (sint.nat i) b a hb ha
  exact ⟨by rw [← hp.length_eq]; exact Hl.1, fun u hu => Hl.2 u (hp.mem_iff.2 hu)⟩

theorem types.NewURLs.wp_proof
    (hTrim : strings.TrimSpace.spec (GF := GF) (hG := hG))
    (hParse : _root_.Perennial.net.url.Parse.spec (GF := GF) (hG := hG))
    (hSplit : _root_.Perennial.net.SplitHostPort.spec (GF := GF) (hG := hG))
    (hSort : sort.«Sort».gapLessSpec (GF := GF) (hG := hG))
    (hLen : types.URLs.Len.spec (GF := GF) (hG := hG))
    (hStr : _root_.Perennial.net.url.URL.String.spec (GF := GF) (hG := hG)) :
    types.NewURLs.spec (GF := GF) (hG := hG) := by
  intro sl dq ss hne hss
  wp_start as Hs
  ihave #Hurl : isPkgInit (PROP := IProp GF) pkg_id.net.url $$ []
  · iPkgInit
  ihave #Hstrings : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  ihave #Hsortpkg : isPkgInit (PROP := IProp GF) pkg_id.sort $$ []
  · iPkgInit
  ihave %Hsl := ownSlice_len _ _ _ $$ Hs
  have hpos : 0 < ss.length := List.length_pos_iff.2 hne
  wp_auto
  wp_apply (wp_slice_make2 (V := _root_.Perennial.net.url.URL) sl.len) as %all ⟨Hall, -⟩
  · ipureintro; exact Hsl.2
  (try wp_auto)
  ihave %Hall := ownSlice_len _ _ _ $$ Hall
  rw [List.length_replicate] at Hall
  have hall : all.len = sl.len := by have := Hall.1; have := Hall.2; have := Hsl.2; word
  have hz : ¬ all.len = W64 0 := by
    rw [hall]; intro h
    have h1 := Hsl.1
    rw [h, show sint.nat (W64 0) = 0 from by decide] at h1
    omega
  rw [decide_eq_false hz]
  wp_auto
  rename_i iu_ptr
  irename : (iu_ptr ↦ zero_val w64 : IProp GF) => Hiu
  ihave HF : (∃ (k iv : w64) (sv : GoString),
      "i" ∷ i_ptr ↦ k ∗ "Hiu" ∷ iu_ptr ↦ iv ∗ "Hin" ∷ in_ptr ↦ sv ∗
      "Hall" ∷ all ↦* ((ss.take (sint.nat k)).map netutil.peerURLOf ++
        List.replicate (ss.length - sint.nat k) (zero_val _root_.Perennial.net.url.URL)) ∗
      "Hs" ∷ sl ↦*{dq} ss ∗ "all" ∷ all_ptr ↦ all ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z sl.len⌝ : IProp GF)
    $$ [i Hiu «in» Hall Hs all]
  · iexists W64 0, _, _
    rw [show sint.nat (W64 0) = 0 from by decide, List.take_zero, List.map_nil, List.nil_append, Nat.sub_zero, Hsl.1]
    iframe
    ipureintro
    exact ⟨by decide, Hsl.2⟩
  wp_for HF
  obtain ⟨Hk1, Hk2⟩ := Hk
  (try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false])
  wp_if_destruct
  · have Hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sl.len := ⟨Hk1, Hif⟩
    simp only [Hb, _root_.and_self, ↓reduceIte]
    list_elem ss (sint.nat k) as s
    have hs : types.plainPeerURL s := hss s (List.mem_of_getElem? Hs_lookup)
    wp_apply (wp_load_slice_index sl (sint.Z k) ss dq s Hk1) $$ [Hs] as Hs
    · iframe; ipureintro; exact Hs_lookup
    (try wp_auto)
    wp_apply hTrim
    rw [types.trimSpace_plainPeer s hs]
    (try wp_auto)
    wp_apply (hParse s (netutil.parseOk_plainPeer s hs)) as %u %err Hr
    rw [netutil.parseURL_plainPeer s hs]
    simp only [_root_.Perennial.net.url.userAt]
    icases Hr with ⟨%Herr, %ul, Hup, %Hul⟩
    subst Herr Hul
    (try wp_auto)
    obtain ⟨host, port, hsp, hc⟩ := types.plainHostPort_split (s.drop 7) hs.2
    have hSp := hSplit host port hc
    rw [← hsp] at hSp
    wp_apply hSp
    (try wp_auto)
    have Hba : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z all.len := by rw [hall]; exact Hb
    try simp only [Hba, _root_.and_self, ite_true]
    (try wp_auto)
    have hkn : sint.nat k < ss.length := (List.getElem?_eq_some_iff.1 Hs_lookup).1
    have hAl : ((ss.take (sint.nat k)).map netutil.peerURLOf).length = sint.nat k := by
      rw [List.length_map, List.length_take]; omega
    rw [show ({ scheme := go!"http", host := s.drop 7 } : _root_.Perennial.net.url.URLRec).val null =
      netutil.peerURLOf s from rfl]
    wp_apply wp_store_slice_index all (sint.Z k) _ (netutil.peerURLOf s) $$ [Hall] as Hall
    · iframe; ipureintro
      refine ⟨Hk1, ?_⟩
      rw [List.length_append, hAl, List.length_replicate]; word
    (try wp_auto)
    have hset := types.set_next ((ss.take (sint.nat k)).map netutil.peerURLOf) (ss.length - sint.nat k)
      (zero_val _root_.Perennial.net.url.URL) (netutil.peerURLOf s) (by omega)
    rw [hAl] at hset
    wp_for_post
    iframe
    iexists k + W64 1, k, s
    iframe
    have hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by unfold sint.nat; word
    have htake : (ss.take (sint.nat k + 1)).map netutil.peerURLOf =
        (ss.take (sint.nat k)).map netutil.peerURLOf ++ [netutil.peerURLOf s] := by
      rw [List.take_add_one, Hs_lookup]; simp
    rw [hk1, htake, show ss.length - (sint.nat k + 1) = ss.length - sint.nat k - 1 by omega, ← hset]
    iframe Hall
    ipureintro
    constructor <;> word
  · (try wp_auto)
    have hk : sint.nat k = ss.length := by rw [Hsl.1]; unfold sint.nat; word
    rw [hk, List.take_length, Nat.sub_self, List.replicate_zero, List.append_nil]
    ihave %Hbd := types.urlSlice_length_lt _ _ $$ Hall
    ihave #Hsorter := types.urls_sorter hLen hStr us_ptr all ss ss.length $$ Hpkg
    wp_method_call
    wp_auto
    wp_apply (hSort _root_.Perennial.net.url.URL
        (interface.mk (go.GoType.PointerType go_etcd_io.etcd.client.pkg.v3.types.URLs.ty) #us_ptr)
        (types.urlsR us_ptr all ss ss.length) (ss.map netutil.peerURLOf) none) $$ [us Hall] as %l' ⟨HR, -⟩
    · iframe #
      unfold types.urlsR
      iframe
      ipureintro
      refine ⟨⟨List.length_map _, fun u hu => ?_⟩, by unfold maxAddr at Hbd; omega⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hu
      exact ⟨s, hs, hss s hs, rfl⟩
    unfold types.urlsR
    icases HR with ⟨us, Hall, %Hl'⟩
    (try wp_auto)
    iapply HΦ
    iframe
    ipureintro
    refine ⟨Hl'.1, fun u hu => ?_⟩
    obtain ⟨s, hs, hp, rfl⟩ := Hl'.2 u hu
    exact ⟨s, hs, netutil.peerURLOf_parsed s hp⟩

end proof

end EtcdGrove
end Perennial
