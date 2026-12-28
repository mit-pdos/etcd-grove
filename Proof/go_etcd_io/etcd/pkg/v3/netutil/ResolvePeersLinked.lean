/- The two-address resolution in urlsEqual, over the opaque resolveURL. -/
module

public import Proof.go_etcd_io.etcd.pkg.v3.netutil.PeerURLsLinked
public import Proof.go_etcd_io.etcd.pkg.v3.flags.URLText
public import Proof.fmt.ErrorfErrs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3
section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.netutil.Assumptions]

set_option maxHeartbeats 2000000 in
theorem netutil.resolveTCPAddrs.wp_peers (ctx : GoInterface) (lg : Loc)
    (a b : GoString) (ha : types.plainPeerURL a) (hb : types.plainPeerURL b)
    (R : IProp GF)
    (hResolve : ∀ s ∈ [a, b],
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.netutil ∗ R }}
        (App (App (App (Val (@! netutil.resolveURL)) (Val #ctx)) (Val #lg)) (Val #(netutil.peerURLOf s)))
      {{ (h : GoString) (err : GoInterface), RET (PairV #h #err);
         R ∗ (fmtErrorOk err ∨ ⌜err = GoInterface.nil ∧ h = s.drop 7⌝) }})
    (x y pairs : GoSlice) :
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.netutil ∗ R ∗
         pairs ↦* [x, y] ∗ x ↦* [netutil.peerURLOf a] ∗ y ↦* [netutil.peerURLOf b] }}
        (App (App (App (Val (@! netutil.resolveTCPAddrs)) (Val #ctx)) (Val #lg)) (Val #pairs))
      {{ (us : GoSlice) (err : GoInterface), RET (PairV #us #err); R ∗
         (fmtErrorOk err ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ u v : GoSlice, us ↦* [u, v] ∗ u ↦* [netutil.peerURLOf a] ∗ v ↦* [netutil.peerURLOf b]) }} := by
  wp_start as ⟨HR, Hp, Hx, Hy⟩
  ihave #Hurl : isPkgInit (PROP := IProp GF) pkg_id.net.url $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave %hl := ownSlice_len $$ Hp
  have hlen : pairs.len = W64 2 := by simp at hl; word
  ipersist Hx
  ipersist Hy
  wp_auto
  wp_apply wp_slice_make2 (V := GoSlice) (W64 0) as %out ⟨Hout, Hcap⟩
  · ipureintro; decide
  try wp_auto
  -- The outer loop accumulates two fresh singleton slices in order.
  ihave HI : (∃ (k : w64) (us acc u v : GoSlice),
      "i" ∷ i_ptr ↦ k ∗ "us" ∷ us_ptr ↦ us ∗ "newurls" ∷ newurls_ptr ↦ acc ∗
      "Hout" ∷ acc ↦* ([u, v].take (sint.nat k)) ∗
      "Hcap" ∷ ownSliceCap GoSlice acc (DFrac.own 1) ∗
      "Hu" ∷ (if 0 < sint.nat k then u ↦* [netutil.peerURLOf a] else True) ∗
      "Hv" ∷ (if 1 < sint.nat k then v ↦* [netutil.peerURLOf b] else True) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ 2⌝ : IProp GF)
    $$ [i us newurls Hout Hcap]
  · iexists W64 0, _, out, x, y
    iframe
    simp [named]; try itrivial
  wp_for HI
  try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false]
  rw [hlen]
  wp_if_destruct
  rotate_left
  · have he : sint.nat k = 2 := by unfold sint.nat; word
    iapply HΦ
    iframe HR
    iright
    isplitr
    · ipureintro; rfl
    iexists u, v
    simp only [he, show 0 < (2 : Nat) by decide, show 1 < (2 : Nat) by decide, ↓reduceIte,
      List.take_succ_cons, List.take_zero]
    iframe
  have hk : sint.nat k = 0 ∨ sint.nat k = 1 := by unfold sint.nat; word
  let src := if sint.nat k = 0 then x else y
  let s := if sint.nat k = 0 then a else b
  have hs : types.plainPeerURL s := by unfold s; split <;> assumption
  have hm : s ∈ [a, b] := by unfold s; split <;> simp
  ihave #Hsrc : iprop(src ↦*□ [netutil.peerURLOf s]) $$ []
  · unfold src s
    split
    · iexact Hx
    · iexact Hy
  ihave %hsl := ownSlice_len $$ Hsrc
  have hlen' : src.len = W64 1 := by simp at hsl; word
  have hi : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z pairs.len := ⟨Hk.1, by rw [hlen]; exact Hif⟩
  simp only [hi, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index _ _ _ _ src Hk.1 $$ [Hp] as Hp
  · iframe; ipureintro; change [x, y][sint.nat k]? = some src
    unfold src; rcases hk with hk | hk <;> rw [hk] <;> rfl
  try wp_auto
  wp_apply wp_slice_make2 (V := _root_.Perennial.net.url.URL) src.len as %n ⟨Hn, -⟩
  · ipureintro; exact hsl.2
  try wp_auto
  ihave %hnl := ownSlice_len $$ Hn
  have hn : n.len = W64 1 := by simp [hlen'] at hnl; word
  -- The first inner loop round-trips the URL through String and Parse.
  have hparsed := netutil.peerURLOf_parsed s hs
  have hurl := flags.urlString_plain s _ hparsed
  have hfields := flags.plain_fields hparsed
  rename_i ji
  irename : (ji ↦ zero_val w64 : IProp GF) => Hji
  ihave Hj : (∃ (j vj : w64),
      "j" ∷ i_ptr ↦ j ∗ "Hji" ∷ ji ↦ vj ∗
      "Hn" ∷ n ↦* [if j = W64 0 then zero_val _root_.Perennial.net.url.URL else netutil.peerURLOf s] ∗
      "%Hjv" ∷ ⌜j = W64 0 ∨ j = W64 1⌝ : IProp GF) $$ [i Hji Hn]
  · iexists W64 0, _
    rw [hlen']
    iframe Hji i
    isplitl [Hn]
    · simp only [named, ite_true, show sint.nat (W64 1) = 1 by rfl, List.replicate_succ, List.replicate_zero]; iexact Hn
    ipureintro; exact Or.inl rfl
  wp_for Hj
  try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false]
  wp_if_destruct
  · have hj : j = W64 0 := by word
    subst j
    have hx0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z src.len := by word
    simp only [hx0, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index src _ [netutil.peerURLOf s] DFrac.discard (netutil.peerURLOf s) hx0.1) $$ [] as -
    · iframe Hsrc; ipureintro; rfl
    try wp_auto
    wp_apply (_root_.Perennial.net.url.URL.String.wp _ _ (netutil.peerURLOf s) hfields.1
      hfields.2.1 hfields.2.2.1 hfields.2.2.2.1 hfields.2.2.2.2) $$ [$Hurl $u] as -
    rw [hurl]
    wp_apply (_root_.Perennial.net.url.Parse.wp s (netutil.parseOk_plainPeer s hs)) as %nu %err Hr
    rw [netutil.parseURL_plainPeer s hs]
    simp only [_root_.Perennial.net.url.userAt]
    icases Hr with ⟨%Herr, %ul, Hup, %Hul⟩
    subst Herr Hul
    try wp_auto
    have hn0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z n.len := by word
    simp only [hn0, _root_.and_self, ↓reduceIte]
    wp_apply wp_store_slice_index $$ [Hn] as Hn
    · iframe Hn; ipureintro; simp
    wp_for_post
    iframe
    iexists W64 0 + W64 1, W64 0
    iframe j Hji
    isplitl [Hn]
    · simp only [named, ite_eq_right (show W64 0 + W64 1 ≠ W64 0 by decide), List.set_cons_zero, netutil.peerURLOf]; iexact Hn
    ipureintro; exact Or.inr rfl
  have hj : j = W64 1 := by word
  subst j
  simp only [ite_eq_right (show W64 1 ≠ W64 0 by decide)]
  try wp_auto
  -- The second inner loop resolves the copy and rewrites only Host.
  rename_i ki
  irename : (ki ↦ zero_val w64 : IProp GF) => Hki
  ihave Hloop : (∃ (j vj : w64),
      "j2" ∷ i_ptr ↦ j ∗ "Hki" ∷ ki ↦ vj ∗
      "%Hjv" ∷ ⌜j = W64 0 ∨ j = W64 1⌝ : IProp GF) $$ [i Hki]
  · iexists W64 0, _
    iframe Hki i
    ipureintro; exact Or.inl rfl
  wp_for Hloop
  try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false]
  wp_if_destruct
  · have hj2 : j = W64 0 := by word
    subst j
    have hn0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z n.len := by word
    simp only [hn0, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index _ _ _ _ (netutil.peerURLOf s) (by decide) $$ [Hn] as Hn
    · iframe; ipureintro; rfl
    try wp_auto
    wp_apply (hResolve s hm) $$ [$HR] as %host %err ⟨HR, Hres⟩
    cases err with
    | ok e =>
      icases Hres with (#He | %h)
      · wp_auto
        wp_apply (_root_.Perennial.net.url.URL.String.wp _ _ (netutil.peerURLOf s) hfields.1
          hfields.2.1 hfields.2.2.1 hfields.2.2.2.1 hfields.2.2.2.2) $$ [$Hurl $u] as -
        wp_apply wp_slice_literal (V := GoInterface)
        isplitr
        · ipureintro; rfl
        iintro %args ⟨Hargs, -⟩
        wp_apply (fmt.ErrorfErrs.wp_proof (GF := GF) (hG := hG) _ _ _ [e] (by errargs_wf)) $$ [$Hfmt $Hargs] as %ei Hei
        · iapply BigSepL.bigSepL_singleton.2; iapply errOk_of_fmtErrorOk $$ He
        try wp_auto
        wp_for_post
        try wp_auto
        wp_for_post
        try wp_auto
        iapply HΦ
        iframe HR
        ileft
        iapply fmtErrorOk_of_errOk $$ Hei
      · cases h.1
    | nil =>
      icases Hres with (Hbad | %h)
      · iunfold fmtErrorOk at Hbad; iexfalso; iexact Hbad
      have hh : host = s.drop 7 := h.2
      subst host
      have hne : s.drop 7 ≠ [] := fun he => by
        have := hs.2; rw [he] at this; exact absurd this (by decide)
      wp_auto
      wp_if_destruct
      all_goals try contradiction
      simp only [hn0, _root_.and_self, ↓reduceIte]
      ihave ⟨Hrec, Hback⟩ := ownSlice_elem_acc (sint.Z (W64 0)) (netutil.peerURLOf s) n _
        [netutil.peerURLOf s] (by decide) rfl $$ Hn
      ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hrec
      iStructNamed Hrec
      wp_auto
      wp_for_post
      iframe
      isplitl [Scheme Opaque User Host Path RawPath OmitHost ForceQuery RawQuery Fragment RawFragment Hback]
      · ihave Hn := Hback $$ %(netutil.peerURLOf s) [Scheme Opaque User Host Path RawPath OmitHost ForceQuery RawQuery Fragment RawFragment]
        · iapply typedPointsto_combine _ _ _ Hnn
          simp only [TypedPointsto.typedPointstoDef, netutil.peerURLOf, _root_.Perennial.net.url.URLRec.val]
          iframe
        simp only [show (sint.Z (W64 0)).toNat = 0 by rfl, List.set_cons_zero]
        iexact Hn
      iexists W64 0 + W64 1, W64 0
      iframe j2 Hki
      ipureintro; exact Or.inr rfl
  -- Appending the current singleton establishes one more output row.
  wp_apply wp_slice_literal (V := GoSlice) [n]
  isplitr
  · ipureintro; rfl
  iintro %lit ⟨Hlit, -⟩
  wp_apply wp_slice_append $$ [$Hout $Hcap $Hlit] as %out' ⟨Hout, Hcap, -⟩
  try wp_auto
  wp_for_post
  iframe
  have hkn : sint.nat (k + W64 1) = sint.nat k + 1 := by unfold sint.nat; word
  rcases hk with hk | hk
  · iexists k + W64 1, src, out', n, y
    simp only [named, hkn, hk, s, ↓reduceIte, List.take_succ_cons, List.take_zero, List.nil_append,
      show 0 < (0 + 1 : Nat) by decide, show ¬ 1 < (0 + 1 : Nat) by decide]
    iframe
    ipureintro; constructor <;> word
  · iexists k + W64 1, src, out', u, n
    simp only [named, hkn, hk, s, ↓reduceIte, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append,
      show 0 < (1 + 1 : Nat) by decide, show 1 < (1 + 1 : Nat) by decide, show 0 < (1 : Nat) by decide,
      show (1 : Nat) ≠ 0 by decide]
    iframe
    ipureintro; constructor <;> word

/-- URLStringsEqual in the membership scan. For different peer URLs
the one opaque helper, resolveURL, can fail with a printable error or
return that peer's unchanged host and port. The preservation premise
is intended for the deployment's canonical decimal ports. It does not
follow from ipv4HostPort alone, which also admits leading zeros. -/
theorem netutil.URLStringsEqual.wp_resolved (ctx : GoInterface) (lg : Loc)
    (sa sb : GoSlice) (da db : DFrac) (a b : GoString)
    (ha : types.plainPeerURL a) (hb : types.plainPeerURL b)
    (hia : netutil.ipv4HostPort (a.drop 7)) (hib : netutil.ipv4HostPort (b.drop 7))
    (R : IProp GF)
    (hResolve : a ≠ b → ∀ s ∈ [a, b],
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.netutil ∗ R }}
        (App (App (App (Val (@! netutil.resolveURL)) (Val #ctx)) (Val #lg)) (Val #(netutil.peerURLOf s)))
      {{ (h : GoString) (err : GoInterface), RET (PairV #h #err);
         R ∗ (fmtErrorOk err ∨ ⌜err = GoInterface.nil ∧ h = s.drop 7⌝) }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.netutil ∗ R ∗
       sa ↦*{da} [a] ∗ sb ↦*{db} [b] }}
      (App (App (App (App (Val (@! netutil.URLStringsEqual)) (Val #ctx)) (Val #lg)) (Val #sa)) (Val #sb))
    {{ (e : GoInterface), RET (PairV #(decide (a = b)) #e);
       R ∗ sa ↦*{da} [a] ∗ sb ↦*{db} [b] ∗
       (if a = b then ⌜e = GoInterface.nil⌝ else fmtErrorOk e) }} :=
  netutil.URLStringsEqual.wp_peer ctx lg sa sb da db a b ha hb hia hib R fun h =>
    netutil.resolveTCPAddrs.wp_peers ctx lg a b ha hb R (hResolve h)

end proof
end Perennial.EtcdGrove
