/- Both passes of urlsEqual when comparing distinct canonical peers.
Resolution remains an explicit caller obligation. -/
module

public import Proof.go_etcd_io.etcd.pkg.v3.netutil.PeerCompareLinked
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.stringsToURLs
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.urlsEqual
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.urlsHostNormalizedEqual
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs__Len
public import Proof.sort.Sort
public import Proof.net.url.Results
public import Proof.fmt.Link
public import Spec.fmt.ErrorOk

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

private theorem sortOne (s : GoSlice) (a : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sort ∗
       isPkgInit pkg_id.go_etcd_io.etcd.client.pkg.v3.types ∗
       s ↦* [netutil.peerURLOf a] }}
      (App (Val (@! _root_.Perennial.sort.«Sort»))
        (Val #(interface.mkOk go_etcd_io.etcd.client.pkg.v3.types.URLs.ty #s)))
    {{ RET #(); s ↦* [netutil.peerURLOf a] }} := by
  iintro %Φ ⟨#Hs, #Ht, Hu⟩ HΦ
  iapply (sort.«Sort».wp_proofShort ⟨go_etcd_io.etcd.client.pkg.v3.types.URLs.ty, #s⟩
    iprop(s ↦* [netutil.peerURLOf a]) (W64 1) (by decide)) $$ [Hu]
  · iframe Hs Hu
    iintro !> %Ψ !> Hx HΨ
    wp_apply (types.URLs.Len.wp_proof (GF := GF) (hG := hG) s [netutil.peerURLOf a] (DFrac.own 1)) $$ [$Ht $Hx] as Hx
    iapply HΨ $$ Hx
  iexact HΦ

theorem netutil.urlsEqual.wp_distinct (ctx : GoInterface) (lg : Loc) (sa sb : GoSlice)
    (a b : GoString) (hne : a ≠ b)
    (ha : types.plainPeerURL a) (hb : types.plainPeerURL b)
    (hia : netutil.ipv4HostPort (a.drop 7)) (hib : netutil.ipv4HostPort (b.drop 7))
    (R : IProp GF)
    (hResolve : ∀ pairs : GoSlice,
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.netutil ∗ R ∗
         pairs ↦* [sa, sb] ∗ sa ↦* [netutil.peerURLOf a] ∗ sb ↦* [netutil.peerURLOf b] }}
        (App (App (App (Val (@! netutil.resolveTCPAddrs)) (Val #ctx)) (Val #lg)) (Val #pairs))
      {{ (us : GoSlice) (err : GoInterface), RET (PairV #us #err); R ∗
         (fmtErrorOk err ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ x y : GoSlice, us ↦* [x, y] ∗ x ↦* [netutil.peerURLOf a] ∗ y ↦* [netutil.peerURLOf b]) }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.netutil ∗ R ∗
       sa ↦* [netutil.peerURLOf a] ∗ sb ↦* [netutil.peerURLOf b] }}
      (App (App (App (App (Val (@! netutil.urlsEqual)) (Val #ctx)) (Val #lg)) (Val #sa)) (Val #sb))
    {{ (e : GoInterface), RET (PairV #false #e); R ∗ fmtErrorOk e }} := by
  wp_start as ⟨HR, Ha, Hb⟩
  ihave #Hsort : isPkgInit (PROP := IProp GF) pkg_id.sort $$ []
  · iPkgInit
  ihave #Htypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave %Hal := ownSlice_len $$ Ha
  ihave %Hbl := ownSlice_len $$ Hb
  have hsa : sa.len = W64 1 := by simp at Hal; word
  have hsb : sb.len = W64 1 := by simp at Hbl; word
  wp_auto
  wp_if_destruct
  all_goals try (exfalso; exact Hif (hsa.trans hsb.symm))
  wp_apply (sortOne sa a) $$ [$Ha $Hsort $Htypes] as Ha
  wp_apply (sortOne sb b) $$ [$Hb $Hsort $Htypes] as Hb
  try wp_auto
  -- Two one-element lists. The first comparison breaks on a mismatch.
  wp_for_core
  wp_auto
  rw [hsa]
  rw [ite_eq_left (by apply decide_eq_true; rfl)]
  wp_auto
  rw [hsa]
  rw [ite_eq_left (by decide)]
  wp_apply wp_load_slice_index _ _ _ _ (netutil.peerURLOf a) (by decide) $$ [Ha] as Ha
  · iframe; ipureintro; rfl
  try wp_auto
  rw [hsa]
  rw [ite_eq_left (by decide)]
  try wp_auto
  wp_apply wp_load_slice_index _ _ _ _ (netutil.peerURLOf a) (by decide) $$ [Ha] as Ha
  · iframe; ipureintro; rfl
  try wp_auto
  rw [hsb]
  rw [ite_eq_left (by decide)]
  try wp_auto
  wp_apply wp_load_slice_index _ _ _ _ (netutil.peerURLOf b) (by decide) $$ [Hb] as Hb
  · iframe; ipureintro; rfl
  wp_apply (netutil.urlsHostNormalizedEqual.wp_peer a b ha hb hia hib)
  rw [decide_eq_false hne]
  wp_auto
  wp_for_post
  try wp_auto
  wp_apply wp_slice_literal (V := GoSlice) [sa, sb]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_apply (hResolve _) $$ [$HR $Ha $Hb $Hsl] as %us %err ⟨HR, Hres⟩
  cases err with
  | ok ei =>
    wp_auto
    iapply HΦ
    iframe HR
    icases Hres with (He | ⟨%h, -⟩)
    · iexact He
    · cases h
  | nil =>
    icases Hres with (Hbad | ⟨-, %x, %y, Hus, Hx, Hy⟩)
    · iunfold fmtErrorOk at Hbad; iexfalso; iexact Hbad
    ihave %hul := ownSlice_len $$ Hus
    ihave %hxl := ownSlice_len $$ Hx
    ihave %hyl := ownSlice_len $$ Hy
    have hu : us.len = W64 2 := by simp at hul; word
    have hx : x.len = W64 1 := by simp at hxl; word
    have hy : y.len = W64 1 := by simp at hyl; word
    wp_auto
    rw [hu, ite_eq_left (by decide)]
    wp_apply wp_load_slice_index _ _ _ _ x (by decide) $$ [Hus] as Hus
    · iframe; ipureintro; rfl
    try wp_auto
    rw [hu, ite_eq_left (by decide)]
    wp_apply wp_load_slice_index _ _ _ _ y (by decide) $$ [Hus] as Hus
    · iframe; ipureintro; rfl
    wp_apply (sortOne x a) $$ [$Hx $Hsort $Htypes] as Hx
    wp_apply (sortOne y b) $$ [$Hy $Hsort $Htypes] as Hy
    try wp_auto
    -- The second comparison returns a formatting error on a mismatch.
    wp_for_core
    wp_auto
    rw [hx, ite_eq_left (by apply decide_eq_true; rfl)]
    wp_auto
    rw [hx, ite_eq_left (by decide)]
    wp_apply wp_load_slice_index _ _ _ _ (netutil.peerURLOf a) (by decide) $$ [Hx] as Hx
    · iframe; ipureintro; rfl
    try wp_auto
    rw [hx, ite_eq_left (by decide)]
    wp_apply wp_load_slice_index _ _ _ _ (netutil.peerURLOf a) (by decide) $$ [Hx] as Hx
    · iframe; ipureintro; rfl
    try wp_auto
    rw [hy, ite_eq_left (by decide)]
    wp_apply wp_load_slice_index _ _ _ _ (netutil.peerURLOf b) (by decide) $$ [Hy] as Hy
    · iframe; ipureintro; rfl
    wp_apply (netutil.urlsHostNormalizedEqual.wp_peer a b ha hb hia hib)
    rw [decide_eq_false hne]
    wp_auto
    ihave #Hurl : isPkgInit (PROP := IProp GF) pkg_id.net.url $$ []
    · iPkgInit
    ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
    · iPkgInit
    rw [hx, ite_eq_left (by decide)]
    -- Go takes addresses of the two elements to call URL.String.
    icases ownSlice_elem_acc (sint.Z (W64 0)) (netutil.peerURLOf a) x _ [netutil.peerURLOf a] (by decide) rfl $$ Hx with ⟨Hxa, -⟩
    wp_apply (_root_.Perennial.net.url.URL.String.wp _ _ (netutil.peerURLOf a)
      (by intro h; cases h) rfl rfl rfl rfl) $$ [$Hurl $Hxa] as -
    try wp_auto
    rw [hy, ite_eq_left (by decide)]
    icases ownSlice_elem_acc (sint.Z (W64 0)) (netutil.peerURLOf b) y _ [netutil.peerURLOf b] (by decide) rfl $$ Hy with ⟨Hyb, -⟩
    wp_apply (_root_.Perennial.net.url.URL.String.wp _ _ (netutil.peerURLOf b)
      (by intro h; cases h) rfl rfl rfl rfl) $$ [$Hurl $Hyb] as -
    wp_apply wp_slice_literal (V := GoInterface)
    isplitr
    · ipureintro; rfl
    iintro %args ⟨Hargs, -⟩
    wp_apply (fmt.wp_Errorf (GF := GF) (hG := hG) _ _ _ _) $$ [$Hfmt $Hargs] as %e ⟨-, #Hes, %hem, -⟩
    · fmt_args_ok

    try wp_auto
    wp_for_post
    try wp_auto
    iapply HΦ
    iframe HR
    iapply fmtErrorOk_of_errorf _ hem $$ Hes

/-- Compare two candidate peer URL strings, preserving the caller's
slices and resolver resources. The resolver obligation arises only
on a mismatch. On success it must preserve both addresses. -/
theorem netutil.URLStringsEqual.wp_peer (ctx : GoInterface) (lg : Loc)
    (sa sb : GoSlice) (da db : DFrac) (a b : GoString)
    (ha : types.plainPeerURL a) (hb : types.plainPeerURL b)
    (hia : netutil.ipv4HostPort (a.drop 7)) (hib : netutil.ipv4HostPort (b.drop 7))
    (R : IProp GF)
    (hResolve : a ≠ b → ∀ x y pairs : GoSlice,
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.netutil ∗ R ∗
         pairs ↦* [x, y] ∗ x ↦* [netutil.peerURLOf a] ∗ y ↦* [netutil.peerURLOf b] }}
        (App (App (App (Val (@! netutil.resolveTCPAddrs)) (Val #ctx)) (Val #lg)) (Val #pairs))
      {{ (us : GoSlice) (err : GoInterface), RET (PairV #us #err); R ∗
         (fmtErrorOk err ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ u v : GoSlice, us ↦* [u, v] ∗ u ↦* [netutil.peerURLOf a] ∗ v ↦* [netutil.peerURLOf b]) }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.netutil ∗ R ∗
       sa ↦*{da} [a] ∗ sb ↦*{db} [b] }}
      (App (App (App (App (Val (@! netutil.URLStringsEqual)) (Val #ctx)) (Val #lg)) (Val #sa)) (Val #sb))
    {{ (e : GoInterface), RET (PairV #(decide (a = b)) #e);
       R ∗ sa ↦*{da} [a] ∗ sb ↦*{db} [b] ∗
       (if a = b then ⌜e = GoInterface.nil⌝ else fmtErrorOk e) }} := by
  have hStr : netutil.stringsToURLs.spec (GF := GF) (hG := hG) :=
    netutil.stringsToURLs.wp_proof _root_.Perennial.net.url.Parse.wp
  wp_start as ⟨HR, Ha, Hb⟩
  ihave %Hal := ownSlice_len $$ Ha
  ihave %Hbl := ownSlice_len $$ Hb
  have hab : sa.len = sb.len := by simp at Hal Hbl; word
  wp_auto
  wp_if_destruct
  all_goals try (exfalso; exact Hif hab)
  wp_apply (hStr sa da [a] (by simpa using ha)) $$ [$Ha] as %x ⟨Ha, Hx⟩
  wp_apply (hStr sb db [b] (by simpa using hb)) $$ [$Hb] as %y ⟨Hb, Hy⟩
  simp only [List.map_cons, List.map_nil]
  by_cases h : a = b
  · subst b
    have hNorm : netutil.normalizeHost.spec (GF := GF) (hG := hG) :=
      netutil.normalizeHost.wp_proof _root_.Perennial.net.SplitHostPort.wp_linked
        _root_.Perennial.strings.wp_Trim _root_.Perennial.net.ParseIP.wp_linked
        _root_.Perennial.net.IP.To4.wp_linked _root_.Perennial.net.IP.String.wp_linked
        netutil.normalizePort.wp_proof
    have heq : netutil.urlsEqual.spec (GF := GF) (hG := hG) :=
      netutil.urlsEqual.wp_proof sort.«Sort».wp_proofShort types.URLs.Len.wp_proof
        (netutil.urlsHostNormalizedEqual.wp_proof hNorm)
    wp_apply (heq ctx lg x y [netutil.peerURLOf a] (by simp)
      (fun u hu => by simp at hu; subst u; exact hia)) $$ [$Hx $Hy]
    simp only [ite_true]
    iapply HΦ
    iframe HR Ha Hb
    ipureintro; rfl
  · wp_apply (netutil.urlsEqual.wp_distinct ctx lg x y a b h ha hb hia hib R
      (hResolve h x y)) $$ [$HR $Hx $Hy] as %e ⟨HR, He⟩
    simp only [decide_eq_false h, ite_eq_right h]
    iapply HΦ
    iframe HR Ha Hb He
end proof
end Perennial.EtcdGrove
