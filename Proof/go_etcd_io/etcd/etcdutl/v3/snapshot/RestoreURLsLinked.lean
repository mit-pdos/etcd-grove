/- For a single discovery entry the range in NewURLsMap executes once.
The resulting map owns one slice containing the parsed peer URL. -/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.types.NewURLsLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreParseLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Build
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLsMap__String

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore

open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.pkg.v3.types.Assumptions]

theorem types.NewURLsMap.wp_proofOne (name url : GoString)
    (hcomma : W8 44 ∉ name) (heq : W8 61 ∉ name) (hurl : types.plainPeerURL url) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.types.NewURLsMap)) (Val #(name ++ go!"=" ++ url)))
    {{ (cl : Loc) (us : GoSlice) (u : _root_.Perennial.net.url.URL), RET (PairV #cl #GoInterface.nil);
        cl ↦$ ((∅ : GMap GoString GoSlice).insert name us) ∗ us ↦* [u] ∗ ⌜types.parsedPeerURL url u⌝ }} := by
  have hno : W8 44 ∉ name ++ url := by
    intro hc
    exact (List.mem_append.1 hc).elim hcomma (types.plainPeerURL_noComma url hurl)
  wp_start
  try wp_auto
  wp_apply types.parse.wp_proofOne name url hno heq $$ Hpkg as %mp %sl ⟨Hm, Hs⟩
  try wp_auto
  wp_apply wp_map_make1 (K := GoString) (V := GoSlice) go.string go_etcd_io.etcd.client.pkg.v3.types.URLs.ty as %out Hout
  try wp_auto
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply (wp_map_for_range (K := GoString) (V := GoSlice) (fun _ i => iprop(
    ∃ (nm : GoString) (ss : GoSlice),
      "%Hi" ∷ ⌜0 ≤ i⌝ ∗ "name" ∷ name_ptr ↦ nm ∗ "urls" ∷ urls_ptr ↦ ss ∗ "cl" ∷ cl_ptr ↦ out ∗
      "Hstep" ∷ (if i = 0 then iprop(out ↦$ (∅ : GMap GoString GoSlice) ∗ sl ↦* [url])
        else iprop(∃ (us : GoSlice) (u : _root_.Perennial.net.url.URL),
          out ↦$ ((∅ : GMap GoString GoSlice).insert name us) ∗ us ↦* [u] ∗ ⌜types.parsedPeerURL url u⌝))))
    _ _ _ mp ((∅ : GMap GoString GoSlice).insert name sl) (DFrac.own 1)) $$ Hm
  iintro %keys ⟨%_, %hlen, %_⟩
  have hsize : ((∅ : GMap GoString GoSlice).insert name sl).size = 1 := by
    rw [GMap.map_size_insert, GMap.lookup_empty, GMap.map_size_empty]; rfl
  rw [hsize] at hlen
  isplitl [name urls cl Hout Hs]
  · iexists _, _
    simp only [↓reduceIte]
    iframe
    isplitr
    · ipureintro; exact Int.le_refl _
    isplitl [Hout]
    · iexact Hout
    iexact Hs
  isplitr
  · imodintro
    iintro %i %key %v ⟨%hk, %hv⟩ HP
    iNamed HP
    have hi : i = 0 := by
      have := (List.getElem?_eq_some_iff.1 hk).1
      omega
    rw [hi]
    simp only [↓reduceIte]
    icases Hstep with ⟨Hout, Hs⟩
    obtain ⟨rfl, rfl⟩ : name = key ∧ sl = v := by
      simpa using (GMap.lookup_insert_Some _ _ _ _ _).1 hv
    try wp_auto
    wp_apply types.NewURLs.wp_linked sl (DFrac.own 1) [url] (by simp) (by simpa using hurl)
      $$ [$Hpkg $Hs] as %us %uvs ⟨-, Hu, %hu⟩
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hu.1
    have hparsed : types.parsedPeerURL url u := by simpa using hu.2
    try wp_auto
    wp_apply wp_mapInsert (K := GoString) (V := GoSlice) _ out ∅ name us $$ [Hout] as Hout
    · iframe
    try wp_auto
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists _, _
    iframe name urls cl
    isplitr
    · ipureintro; omega
    simp only [show (0 : Int) + 1 ≠ 0 by decide, ↓reduceIte]
    iexists us, u
    iframe Hout Hu
    ipureintro; exact hparsed
  iintro HP -
  iNamed HP
  rw [hsize]
  simp only [Int.natCast_one, show (1 : Int) ≠ 0 by decide, ↓reduceIte]
  icases Hstep with ⟨%us, %u, Hout, Hu, %hu⟩
  try wp_auto
  iapply HΦ
  iframe Hout Hu
  ipureintro; exact hu

/-- Normalize the singleton URL for VerifyBootstrap and
NewClusterFromURLsMap, both of which read the map without modifying it.
The bound includes the two separator bytes counted by urlPieceLen. -/
theorem types.NewURLsMap.wp_readOnlyOne (name url : GoString)
    (hcomma : W8 44 ∉ name) (heq : W8 61 ∉ name) (hurl : types.plainPeerURL url)
    (hlen : url.length + name.length + 2 < 2 ^ 61) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.types.NewURLsMap)) (Val #(name ++ go!"=" ++ url)))
    {{ (mp : Loc) (sl : GoSlice), RET (PairV #mp #GoInterface.nil);
        mp ↦$□ ((∅ : GMap GoString GoSlice).insert name sl) ∗
        ([∗map] _k ↦ us ∈ ((∅ : GMap GoString GoSlice).insert name sl), us ↦*□ [netutil.peerURLOf url]) ∗
        ⌜((∅ : GMap GoString GoSlice).insert name sl).domList = [name] ∧
          http.urlRootPlain (netutil.peerURLOf url) ∧
          membership.urlStrOf (netutil.peerURLOf url) = url ∧
          types.urlsMapStrLen ((∅ : GMap GoString GoSlice).insert name sl)
            (fun _ => [netutil.peerURLOf url]) < 2 ^ 61⌝ }} := by
  iintro %Φ Hpkg HΦ
  iapply wp_fupd
  wp_apply types.NewURLsMap.wp_proofOne name url hcomma heq hurl $$ Hpkg
    as %mp %sl %u ⟨Hm, Hu, %hp⟩
  have hu := netutil.parsedPeerURL_unique url u _ hp (netutil.peerURLOf_parsed url hurl)
  subst u
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hhost, hstr⟩ := hp
  have hd : ((∅ : GMap GoString GoSlice).insert name sl).domList = [name] := by
    have hsize : ((∅ : GMap GoString GoSlice).insert name sl).domList.length = 1 := by
      rw [← GMap.size_eq_dom_list_length, GMap.map_size_insert, GMap.lookup_empty, GMap.map_size_empty]
      rfl
    obtain ⟨key, hk⟩ := List.length_eq_one_iff.1 hsize
    have hm := (GMap.mem_dom_list ((∅ : GMap GoString GoSlice).insert name sl) name).2
      (by rw [GMap.lookup_insert]; rfl)
    rw [hk, List.mem_singleton] at hm
    rw [hk, hm]
  imod ownMap_persist _ _ _ $$ Hm with #Hm
  imod ownSlice_persist _ _ _ $$ Hu with #Hu
  imodintro
  iapply HΦ
  iframe Hm
  isplitr
  · ihave Honly := (BigSepM.bigSepM_singleton (M := GMap GoString) (i := name) (x := sl)
      (Φ := fun _ s => iprop(s ↦*□ [netutil.peerURLOf url]))).2 $$ Hu
    iExactEq Honly; rfl
  ipureintro
  refine ⟨hd, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    types.plainHostPort_noEscape _ hhost⟩, hstr.symm, ?_⟩
  simp only [types.urlsMapStrLen, hd, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, types.urlPieceLen, ← hstr]
  omega

end Perennial.EtcdGrove.restore
