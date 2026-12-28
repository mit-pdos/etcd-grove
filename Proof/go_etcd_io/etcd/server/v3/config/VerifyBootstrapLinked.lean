/- A restore with one member and one matching peer URL passes every
   VerifyBootstrap check. The lookup must yield a non-nil slice, the sole
   URL is the first one visited, and the cluster string is nonempty. -/
module

public import Proof.net.http.URLStringPlainLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Build

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode
set_option synthInstance.maxSize 4096

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

section checks
variable [go_etcd_io.etcd.server.v3.config.Assumptions]

theorem config.ServerConfig.hasLocalMember.wp_proofPresent
    (p : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (m : GMap GoString GoSlice) (sl : GoSlice)
    (hsl : m !! cfg.Name' = some sl) (hnil : sl ≠ slice.nil) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config ∗
      structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"Name" p ↦□ cfg.Name' ∗
      structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"InitialPeerURLsMap" p ↦□ cfg.InitialPeerURLsMap' ∗
      cfg.InitialPeerURLsMap' ↦$□ m }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.config.ServerConfig.ty @!! go!"hasLocalMember")) (Val #()))
  {{ RET #GoInterface.nil; True }} := by
  wp_start as ⟨#Hname, #Hmapf, #Hm⟩
  try wp_auto
  wp_apply (wp_map_lookup1 (K := GoString) (V := GoSlice) _ _ cfg.InitialPeerURLsMap' m cfg.Name'
    DFrac.discard) $$ [Hm] as -
  · iframe #
  try wp_auto
  wp_if_destruct
  · simp [hsl] at Hif
    exact hnil Hif |>.elim
  try wp_auto
  iapply HΦ
  itrivial

attribute [-instance] pure_wp_slice_for_range

theorem config.CheckDuplicateURL.wp_proofOne (mp : Loc) (m : GMap GoString GoSlice)
    (urls : GoString → List _root_.Perennial.net.url.URL)
    (hsize : m.size = 1) (hone : ∀ k, (m.lookup k).isSome → (urls k).length = 1)
    (hplain : ∀ k, (m.lookup k).isSome → ∀ u ∈ urls k, http.urlRootPlain u) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config ∗ mp ↦$□ m ∗
      [∗map] k ↦ sl ∈ m, sl ↦*□ urls k }}
    (App (Val (@! go_etcd_io.etcd.server.v3.config.CheckDuplicateURL)) (Val #mp))
  {{ RET #false; True }} := by
  wp_start as ⟨#Hm, #Hurls⟩
  try wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := Bool)) as %ump Hump
  try wp_auto
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  -- Only the first iteration needs the empty map of previously visited URLs.
  iapply (wp_map_for_range (K := GoString) (V := GoSlice) (fun _ i => iprop(
      ∃ (us : GoSlice) (r : Bool),
      "%Hi" ∷ ⌜0 ≤ i⌝ ∗ "um" ∷ um_ptr ↦ ump ∗ "urls" ∷ urls_ptr ↦ us ∗
      "res0" ∷ «$res0_ptr» ↦ r ∗
      "Hump" ∷ (if i = 0 then iprop(ump ↦$ (∅ : GMap GoString Bool)) else True)))
      _ _ _ mp m DFrac.discard) $$ Hm
  iintro %keys ⟨%_, %hlen, %_⟩
  rw [hsize] at hlen
  isplitl [Hump um urls «$res0»]
  · iexists _, _
    simp only [↓reduceIte]
    iframe
    ipureintro; exact Int.le_refl _
  isplitr
  · imodintro
    iintro %i %key %vv ⟨%Hkey, %Hvv⟩ HP
    iNamed HP
    have hi : i = 0 := by
      have := (List.getElem?_eq_some_iff.1 Hkey).1
      omega
    rw [hi]
    simp only [↓reduceIte]
    have hlen' := hone key (by rw [Hvv]; rfl)
    ihave #Hvu := BigSepM.bigSepM_lookup (Φ := fun k (sl : GoSlice) => iprop(sl ↦*□ urls k)) Hvv $$ Hurls
    try wp_auto
    wp_apply (membership.wp_slice_for_range_ro (V := _root_.Perennial.net.url.URL) _ vv (urls key) DFrac.discard _
      (fun j => iprop(um_ptr ↦ ump ∗
        (if j = 0 then iprop(ump ↦$ (∅ : GMap GoString Bool)) else True)))) $$ Hvu [Hump um]
    · simp only [↓reduceIte]; iframe
    · imodintro
      iintro %j %x %hx ⟨um, Hump⟩ -
      have hj : j = 0 := by
        have := (List.getElem?_eq_some_iff.1 hx).1
        omega
      rw [hj]
      simp only [↓reduceIte]
      try wp_auto
      wp_apply (http.wp_URLStringPlain url_ptr (DFrac.own 1) x (hplain key (by rw [Hvv]; rfl) x (List.mem_of_getElem? hx))) $$ [url] as url
      · iexact url
      generalize go!"http://" ++ x.Host' = s
      try wp_auto
      wp_apply (wp_map_lookup1 (K := GoString) (V := Bool) _ _ ump ∅ s (DFrac.own 1)) $$ [Hump] as Hump
      · iframe
      rw [show (zero_val Bool : Bool) = false from rfl]
      try wp_auto
      wp_apply (wp_mapInsert (K := GoString) (V := Bool) _ ump ∅ s true) $$ [Hump] as Hump
      · iframe
      try wp_auto
      isplitr
      · ipureintro; rfl
      iframe um Hvu
      simp only [show (0 : Nat) + 1 ≠ 0 by decide, ↓reduceIte]
      itrivial
    iintro ⟨um, -⟩ -
    try wp_auto
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists vv, r
    simp only [show (0 : Int) + 1 ≠ 0 by decide, ↓reduceIte]
    iframe
    ipureintro; omega
  iintro HP -
  iNamed HP
  try wp_auto
  iapply HΦ
  itrivial

end checks

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

theorem config.ServerConfig.VerifyBootstrap.wp_proofOne
    (p : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (m : GMap GoString GoSlice) (urls : GoString → List _root_.Perennial.net.url.URL)
    (peer : List _root_.Perennial.net.url.URL)
    (Hin : (m.lookup cfg.Name').isSome)
    (Hdom : m.domList = [cfg.Name']) (Hbytes : types.urlsMapStrLen m urls < 2 ^ 61)
    (Hadv : config.advOk peer (urls cfg.Name')) (Hlen : peer.length = 1) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config ∗
      structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"Name" p ↦□ cfg.Name' ∗
      structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"InitialPeerURLsMap" p ↦□ cfg.InitialPeerURLsMap' ∗
      structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"PeerURLs" p ↦□ cfg.PeerURLs' ∗
      structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"Logger" p ↦□ cfg.Logger' ∗
      structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"DiscoveryCfg" p ↦□ cfg.DiscoveryCfg' ∗
      cfg.InitialPeerURLsMap' ↦$□ m ∗ ([∗map] k ↦ sl ∈ m, sl ↦*□ urls k) ∗ cfg.PeerURLs' ↦*□ peer ∗
      zapLoggerOk cfg.Logger' }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.config.ServerConfig.ty @!! go!"VerifyBootstrap")) (Val #()))
  {{ RET #GoInterface.nil; True }} := by
  wp_start as ⟨#Hname, #Hmapf, #Hpeerf, #Hlgf, #Hdcf, #Hm, #Hurls, #Hpeer, #Hzlg⟩
  ihave #Htypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  have Honly : ∀ k, (m.lookup k).isSome → k = cfg.Name' := by
    intro k hk
    simpa [Hdom] using (GMap.mem_dom_list m k).2 hk
  have Hcount : (urls cfg.Name').length = 1 := Hadv.1 ▸ Hlen
  obtain ⟨sl, hsl⟩ : ∃ sl, m !! cfg.Name' = some sl := Option.isSome_iff_exists.1 Hin
  ihave #Hsl := BigSepM.bigSepM_lookup (Φ := fun k (sl : GoSlice) => iprop(sl ↦*□ urls k)) hsl $$ Hurls
  ihave %HslLen := ownSlice_len _ _ _ $$ Hsl
  have hnil : sl ≠ slice.nil := by
    intro heq
    have h := HslLen.1
    rw [heq, Hcount, show sint.nat (slice.nil : GoSlice).len = 0 from rfl] at h
    contradiction
  try wp_auto
  wp_apply (config.ServerConfig.hasLocalMember.wp_proofPresent p cfg m sl hsl hnil) $$ []
  · iframe #
  try wp_auto
  wp_apply (config.ServerConfig.advertiseMatchesCluster.wp_proofNil types.URLs.wp_StringSliceP
    types.URLs.wp_Sort _root_.Perennial.sort.wp_Strings context.wp_TODO context.wp_WithTimeoutTodo
    netutil.wp_URLStringsEqual p cfg m urls peer Hin Hadv) $$ []
  · iframe #
  try wp_auto
  have Hplain : ∀ k, (m.lookup k).isSome → ∀ u ∈ urls k, http.urlRootPlain u := by
    intro k hk u hu
    rw [Honly k hk, ← Hadv.1] at hu
    exact (Hadv.2.2 _ hu).1
  have hsize : m.size = 1 := by rw [GMap.size_eq_dom_list_length, Hdom]; rfl
  wp_apply (config.CheckDuplicateURL.wp_proofOne cfg.InitialPeerURLsMap' m urls hsize
    (fun k hk => by rw [Honly k hk]; exact Hcount) Hplain) $$ []
  · iframe #
  try wp_auto
  have Hsum : (m.domList.map (fun k => (urls k).length)).sum = 1 := by simp [Hdom, Hcount]
  have Hpos : 1 < types.urlsMapStrLen m urls := by
    obtain ⟨u, hu⟩ := List.length_eq_one_iff.1 Hcount
    simp only [types.urlsMapStrLen, Hdom, hu, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, types.urlPieceLen]
    omega
  wp_apply (types.URLsMap.String.wp_proofOne http.wp_URLStringPlain _root_.Perennial.fmt.wp_Sprintf
    _root_.Perennial.sort.wp_Strings _root_.Perennial.strings.wp_Join
    cfg.InitialPeerURLsMap' m urls (by omega) Hplain Hbytes) $$ [] as %s %Hs
  try (· iframe #)
  rw [show decide (s = ([] : GoString)) = false from decide_eq_false (Hs Hsum Hpos)]
  try wp_auto
  iapply HΦ
  itrivial

end Perennial.EtcdGrove
