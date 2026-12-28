/-
Proof of `bootstrapNewClusterNoWAL.spec` (claim #34, stage 2, 2026-11-25; `bootstrap.go:379-414` at the
etcd pin): `VerifyBootstrap` (the configuration's name an entry), `NewClusterFromURLsMap` (the members
`memOfList` of the entries, the id `clusterIdOf` of the sorted ids: `bootGo.memMap` and `bootGo.cid`,
`BootBuild.lean`), `MemberByName(cfg.Name)` (this member's id, `bootGo.id`), `isMemberBootstrapped`
(an error if it answers `true`), `ShouldDiscover()` (false: `bootCfgFresh`), the record. (hNS H7, N5, 2026-12-08)
`isMemberBootstrapped` over its one spec (until then the false plain one): the round tripper's `*Transport` fact from
`transport.peerRtOk`, the other members' addresses from `bootNetOk` (`bootNC.other`: a member of `bootGo.memMap` not of
this name is a peer, not this member's id, its peer URLs `bootGo.dir`'s), the sizes from `bootGo.initMapOk`.
-/
module

public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_etcd_io.etcd.server.v3.config.CheckDuplicateURL
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.NewURLsMap
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.JoinCluster
public import Spec.fmt.ErrorfErr
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapNewClusterNoWAL
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.isMemberBootstrapped
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__VerifyBootstrap
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ShouldDiscover
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__BootstrapTimeoutEffective
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.WithMaxLearners
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.NewClusterFromURLsMap
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__MemberByName
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Spec.fmt.Errorf
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBuild

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.api

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (hNS H7, N5) **The values of `memOfList L`** (distinct ids) are a permutation of `L`. -/
private theorem bootNC.memVals_memOfList (L : List apply.MemberM) (hnd : (L.map (·.id)).Nodup)
    (vs : List apply.MemberM) (h : membership.memVals (membership.memOfList L) vs) : vs.Perm L := by
  obtain ⟨keys, hknd, hk, hv⟩ := h
  have hkp : keys.Perm (L.map (·.id)) :=
    (List.perm_ext_iff_of_nodup hknd hnd).2
      (fun k => (hk k).trans (membership.memOfList_isSome L hnd k))
  have heq : (L.map (·.id)).map (fun k => (membership.memOfList L !! k).getD default) = L := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id L]
    apply List.map_congr_left
    intro m hm
    show (membership.memOfList L !! m.id).getD default = m
    rw [(membership.memOfList_lookup_some L hnd m.id m).2 ⟨hm, rfl⟩]
    rfl
  have hp := hkp.map (fun k => (membership.memOfList L !! k).getD default)
  rw [heq] at hp
  exact hv.trans hp

/-- (hNS H7, N5) The other members' peer URLs number at most all members' peer URLs. -/
private theorem bootNC.remote_len (vs : List apply.MemberM) (name : GoString) :
    (remotePeerURLsOf vs name).length ≤ (vs.map (fun m => m.peerURLs.length)).sum := by
  unfold remotePeerURLsOf
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    split
    · rw [List.flatMap_cons, List.length_append]; omega
    · omega

/-- (hNS H7, N5) **A member of the initial cluster not of this name** (`bootGo.memMap`): a peer (`bootGo.ps`), not this
member's id, its peer URLs `bootGo.dir`'s, each `http://` and a host (`bootGo.urlStr`). -/
private theorem bootNC.other (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (hnd : (bootGo.ps U cfg.InitialClusterToken').Nodup) (hname : (U.initMap !! cfg.Name').isSome)
    (k : w64) (mm : apply.MemberM) (hk : bootGo.memMap U cfg.InitialClusterToken' !! k = some mm)
    (hn : mm.name ≠ cfg.Name') :
    k ∈ bootGo.ps U cfg.InitialClusterToken' ∧ k ≠ bootGo.id cfg U ∧
      bootGo.dir U cfg.InitialClusterToken' k = mm.peerURLs ∧
      ∀ u ∈ mm.peerURLs, ∃ a, u = go!"http://" ++ a := by
  obtain ⟨hm, rfl⟩ := bootGo.memMap_some U _ k mm hk
  refine ⟨List.mem_map.2 ⟨mm, hm, rfl⟩, ?_, ?_, ?_⟩
  · intro heq
    have hself := bootGo.memMap_lookup U _ hnd _
      ((bootGo.mem_members U _ _).2 ⟨cfg.Name', hname, rfl⟩)
    unfold bootGo.id at heq
    rw [← heq, hk] at hself
    cases hself
    exact hn rfl
  · unfold bootGo.dir
    split
    · rename_i m' hf
      have hm' := List.mem_of_find?_eq_some hf
      have hid : m'.id = mm.id := by simpa using List.find?_some hf
      have h1 := bootGo.memMap_lookup U _ hnd m' hm'
      rw [hid, hk] at h1
      cases h1
      rfl
    · rename_i hf
      rw [List.find?_eq_none] at hf
      exact absurd (decide_eq_true rfl) (hf mm hm)
  · intro u hu
    obtain ⟨n, -, rfl⟩ := (bootGo.mem_members U _ mm).1 hm
    have hu' : u ∈ (U.initURLs n).map bootGo.urlStr := hu
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hu'
    exact ⟨v.Host', rfl⟩

/-- A member id, as an `fmt` argument: its `String()` returns (`fmt.argOk`). -/
theorem bootNC.id_stringMethodSpec (hIDString : types.ID.String.spec (GF := GF) (hG := hG))
    (id : w64) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types ⊢
      fmt.stringMethodSpec ⟨go_etcd_io.etcd.client.pkg.v3.types.ID.ty, #id⟩ go!"String" := by
  iintro #Hp
  rw [fmt.stringMethodSpec_unfold]
  iintro !> %Φ HΦ
  iapply hIDString id $$ []
  · iexact Hp
  inext
  iintro %s -
  iapply HΦ

/-- `NewClusterFromURLsMap`'s premises on the entries, from `initMapOk`. -/
theorem bootGo.clusterArgs (U : BootURLs) (tok : GoString) (HiOk : bootGo.initMapOk U tok) :
    (U.initMap.domList.map (fun k => (membership.memberOfURLs k (U.initURLs k) tok).id)).Nodup ∧
    W64 0 ∉ U.initMap.domList.map (fun k => (membership.memberOfURLs k (U.initURLs k) tok).id) ∧
    (∀ k, (U.initMap.lookup k).isSome → (U.initURLs k).length ≤ 2 ^ 62) ∧
    (∀ k, (U.initMap.lookup k).isSome → (((U.initURLs k).map membership.urlStrOf).map List.length).sum < 2 ^ 61) := by
  obtain ⟨hnd, hnz, hsz, hsum, hbytes⟩ := HiOk
  let fm : GoString → apply.MemberM := fun k => membership.memberOfURLs k (U.initURLs k) tok
  have hfm : ∀ k, bootGo.memberOf U tok k = fm k := fun k => bootGo.memberOf_eq U tok k
  -- (no `simp` here: it would unfold the ids' SHA-1)
  have heqm : U.initMap.domList.map (fun k => (fm k).id) =
      U.initMap.domList.map (fun k => (bootGo.memberOf U tok k).id) :=
    List.map_congr_left (fun k _ => by rw [hfm])
  have hnd' : (U.initMap.domList.map (fun k => (fm k).id)).Nodup := by
    rw [heqm]; exact hnd
  have hnz' : W64 0 ∉ U.initMap.domList.map (fun k => (fm k).id) := by
    rw [heqm]; exact hnz
  have hlen : ∀ k, (U.initMap.lookup k).isSome → (U.initURLs k).length ≤ 2 ^ 62 := by
    intro k hk
    have hkd : k ∈ U.initMap.domList := (GMap.mem_dom_list _ _).2 hk
    have hle : ∀ l : List GoString, k ∈ l → (U.initURLs k).length ≤
        (l.map (fun k => (U.initURLs k).length)).sum := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons a l ih =>
        rw [List.map_cons, List.sum_cons]
        rcases List.mem_cons.1 hl with rfl | h
        · omega
        · have := ih h; omega
    have := hle _ hkd
    omega
  -- each entry's URL strings, fewer than `2^61` bytes (`NewMember`'s `strings.Join`)
  have hubytes : ∀ k, (U.initMap.lookup k).isSome →
      (((U.initURLs k).map membership.urlStrOf).map List.length).sum < 2 ^ 61 := by
    intro k hk
    have hkd : k ∈ U.initMap.domList := (GMap.mem_dom_list _ _).2 hk
    let F : GoString → Nat := fun k =>
      ((U.initURLs k).map (fun u => k.length + (bootGo.urlStr u).length + 2)).sum
    have hle : ∀ l : List GoString, k ∈ l → F k ≤ (l.map F).sum := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons a l ih =>
        rw [List.map_cons, List.sum_cons]
        rcases List.mem_cons.1 hl with rfl | h
        · omega
        · have := ih h; omega
    have hin : ∀ l : List _root_.Perennial.net.url.URL,
        ((l.map membership.urlStrOf).map List.length).sum ≤
          (l.map (fun u => k.length + (bootGo.urlStr u).length + 2)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        have : (membership.urlStrOf a).length = (bootGo.urlStr a).length := rfl
        omega
    have h1 := hle _ hkd
    have h2 := hin (U.initURLs k)
    have h3 : (U.initMap.domList.map F).sum < 2 ^ 61 := hbytes
    have hF : F k = ((U.initURLs k).map (fun u => k.length + (bootGo.urlStr u).length + 2)).sum := rfl
    omega
  exact ⟨hnd', hnz', hlen, hubytes⟩

/-- A cluster whose member is named has the facts `bootstrapCluster` gives. -/
theorem bootGo.membersOk_of (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (hname : (U.initMap.lookup cfg.Name').isSome) (h : bootGo.initMapOk U cfg.InitialClusterToken') :
    bootGo.membersOk cfg U := by
  have hp := bootGo.members_perm U cfg.InitialClusterToken'
  refine ⟨hname, (hp.map _).nodup_iff.2 (bootGo.entries_ids_nodup U _ h), ?_, ?_⟩
  · intro hm
    have h2 : W64 0 ∈ (bootGo.members U cfg.InitialClusterToken').map (·.id) := hm
    rw [(hp.map _).mem_iff] at h2
    unfold bootGo.entries at h2
    rw [List.map_map] at h2
    exact (bootGo.clusterArgs U _ h).2.1 h2
  · show _ ∈ (bootGo.members U cfg.InitialClusterToken').map (·.id)
    unfold bootGo.members
    exact List.mem_map_of_mem ((List.mergeSort_perm _ _).mem_iff.2
      (List.mem_map_of_mem ((GMap.mem_dom_list _ _).2 hname)))

/-- The owned cluster of `U'`'s entries is the one `clusterBuilt` says of `U`, if they have the same text. -/
theorem bootNC.clusterBuilt_same (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) {U U' : BootURLs}
    (hs : bootGo.SameText U U') (h : bootGo.initMapOk U cfg.InitialClusterToken') (c : Loc) (ms : GMap w64 Loc)
    (ids : List w64) (hc : c ≠ null)
    (Hids : membership.idsSorted (membership.memOfList (U'.initMap.domList.map
      (fun k => membership.memberOfURLs k (U'.initURLs k) cfg.InitialClusterToken'))) ids) :
    zapLoggerOk cfg.Logger' ∗ membership.clusterOwned c cfg.MaxLearners' ms (membership.memOfList (U'.initMap.domList.map
      (fun k => membership.memberOfURLs k (U'.initURLs k) cfg.InitialClusterToken'))) (membership.clusterIdOf ids) ⊢
      clusterBuilt (GF := GF) c U cfg := by
  have h' := hs.mapOk _ h
  iintro ⟨-, Hcl⟩
  iunfold membership.clusterOwned at Hcl
  icases Hcl with ⟨%lgc, %rp, %dp, Hclg, #Hlgc, Hlid, Hcid, Hbe, Hmu, Hver, Hmem, Hrf, Hrm, Hdg,
    Hdgv, Hml, Hvc⟩
  iunfold clusterBuilt
  rw [hs.memMap _ h, hs.cid _ h, bootGo.memMap_eq U' _ h', bootGo.cid_eq U' _ h' ids Hids]
  iexists ms, lgc, rp, dp
  isplitr
  · ipureintro; exact hc
  iframe
  iframe #

/-- `URLsMap.String`, as `fmt` calls it. -/
theorem bootNC.urlsMap_stringMethodSpec (hStr : types.URLsMap.String.spec (GF := GF) (hG := hG)) (mp : Loc)
    (m : GMap GoString GoSlice) (urls : GoString → List _root_.Perennial.net.url.URL)
    (Hsum : (m.domList.map (fun k => (urls k).length)).sum ≤ 2 ^ 62)
    (Hplain : ∀ k, (m.lookup k).isSome → ∀ u ∈ urls k, http.urlRootPlain u) (Hbytes : types.urlsMapStrLen m urls < 2 ^ 61) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types ∗ mp ↦$□ m ∗ ([∗map] k ↦ sl ∈ m, sl ↦*□ urls k) ⊢
      fmt.stringMethodSpec ⟨go_etcd_io.etcd.client.pkg.v3.types.URLsMap.ty, #mp⟩ go!"String" := by
  iintro ⟨#H1, #H2, #H3⟩
  rw [fmt.stringMethodSpec_unfold]
  iintro !> %Φ' HΦ'
  wp_apply hStr mp m urls Hsum Hplain Hbytes $$ [] as %s' -
  · iframe #
  iapply HΦ'

/-- The slices of a map's URLs, read-only, with their contents as a function of the name. -/
theorem urlsMap_choose (Q : GoString → List _root_.Perennial.net.url.URL → Prop) (M : GMap GoString GoSlice) :
    ([∗map] n ↦ sl ∈ M, ∃ us : List _root_.Perennial.net.url.URL, sl ↦* us ∗ ⌜Q n us⌝) ⊢
      (|==> ∃ us : GoString → List _root_.Perennial.net.url.URL, ([∗map] n ↦ sl ∈ M, sl ↦*□ us n) ∗
        ⌜∀ n, (M.lookup n).isSome → Q n (us n)⌝ : IProp GF) := by
  induction M using GMap.map_ind with
  | h0 =>
    iintro - !>
    iexists (fun _ => [])
    isplitl
    · iapply BigSepM.bigSepM_empty.2; itrivial
    ipureintro
    intro n hn; cases hn
  | hins k v m hk ih =>
    iintro H
    icases (BigSepM.bigSepM_insert (Φ := fun n sl => iprop(∃ us : List _root_.Perennial.net.url.URL, sl ↦* us ∗ ⌜Q n us⌝)) hk).1
      $$ H with ⟨⟨%a, Hv, %Ha⟩, H⟩
    imod ih $$ H with ⟨%f, H, %Hf⟩
    imod ownSlice_persist $$ Hv with #Hv
    imodintro
    iexists (fun i => if i = k then a else f i)
    isplitl
    · iapply (BigSepM.bigSepM_insert (Φ := fun n (sl : GoSlice) => iprop(sl ↦*□ ((fun i => if i = k then a else f i) n))) hk).2
      isplitr
      · dsimp only; rw [if_pos rfl]; iexact Hv
      iapply (BigSepM.bigSepM_mono (PROP := IProp GF) (Φ := fun n (sl : GoSlice) => iprop(sl ↦*□ f n))
        (Ψ := fun n (sl : GoSlice) => iprop(sl ↦*□ ((fun i => if i = k then a else f i) n))) (fun {i x} hi => by
          have hne : i ≠ k := by
            intro e; subst e
            have hi' : m.lookup i = some x := hi
            rw [hk] at hi'; cases hi'
          dsimp only; rw [if_neg hne]))
      iexact H
    ipureintro
    intro n hn
    by_cases h : n = k
    · subst h; dsimp only; rw [if_pos rfl]; exact Ha
    · dsimp only; rw [if_neg h]
      refine Hf n ?_
      have he : (Iris.Std.insert m k v).lookup n = m.lookup n := GMap.lookup_insert_ne _ _ (fun e => h e.symm)
      rw [← he]; exact hn

/-- **What the discovery branch calls**, at the error predicate `Er`. -/
structure bootDiscCallees (Er : GoInterface → IProp GF) : Prop where
  info : zap.Logger.Info.spec (GF := GF) (hG := hG)
  join : ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions], v3discovery.JoinCluster.spec (GF := GF) (hG := hG)
  err : ∀ (x : Loc) (e : GoInterface), e ≠ GoInterface.nil →
    x ↦ (go_etcd_io.etcd.server.v3.etcdserver.errors.DiscoveryError.mk go!"join" e) ⊢ |==> Er (interface.mkOk
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.errors.DiscoveryError.ty) #x)
  text : types.URLsMap.String.specText (GF := GF) (hG := hG)
  str : types.URLsMap.String.spec (GF := GF) (hG := hG)
  parse : types.NewURLsMap.spec (GF := GF) (hG := hG)
  dup : config.CheckDuplicateURL.spec (GF := GF) (hG := hG)

/-- The proof, with the members given or discovered (`specSrcErr`). -/
theorem bootstrapNewClusterNoWAL.wp_proofSrcErr (Er : GoInterface → IProp GF) [hA : ErrAny Er] (D : Prop)
    (hVB : config.ServerConfig.VerifyBootstrap.specErr Er (GF := GF) (hG := hG))
    (hWML : membership.WithMaxLearners.spec (GF := GF) (hG := hG))
    (hNCU : membership.NewClusterFromURLsMap.spec (GF := GF) (hG := hG))
    (hMBN : membership.RaftCluster.MemberByName.spec (GF := GF) (hG := hG))
    (hBTE : config.ServerConfig.BootstrapTimeoutEffective.spec (GF := GF) (hG := hG))
    (hIMB : isMemberBootstrapped.spec (GF := GF) (hG := hG))
    (hSD : config.ServerConfig.ShouldDiscover.spec (GF := GF) (hG := hG))
    (hIDString : types.ID.String.spec (GF := GF) (hG := hG))
    (hErrorf : fmt.Errorf.specErr Er (GF := GF) (hG := hG))
    (hDisc : D → bootDiscCallees Er (GF := GF) (hG := hG)) :
    bootstrapNewClusterNoWAL.specSrcErr Er D (GF := GF) (hG := hG) := by
  intro cfg U0 U H prt Hfresh HD HU Hfips HiOk HiOk1
  have HiOk' := HiOk
  obtain ⟨hnd, hnz, hsz, hsum, hbytes⟩ := HiOk
  -- the entries' members, as the membership package names them
  let tok := cfg.InitialClusterToken'
  let fm : GoString → apply.MemberM := fun k => membership.memberOfURLs k (U0.initURLs k) tok
  have hfm : ∀ k, bootGo.memberOf U0 tok k = fm k := fun k => bootGo.memberOf_eq U0 tok k
  -- (no `simp` here: it would unfold the ids' SHA-1)
  have heqm : U0.initMap.domList.map (fun k => (fm k).id) =
      U0.initMap.domList.map (fun k => (bootGo.memberOf U0 tok k).id) :=
    List.map_congr_left (fun k _ => by rw [hfm])
  have hnd' : (U0.initMap.domList.map (fun k => (fm k).id)).Nodup := by
    rw [heqm]; exact hnd
  have hnz' : W64 0 ∉ U0.initMap.domList.map (fun k => (fm k).id) := by
    rw [heqm]; exact hnz
  have hndE : ((U0.initMap.domList.map fm).map (·.id)).Nodup := by
    rw [List.map_map]; exact hnd'
  have hlen : ∀ k, (U0.initMap.lookup k).isSome → (U0.initURLs k).length ≤ 2 ^ 62 := by
    intro k hk
    have hkd : k ∈ U0.initMap.domList := (GMap.mem_dom_list _ _).2 hk
    have hle : ∀ l : List GoString, k ∈ l → (U0.initURLs k).length ≤
        (l.map (fun k => (U0.initURLs k).length)).sum := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons a l ih =>
        rw [List.map_cons, List.sum_cons]
        rcases List.mem_cons.1 hl with rfl | h
        · omega
        · have := ih h; omega
    have := hle _ hkd
    omega
  -- each entry's URL strings, fewer than `2^61` bytes (`NewMember`'s `strings.Join`)
  have hubytes : ∀ k, (U0.initMap.lookup k).isSome →
      (((U0.initURLs k).map membership.urlStrOf).map List.length).sum < 2 ^ 61 := by
    intro k hk
    have hkd : k ∈ U0.initMap.domList := (GMap.mem_dom_list _ _).2 hk
    let F : GoString → Nat := fun k =>
      ((U0.initURLs k).map (fun u => k.length + (bootGo.urlStr u).length + 2)).sum
    have hle : ∀ l : List GoString, k ∈ l → F k ≤ (l.map F).sum := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons a l ih =>
        rw [List.map_cons, List.sum_cons]
        rcases List.mem_cons.1 hl with rfl | h
        · omega
        · have := ih h; omega
    have hin : ∀ l : List _root_.Perennial.net.url.URL,
        ((l.map membership.urlStrOf).map List.length).sum ≤
          (l.map (fun u => k.length + (bootGo.urlStr u).length + 2)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        have : (membership.urlStrOf a).length = (bootGo.urlStr a).length := rfl
        omega
    have h1 := hle _ hkd
    have h2 := hin (U0.initURLs k)
    have h3 : (U0.initMap.domList.map F).sum < 2 ^ 61 := hbytes
    have hF : F k = ((U0.initURLs k).map (fun u => k.length + (bootGo.urlStr u).length + 2)).sum := rfl
    omega
  wp_start as ⟨#Hzlg, #Hro, #Hrt, #Hnet, Hsrc⟩
  iunfold transport.peerRtOk at Hrt
  icases Hrt with ⟨%t, %Hprt, #HrtAll⟩
  subst Hprt
  iunfold bootNetOk at Hnet
  icases Hnet with ⟨%HnetU, #HnetP⟩
  iunfold bootCfgRO at Hro
  icases Hro with ⟨#Hpeer, #Hcli, #Hmap, #Hurls, %Hsorted⟩
  ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hmpkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Htpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Hfpkg : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  wp_auto
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  -- `cfg.VerifyBootstrap()`
  wp_apply (hVB cfg_ptr cfg U0.initMap U0.initURLs U0.peer hsum HU hbytes Hsorted) $$ [] as %verr Hverr
  · iframe #
  icases Hverr with (Hve | %Hok)
  · ihave %Hne := hA.ne _ $$ Hve
    obtain ⟨ve, rfl⟩ : ∃ ve, verr = GoInterface.ok ve := by
      cases verr with
      | nil => exact absurd rfl Hne
      | ok ve => exact ⟨ve, rfl⟩
    try wp_auto
    iapply HΦ
    iframe Hsrc
    ileft; iexact Hve
  obtain ⟨rfl, hname⟩ := Hok
  try wp_auto
  -- `NewClusterFromURLsMap(cfg.Logger, token, cfg.InitialPeerURLsMap, WithMaxLearners(..))`
  wp_apply hWML cfg.MaxLearners' $$ [] as %f #Hf
  try (· iframe #)
  wp_apply wp_slice_literal (V := GoFunc)
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨Hosl, -⟩
  imod ownSlice_persist $$ Hosl with #Hosl
  wp_apply (hNCU cfg.Logger' tok cfg.InitialPeerURLsMap' U0.initMap U0.initURLs _ f
      cfg.MaxLearners' Hfips HU hnd' hnz' hsz hlen hubytes) $$ [] as %c ⟨%Hcnn, %ms, %ids, %Hids, Hcl⟩
  · iframe #
  try wp_auto
  have hmem : membership.memOfList (U0.initMap.domList.map fm) = bootGo.memMap U0 tok :=
    (bootGo.memMap_eq U0 tok HiOk').symm
  -- this member's entry
  have hdomname : cfg.Name' ∈ U0.initMap.domList := (GMap.mem_dom_list _ _).2 hname
  have hlk : membership.memOfList (U0.initMap.domList.map fm) !! (fm cfg.Name').id =
      some (fm cfg.Name') :=
    (membership.memOfList_lookup_some _ hndE _ _).2 ⟨List.mem_map_of_mem hdomname, rfl⟩
  have huniq : membership.memNamesUniq (membership.memOfList (U0.initMap.domList.map fm)) :=
    membership.memNamesUniq_memOfList _ fm (fun _ => rfl) hndE
  iunfold membership.clusterOwned at Hcl
  icases Hcl with ⟨%lgc, %rp, %dp, Hclg, #Hlgc, Hlid, Hcid, Hbe, Hmu, Hver, Hmem, Hrf, Hrm, Hdg,
    Hdgv, Hml, Hvc⟩
  -- `cl.MemberByName(cfg.Name)`
  wp_apply (hMBN c 1 ms _ cfg.Name' (fm cfg.Name').id (fm cfg.Name') huniq hlk rfl) $$ [Hmu Hmem]
    as %mc ⟨Hmu, Hmem, Hmc⟩
  · iframe #; iframe
  try wp_auto
  -- `isMemberBootstrapped(cfg.Logger, cl, cfg.Name, prt, cfg.BootstrapTimeoutEffective())`
  wp_apply (hBTE cfg_ptr cfg) $$ [] as %tmo -
  · iframe #
  -- (hNS H7, N5) `isMemberBootstrapped.spec`'s premises: the members' sizes, the other members' addresses
  have hpsnd : (bootGo.ps U0 tok).Nodup := by
    show ((bootGo.members U0 tok).map (·.id)).Nodup
    exact ((bootGo.members_perm U0 tok).map _).nodup_iff.2 (bootGo.entries_ids_nodup U0 tok HiOk')
  have hother : ∀ k mm, membership.memOfList (U0.initMap.domList.map fm) !! k = some mm →
      mm.name ≠ cfg.Name' →
      k ∈ bootGo.ps U0 tok ∧ k ≠ bootGo.id cfg U0 ∧ bootGo.dir U0 tok k = mm.peerURLs ∧
        ∀ u ∈ mm.peerURLs, ∃ a, u = go!"http://" ++ a := by
    intro k mm hk hn
    rw [hmem] at hk
    exact bootNC.other cfg U0 hpsnd hname k mm hk hn
  icases membership.memAt_dom c _ ms _ $$ Hmem with ⟨%Hdom, Hmem⟩
  have hszms : GMap.size ms ≤ 2 ^ 62 := by
    have h1 := membership.memOfList_size (U0.initMap.domList.map fm)
    have h2 := GMap.size_eq_dom_list_length U0.initMap
    rw [List.length_map] at h1
    rw [Hdom.2]
    omega
  have hrem : ∀ vs, membership.memVals (membership.memOfList (U0.initMap.domList.map fm)) vs →
      (remotePeerURLsOf vs cfg.Name').length ≤ 2 ^ 62 := by
    intro vs hvs
    have hp := bootNC.memVals_memOfList _ hndE vs hvs
    have h1 := (remotePeerURLsOf_perm vs _ cfg.Name' hp).length_eq
    have h2 := bootNC.remote_len (U0.initMap.domList.map fm) cfg.Name'
    have h3 : ((U0.initMap.domList.map fm).map (fun m => m.peerURLs.length)) =
        U0.initMap.domList.map (fun k => (U0.initURLs k).length) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro k _
      show ((U0.initURLs k).map membership.urlStrOf).length = (U0.initURLs k).length
      exact List.length_map _
    rw [h3] at h2
    omega
  have hurl : ∀ k mm u, membership.memOfList (U0.initMap.domList.map fm) !! k = some mm →
      mm.name ≠ cfg.Name' → u ∈ mm.peerURLs →
      ∃ a, u = go!"http://" ++ a ∧ http.urlHostOk a ∧ (H.proto a).membersOk := by
    intro k mm u hk hn hu
    obtain ⟨h1, h2, h3, h4⟩ := hother k mm hk hn
    obtain ⟨a, rfl⟩ := h4 u hu
    exact ⟨a, rfl, HnetU k a h1 h2 (h3 ▸ hu)⟩
  ihave #HrtH : http.roundTripperOk H
      (GoInterface.ok ⟨go.GoType.PointerType _root_.Perennial.net.http.Transport.ty, #t⟩) $$ []
  · iapply HrtAll
  ihave #Hprotos : (□ ∀ a, ⌜∃ k mm, membership.memOfList (U0.initMap.domList.map fm) !! k = some mm ∧
      mm.name ≠ cfg.Name' ∧ go!"http://" ++ a ∈ mm.peerURLs⌝ -∗ http.httpProtoAt a (H.proto a)) $$ []
  · imodintro
    iintro %a %ha
    obtain ⟨k, mm, hk, hn, hu⟩ := ha
    obtain ⟨h1, h2, h3, -⟩ := hother k mm hk hn
    iapply HnetP
    ipureintro
    exact ⟨h1, h2, h3 ▸ hu⟩
  wp_apply (hIMB cfg.Logger' c cfg.Name' H _ ⟨go.GoType.PointerType _root_.Perennial.net.http.Transport.ty, #t⟩
      tmo 1 ms _ huniq ⟨(fm cfg.Name').id, fm cfg.Name', hlk, rfl⟩ rfl rfl hszms hrem hurl)
      $$ [Hmu Hmem] as %bt ⟨Hmu, Hmem⟩
  · iframe #; iframe
  iunfold membership.memberIs at Hmc
  icases Hmc with ⟨%Hmcnn, %pu, %cu, %il, %nm, %pus, %cus, Hmid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus⟩
  cases bt
  rotate_left
  · -- already bootstrapped: an error
    try wp_auto
    wp_apply wp_slice_literal (V := GoInterface)
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_apply hErrorf _ _ _ _ (by fmt_no_w) $$ [Hasl] as %e ⟨-, He⟩
    · iframe #; iframe Hasl
      fmt_args_intro; simp only [fmt.argOkAt, fmt.argOk]
      isplitr
      · fmt_arg_method; iright; iright; isplitr
        · iapply bootNC.id_stringMethodSpec hIDString $$ Htpkg
        · ipureintro; fmt_method_facts
      itrivial
    try wp_auto
    iapply HΦ
    iframe Hsrc
    ileft; iexact He
  try wp_auto
  -- `cfg.ShouldDiscover()`: no discovery endpoints
  wp_apply (hSD cfg_ptr cfg) $$ [] as %sd %Hsd
  · iframe #
  cases sd
  rotate_left
  · -- the members from the discovery service
    iunfold bootSrc at Hsrc
    icases Hsrc with (%Hown | Hdisc)
    · exact absurd Hown.1 (Hsd.1 rfl)
    iunfold bootDisc at Hdisc
    icases Hdisc with ⟨%srv, %u, %au, %eps, %V, %P, %dqs, %dqa, %γ, %dup, %size, %Hok, %Hinst, Hlt, HdcOk, #Hserves,
      #Hlaw, #Hreads, #Hputs, #Htext⟩
    obtain ⟨iT, iS, iX, iO, Hoff⟩ := Hinst
    have C := hDisc (HD (Hsd.1 rfl))
    have hid0 : (fm cfg.Name').id = bootGo.id cfg U0 := by unfold bootGo.id; rw [hfm]
    ihave Hback : iprop(levelTok 0 ∗ v3discovery.discCfgOk cfg.DiscoveryCfg' dqs dqa au eps P -∗ bootSrc cfg U0 U) $$ []
    · iintro ⟨Hlt, HdcOk⟩
      iunfold bootSrc
      iright
      iunfold bootDisc
      iexists srv, u, au, eps, V, P, dqs, dqa, γ, dup, size
      iframe Hlt HdcOk Hserves Hlaw Hreads Hputs Htext
      ipureintro
      exact ⟨Hok, iT, iS, iX, iO, Hoff⟩
    try wp_auto
    wp_apply C.info
    · iexact Hzlg
    wp_apply (C.text cfg.InitialPeerURLsMap' U0.initMap U0.initURLs cfg.Name' u Hok.dom Hok.url HU hbytes) $$ []
    · iframe #
    ihave #Hdpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery $$ []
    · iPkgInit
    rw [hid0]
    wp_apply (C.join cfg.Logger' _ DFrac.discard dqs dqa cfg.DiscoveryCfg' au eps V P (bootGo.id cfg U0) γ dup size
      (types.urlPiece cfg.Name' u) Hoff Hok.tokLen Hok.textLen) $$ [Hlt HdcOk] as %s %jerr ⟨Hlt, -, HdcOk, Hres⟩
    · iframe #; iframe Hlt HdcOk
      iapply zapLoggerOk_orNil $$ Hzlg
    ihave Hsrc := Hback $$ [Hlt HdcOk]
    · iframe Hlt HdcOk
    icases Hres with (⟨%Heq, #Hj⟩ | %Hne)
    rotate_left
    · -- `JoinCluster` failed
      obtain ⟨ei, rfl⟩ : ∃ ei, jerr = GoInterface.ok ei := by
        cases jerr with
        | nil => exact absurd rfl Hne
        | ok ei => exact ⟨ei, rfl⟩
      wp_auto
      wp_alloc x as Hx
      imod C.err x _ Hne $$ Hx with He
      wp_auto
      iapply HΦ
      iframe Hsrc
      ileft; iexact He
    subst Heq
    imod Htext $$ %s Hj with Ht
    icases Ht with %Ht
    obtain ⟨es, hes, hesnd, hesok, hesdom, hesu⟩ := Ht
    subst hes
    wp_auto
    wp_apply (C.parse es hesok (bootGo.textOf_length HiOk1 es hesnd hesdom hesu)) as %mp %M ⟨HM, Hsls, %HMdom⟩
    imod ownMap_persist $$ HM with #HM
    ihave Hsls : iprop(|==> ∃ us : GoString → List _root_.Perennial.net.url.URL, ([∗map] n ↦ sl ∈ M, sl ↦*□ us n) ∗
        ⌜∀ n, (M.lookup n).isSome → (us n).length = (types.urlsAt es n).length ∧
          ∀ w ∈ us n, ∃ s ∈ types.urlsAt es n, types.parsedPeerURL s w⌝) $$ [Hsls]
    · iapply (urlsMap_choose (fun n us => us.length = (types.urlsAt es n).length ∧
          ∀ w ∈ us, ∃ s ∈ types.urlsAt es n, types.parsedPeerURL s w) M) $$ Hsls
    imod Hsls with ⟨%us, #Hus, %Hus⟩
    -- the parsed cluster, and that it is `U`'s
    let U' : BootURLs := ⟨U.peer, U.client, M, us⟩
    have hesOf : ∀ k, (M.lookup k).isSome → ∃ e ∈ es, e.1 = k := fun k hk => List.mem_map.1 ((HMdom k).1 hk)
    have hsame : bootGo.SameText U U' := by
      refine ⟨fun k => (hesdom k).trans (HMdom k).symm, fun k hk => ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 ((hesdom k).1 hk)
      have h1 := Hus e.1 ((HMdom e.1).2 (List.mem_map_of_mem he))
      rw [hesu e he]
      exact (bootGo.parsed_text hesnd he h1.1 h1.2).1.symm
    have HU' : ∀ k, (M.lookup k).isSome → ∀ w ∈ us k, http.urlRootPlain w := by
      intro k hk
      obtain ⟨e, he, rfl⟩ := hesOf k hk
      have h1 := Hus e.1 hk
      exact (bootGo.parsed_text hesnd he h1.1 h1.2).2
    have HiOk' := hsame.mapOk tok HiOk1
    obtain ⟨a1, a2, a3, a4⟩ := bootGo.clusterArgs U' tok HiOk'
    have hsz2 := HiOk'.2.2.1
    have hsum2 := HiOk'.2.2.2.1
    have hbytes2 : types.urlsMapStrLen M us < 2 ^ 61 := HiOk'.2.2.2.2
    wp_apply (C.dup mp M us) $$ [] as %b -
    · iframe #
    cases b
    rotate_left
    · -- a duplicate URL
      wp_auto
      wp_apply wp_slice_literal (V := GoInterface)
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      wp_apply hErrorf _ _ _ _ (by fmt_no_w) $$ [Hasl] as %e ⟨-, He⟩
      · iframe #; iframe Hasl
        fmt_args_intro; simp only [fmt.argOkAt, fmt.argOk]
        isplitr
        · fmt_arg_method; iright; iright; isplitr
          · iapply bootNC.urlsMap_stringMethodSpec C.str mp M us hsum2 HU' hbytes2
            iframe #
          · ipureintro; fmt_method_facts
        itrivial
      try wp_auto
      iapply HΦ
      iframe Hsrc
      ileft; iexact He
    wp_auto
    wp_apply hWML cfg.MaxLearners' $$ [] as %f2 #Hf2
    try (· iframe #)
    wp_apply wp_slice_literal (V := GoFunc)
    isplitr
    · ipureintro; rfl
    iintro %osl2 ⟨Hosl2, -⟩
    imod ownSlice_persist $$ Hosl2 with #Hosl2
    wp_apply (hNCU cfg.Logger' tok mp M us _ f2 cfg.MaxLearners' Hfips HU' a1 a2 hsz2 a3 a4) $$ []
      as %c2 ⟨%Hc2nn, %ms2, %ids2, %Hids2, Hcl2⟩
    · iframe #
    try wp_auto
    irename «$r0» => Hbc
    iapply HΦ
    iframe Hsrc
    iright
    isplitr
    · ipureintro; rfl
    iexists _
    iframe Hbc
    isplitr
    · ipureintro
      exact ⟨by rw [← Hok.id], rfl, bootGo.membersOk_of cfg U Hok.self HiOk1⟩
    iapply bootNC.clusterBuilt_same cfg hsame HiOk1 c2 ms2 ids2 Hc2nn Hids2
    iframe Hcl2
    iexact Hzlg
  -- no discovery: the cluster is the configuration's own
  iunfold bootSrc at Hsrc
  icases Hsrc with (%Hown | Hdisc)
  rotate_left
  · iunfold bootDisc at Hdisc
    icases Hdisc with ⟨%srv, %u, %au, %eps, %V, %P, %dqs, %dqa, %γ, %dup, %size, %Hok, -⟩
    exact nomatch Hsd.2 Hok.eps
  obtain ⟨hend, rfl⟩ := Hown
  ihave Hsrc : bootSrc cfg U0 U0 $$ []
  · iapply bootSrc_own cfg U0 hend
  try wp_auto
  irename «$r0» => Hbc
  generalize «$r0_ptr» = bcl at *
  iapply HΦ
  iframe Hsrc
  iright
  isplitr
  · ipureintro; rfl
  iexists _
  iframe Hbc
  have hids_eq := bootGo.ps_eq U0 tok HiOk' ids Hids
  isplitr
  · ipureintro
    refine ⟨?_, rfl, ?_⟩
    · show (fm cfg.Name').id = bootGo.id cfg U0
      unfold bootGo.id; rw [hfm]
    · refine ⟨hname, ?_, ?_, ?_⟩
      · rw [hids_eq]; exact Hids.1
      · intro h
        have h2 : W64 0 ∈ (bootGo.members U0 tok).map (·.id) := h
        rw [((bootGo.members_perm U0 tok).map _).mem_iff] at h2
        unfold bootGo.entries at h2
        rw [List.map_map] at h2
        exact hnz' h2
      · show (bootGo.memberOf U0 tok cfg.Name').id ∈ bootGo.ps U0 tok
        rw [hids_eq, Hids.2.1, hfm]
        exact (membership.memOfList_isSome _ hndE _).2
          (List.mem_map.2 ⟨fm cfg.Name', List.mem_map_of_mem hdomname, rfl⟩)
  iunfold clusterBuilt
  rw [← hmem, bootGo.cid_eq U0 tok HiOk' ids Hids]
  iexists ms, lgc, rp, dp
  isplitr
  · ipureintro; exact Hcnn
  iframe
  iframe #

/-- `wp_proof` for any `Er` (`ErrAny`). -/
theorem bootstrapNewClusterNoWAL.wp_proofErr (Er : GoInterface → IProp GF) [hA : ErrAny Er]
    (hVB : config.ServerConfig.VerifyBootstrap.specErr Er (GF := GF) (hG := hG))
    (hWML : membership.WithMaxLearners.spec (GF := GF) (hG := hG))
    (hNCU : membership.NewClusterFromURLsMap.spec (GF := GF) (hG := hG))
    (hMBN : membership.RaftCluster.MemberByName.spec (GF := GF) (hG := hG))
    (hBTE : config.ServerConfig.BootstrapTimeoutEffective.spec (GF := GF) (hG := hG))
    (hIMB : isMemberBootstrapped.spec (GF := GF) (hG := hG))
    (hSD : config.ServerConfig.ShouldDiscover.spec (GF := GF) (hG := hG))
    (hIDString : types.ID.String.spec (GF := GF) (hG := hG))
    (hErrorf : fmt.Errorf.specErr Er (GF := GF) (hG := hG)) :
    bootstrapNewClusterNoWAL.specErr Er (GF := GF) (hG := hG) := by
  intro cfg U H prt Hfresh HU Hfips HiOk
  iintro %Φ ⟨#Hpkg, #H1, #H2, #H3, #H4⟩ HΦ
  iapply (bootstrapNewClusterNoWAL.wp_proofSrcErr Er False hVB hWML hNCU hMBN hBTE hIMB hSD hIDString hErrorf
    (fun h => h.elim) cfg U U H prt Hfresh.new (fun h => h Hfresh.2.1) HU Hfips HiOk HiOk) $$ []
  · iframe #
    iapply bootSrc_own cfg U Hfresh.2.1
  inext
  iintro %c %err ⟨-, Hres⟩
  iapply HΦ
  iexact Hres

theorem bootstrapNewClusterNoWAL.wp_proof
    (hVB : config.ServerConfig.VerifyBootstrap.spec (GF := GF) (hG := hG))
    (hWML : membership.WithMaxLearners.spec (GF := GF) (hG := hG))
    (hNCU : membership.NewClusterFromURLsMap.spec (GF := GF) (hG := hG))
    (hMBN : membership.RaftCluster.MemberByName.spec (GF := GF) (hG := hG))
    (hBTE : config.ServerConfig.BootstrapTimeoutEffective.spec (GF := GF) (hG := hG))
    (hIMB : isMemberBootstrapped.spec (GF := GF) (hG := hG))
    (hSD : config.ServerConfig.ShouldDiscover.spec (GF := GF) (hG := hG))
    (hIDString : types.ID.String.spec (GF := GF) (hG := hG))
    (hErrorf : fmt.Errorf.spec (GF := GF) (hG := hG)) :
    bootstrapNewClusterNoWAL.spec (GF := GF) (hG := hG) :=
  bootstrapNewClusterNoWAL.wp_proofErr errNe (config.ServerConfig.VerifyBootstrap.specErr_errNe hVB) hWML hNCU hMBN hBTE hIMB hSD
    hIDString (fmt.Errorf.specErr_errNe hErrorf)

end proof

end EtcdGrove
end Perennial
