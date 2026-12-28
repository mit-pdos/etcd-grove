/-
The proof of `Spec/go_etcd_io/etcd/client/pkg/v3/srv/GetClient.lean` (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.srv.GetClient
public import Spec.go_etcd_io.etcd.client.pkg.v3.srv.GetSRVService
public import Spec.net.LookupSRV
public import Net.Spec.net.JoinHostPort
public import Spec.fmt.ErrorfErrs
public import Spec.net.url.URL__String
public import Proof.fmt.SprintfPure
public import Proof.errors.ErrReadable

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.srv.Assumptions]

/-- `x ↦ v`, the value named. -/
theorem srv.name_val {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (x : Loc) (v : V) :
    (x ↦ v : IProp GF) ⊢ ∃ f : V, ⌜f = v⌝ ∗ x ↦ f := by
  iintro H; iexists v; iframe H; ipureintro; rfl

/-- What `GetClient`'s closure keeps in the variables it captures: the URLs `U` made so far, and the records `R`. -/
def srv.clientVars (urls srvs dom : Loc) (domain : GoString) (U : List _root_.Perennial.net.url.URL)
    (R : List _root_.Perennial.net.SRV) : IProp GF :=
  iprop(∃ (usl ssl : GoSlice) (ps ls : List Loc),
    "domain" ∷ dom ↦ domain ∗ "urls" ∷ urls ↦ usl ∗ "Husl" ∷ usl ↦* ps ∗ "Hucap" ∷ ownSliceCap Loc usl (DFrac.own 1) ∗
    "HU" ∷ ([∗list] p;u ∈ ps;U, p ↦ u) ∗
    "srvs" ∷ srvs ↦ ssl ∗ "Hssl" ∷ ssl ↦* ls ∗ "Hscap" ∷ ownSliceCap Loc ssl (DFrac.own 1) ∗
    "HR" ∷ ([∗list] l;r ∈ ls;R, l ↦ r))

/-- One call of the closure (`srv.go:107-120`), for the scheme `sch`: an error and nothing changed, or the records of the
answer and their URLs appended. -/
def srv.updateSpec (f : GoFunc) (urls srvs dom : Loc) (domain : GoString) : Prop :=
  ∀ (svc sch : GoString) (U : List _root_.Perennial.net.url.URL) (R : List _root_.Perennial.net.SRV),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.srv ∗ srv.clientVars urls srvs dom domain U R }}
    (App (App (Val #f) (Val #svc)) (Val #sch))
  {{ (err : GoInterface), RET #err;
      (⌜err = GoInterface.nil⌝ ∗ ∃ recs : List _root_.Perennial.net.SRV,
        srv.clientVars urls srvs dom domain (U ++ recs.map (srv.clientURL sch)) (R ++ recs) ∗
        ⌜∀ r ∈ recs, _root_.Perennial.net.domainName r.Target'⌝) ∨
      (errReadable err ∗ srv.clientVars urls srvs dom domain U R) }}

set_option hygiene false in
/-- The endpoints' strings and the result (`srv.go:129-133`). -/
local macro "srv_endpoints" : tactic => `(tactic| (
  iunfold srv.clientVars at Hst
  iNamed Hst
  ihave %Hul := ownSlice_len _ _ _ $$ Husl
  ihave %HUl := BigSepL2.bigSepL2_length $$ HU
  obtain ⟨U, hU⟩ : ∃ U, U = rh.map (srv.clientURL go!"https") ++ rp.map (srv.clientURL go!"http") := ⟨_, rfl⟩
  rw [← hU] at HUl ⊢
  have hshown : ∀ u ∈ U, srv.urlShown u := by
    intro u hu
    rw [hU] at hu
    rcases List.mem_append.1 hu with h | h <;> obtain ⟨r, -, rfl⟩ := List.mem_map.1 h <;>
      exact ⟨fun h => absurd (congrArg List.length h) (by simp [srv.clientURL]), rfl, rfl, rfl, rfl⟩
  try wp_auto
  wp_apply wp_slice_make2 (V := GoString) as %out ⟨Hout, -⟩
  · ipureintro; exact Hul.2
  try wp_auto
  rename_i iu_ptr
  irename : (iu_ptr ↦ zero_val w64 : IProp GF) => Hiu
  ihave HF : (∃ (k iv : w64) (xs : List GoString),
      "i" ∷ i_ptr ↦ k ∗ "Hiu" ∷ iu_ptr ↦ iv ∗ "Hout" ∷ out ↦* xs ∗ "urls" ∷ urls_ptr ↦ usl ∗ "Husl" ∷ usl ↦* ps ∗
      "HU" ∷ ([∗list] p;u ∈ ps;U, p ↦ u) ∗ "endpoints" ∷ endpoints_ptr ↦ out ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z usl.len ∧ xs.length = U.length ∧
        ∀ j, j < sint.nat k → xs[j]? = (U.map _root_.Perennial.net.url.urlStringF)[j]?⌝ : IProp GF)
      $$ [i Hiu Hout urls Husl HU endpoints]
  · iexists W64 0, _, _
    iframe
    ipureintro
    refine ⟨by decide, Hul.2, by rw [List.length_replicate, ← HUl, Hul.1], ?_⟩
    intro j hj
    exact absurd hj (by simp)
  wp_for HF
  obtain ⟨Hk1, Hk2, Hk3, Hk4⟩ := Hk
  (try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false])
  wp_if_destruct
  · have Hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z usl.len := ⟨Hk1, Hif⟩
    obtain ⟨p, hp⟩ : ∃ p, ps[sint.nat k]? = some p := ⟨_, List.getElem?_eq_getElem (by rw [Hul.1]; word)⟩
    obtain ⟨u, hu⟩ : ∃ u, U[sint.nat k]? = some u := ⟨_, List.getElem?_eq_getElem (by rw [← HUl, Hul.1]; word)⟩
    have hs := hshown u (List.mem_of_getElem? hu)
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index usl (sint.Z k) ps (DFrac.own 1) p Hk1) $$ [Husl] as Husl
    · iframe Husl; ipureintro; exact hp
    try wp_auto
    (try simp only [Hb, _root_.and_self, ↓reduceIte])
    wp_apply (wp_load_slice_index usl (sint.Z k) ps (DFrac.own 1) p Hk1) $$ [Husl] as Husl
    · iframe Husl; ipureintro; exact hp
    try wp_auto
    icases BigSepL2.bigSepL2_lookup_acc (Φ := fun _ (l : Loc) (u : _root_.Perennial.net.url.URL) => iprop(l ↦ u)) hp hu
      $$ HU with ⟨Hu, Hback⟩
    wp_apply wp_URLString p (DFrac.own 1) u hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 $$ [Hu] as Hu
    · iframe Hu
      try iexact Hurl
    ihave HU := Hback $$ Hu
    try wp_auto
    ihave %Houtl := ownSlice_len $$ Hout
    have Hb' : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z out.len := ⟨Hk1, by word⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    wp_apply wp_store_slice_index $$ [Hout] as Hout
    · iframe; ipureintro; constructor <;> word
    wp_for_post
    iframe
    iexists k + W64 1, k, _
    iframe
    ipureintro
    have hn : sint.nat (k + W64 1) = sint.nat k + 1 := by word
    refine ⟨by word, by word, by simp [Hk3], ?_⟩
    intro j hj
    rw [hn] at hj
    have hkl : sint.nat k < xs.length := by rw [Hk3, ← HUl, Hul.1]; word
    by_cases hjk : j = sint.nat k
    · subst hjk
      rw [List.getElem?_set_self hkl, List.getElem?_map, hu]
      rfl
    · rw [List.getElem?_set_ne (Ne.symm hjk)]
      exact Hk4 j (by omega)
  · try wp_auto
    have hk : sint.nat k = U.length := by rw [← HUl, Hul.1]; word
    have hxs : xs = rh.map (fun r => _root_.Perennial.net.url.urlStringF (srv.clientURL go!"https" r)) ++
        rp.map (fun r => _root_.Perennial.net.url.urlStringF (srv.clientURL go!"http" r)) := by
      have h : xs = U.map _root_.Perennial.net.url.urlStringF := by
        apply List.ext_getElem?
        intro j
        by_cases hj : j < U.length
        · exact Hk4 j (by omega)
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
      rw [h, hU, List.map_append, List.map_map, List.map_map]
      rfl
    irename «$r0» => Hc
    iapply HΦ
    ileft
    isplitr
    · ipureintro; rfl
    iexists out, ssl, ls, rh, rp
    rw [← hxs]
    iframe Hout Hssl HR
    isplitl
    · iexact Hc
    ipureintro
    intro r hr
    rcases List.mem_append.1 hr with h | h
    · exact hd1 r h
    · exact hd2 r h))

set_option maxHeartbeats 1600000 in
theorem srv.GetClient.wp_proof
    (wp_GetSRVService : srv.GetSRVService.spec (GF := GF) (hG := hG))
    (wp_LookupSRV : net.LookupSRV.spec (GF := GF) (hG := hG))
    (wp_JoinHostPort : _root_.Perennial.net.JoinHostPort.spec (GF := GF) (hG := hG))
    (wp_URLString : _root_.Perennial.net.url.URL.String.spec (GF := GF) (hG := hG))
    (hSprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (wp_ErrorfErrs : fmt.ErrorfErrs.spec (GF := GF) (hG := hG)) :
    srv.GetClient.spec (GF := GF) (hG := hG) := by
  intro service domain serviceName
  wp_start as -
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hurl : isPkgInit (PROP := IProp GF) pkg_id.net.url $$ []
  · iPkgInit
  ihave #Hsi := go_etcd_io.etcd.client.pkg.v3.srv.srvInit_of_isPkgInit $$ Hpkg
  iunfold go_etcd_io.etcd.client.pkg.v3.srv.srvInit at Hsi
  icases Hsi with ⟨#Hlk, -⟩
  wp_auto
  icases srv.name_val _ _ $$ updateURLs with ⟨%f, %hf, updateURLs⟩
  have hup : srv.updateSpec (GF := GF) (hG := hG) f urls_ptr srvs_ptr domain_ptr domain := by
    intro svc sch U R
    subst hf
    iintro %Ψ ⟨#Hpkg, Hst⟩ HΨ
    iunfold srv.clientVars at Hst
    iNamed Hst
    ihave #Hsi := go_etcd_io.etcd.client.pkg.v3.srv.srvInit_of_isPkgInit $$ Hpkg
    iunfold go_etcd_io.etcd.client.pkg.v3.srv.srvInit at Hsi
    icases Hsi with ⟨#Hlk, -⟩
    ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
    · iPkgInit
    ihave #Hnet : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
    · iPkgInit
    try wp_auto
    wp_apply wp_LookupSRV as %cname %sl %err Hres
    try wp_auto
    icases Hres with (⟨%he, %ls1, %recs, Hsl, Hrecs, %hdom⟩ | #He)
    · subst he
      try wp_auto
      ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
      ihave %Hlr := BigSepL2.bigSepL2_length $$ Hrecs
      ihave HJ : (∃ (jj : w64) (p0 : Loc) (usl : GoSlice) (ps : List Loc),
          "i" ∷ i_ptr ↦ jj ∗ "srv" ∷ srv_ptr ↦ p0 ∗ "urls" ∷ urls_ptr ↦ usl ∗ "Husl" ∷ usl ↦* ps ∗
          "Hucap" ∷ ownSliceCap Loc usl (DFrac.own 1) ∗
          "HU" ∷ ([∗list] p;u ∈ ps;U ++ (recs.take (sint.nat jj)).map (srv.clientURL sch), p ↦ u) ∗
          "Hrecs" ∷ ([∗list] l;r ∈ ls1;recs, l ↦ r) ∗ "Hsl" ∷ sl ↦* ls1 ∗ "scheme" ∷ scheme_ptr ↦ sch ∗
          "%Hj" ∷ ⌜0 ≤ sint.Z jj ∧ sint.Z jj ≤ sint.Z sl.len⌝ : IProp GF)
          $$ [i srv urls Husl Hucap HU Hrecs Hsl scheme]
      · iexists W64 0, _, usl, ps
        rw [show sint.nat (W64 0) = 0 by decide, List.take_zero, List.map_nil, List.append_nil]
        iframe
        ipureintro
        exact ⟨by word, by word⟩
      wp_for HJ
      obtain ⟨hk0, hk1⟩ := Hj
      (try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false])
      wp_if_destruct
      · have Hif2 := Hif
        obtain ⟨p, hp⟩ : ∃ p, ls1[sint.nat jj]? = some p := ⟨_, List.getElem?_eq_getElem (by rw [Hsll.1]; word)⟩
        obtain ⟨r, hr⟩ : ∃ r, recs[sint.nat jj]? = some r :=
          ⟨_, List.getElem?_eq_getElem (by rw [← Hlr, Hsll.1]; word)⟩
        rw [ite_eq_left (show 0 ≤ sint.Z jj ∧ sint.Z jj < sint.Z sl.len from ⟨hk0, Hif2⟩)]
        wp_apply wp_load_slice_index sl (sint.Z jj) ls1 (DFrac.own 1) p hk0 $$ [Hsl] as Hsl
        · iframe Hsl; ipureintro; exact hp
        try wp_auto
        icases BigSepL2.bigSepL2_lookup_acc (Φ := fun _ (l : Loc) (r : _root_.Perennial.net.SRV) => iprop(l ↦ r)) hp hr
          $$ Hrecs with ⟨Hr, Hback⟩
        try wp_auto
        wp_apply (wp_slice_literal (V := GoInterface) [interface.mkOk go.uint16 #r.Port'])
        isplitr
        · ipureintro; rfl
        iintro %a1 ⟨Ha1, -⟩
        wp_apply (fmt.wp_Sprintf_pure hSprintf go!"%d" [.dir none _root_.Perennial.fmt.verb_d] _ _ _ _
            (by fmt_encode) (by fmt_fits) (.int _ _ _ _ (.uint16 _) .nil)) $$ [$Ha1] as %ps1 ⟨-, %hps⟩
        have eps : ps1 = _root_.Perennial.fmt.decimal (uint.Z r.Port') := by
          simp (config := { decide := true }) [hps, _root_.Perennial.fmt.render, _root_.Perennial.fmt.dirOutFn,
            _root_.Perennial.fmt.decimalPad_zero]
        subst eps
        clear hps
        try wp_auto
        wp_apply wp_JoinHostPort
        try wp_auto
        wp_apply (wp_slice_literal (V := Loc) [«$sl0_ptr»])
        isplitr
        · ipureintro; rfl
        iintro %a2 ⟨Ha2, -⟩
        wp_apply wp_slice_append (V := Loc) _ _ _ _ _ $$ [$Husl $Hucap $Ha2] as %usl' ⟨Husl, Hucap, -⟩
        try wp_auto
        ihave Hrecs := Hback $$ Hr
        irename «$sl0» => Hnew
        wp_for_post
        iframe
        iexists jj + W64 1, _, usl', ps ++ [«$sl0_ptr»]
        iframe
        isplitl
        · rw [show sint.nat (jj + W64 1) = sint.nat jj + 1 by word, List.take_add_one, hr, Option.toList_some,
            List.map_append, ← List.append_assoc]
          iapply (BigSepL2.bigSepL2_append (Φ := fun _ (l : Loc) (u : _root_.Perennial.net.url.URL) => iprop(l ↦ u))
            (Or.inr rfl)).2
          iframe HU
          rw [List.map_cons, List.map_nil]
          iapply (BigSepL2.bigSepL2_singleton (Φ := fun _ (l : Loc) (u : _root_.Perennial.net.url.URL) => iprop(l ↦ u))).2
          unfold srv.clientURL
          iexact Hnew
        ipureintro
        exact ⟨by word, by word⟩
      · have Hif2 := Hif
        try wp_auto
        have hall : recs.take (sint.nat jj) = recs := List.take_of_length_le (by rw [← Hlr, Hsll.1]; word)
        rw [hall]
        wp_apply wp_slice_append (V := Loc) _ _ _ _ _ $$ [$Hssl $Hscap $Hsl] as %ssl' ⟨Hssl, Hscap, -⟩
        try wp_auto
        iapply HΨ
        ileft
        isplitr
        · ipureintro; rfl
        iexists recs
        isplitl
        · iunfold srv.clientVars
          iexists _, ssl', _, ls ++ ls1
          iframe domain urls Husl Hucap HU srvs Hssl Hscap
          iapply (BigSepL2.bigSepL2_append (Φ := fun _ (l : Loc) (r : _root_.Perennial.net.SRV) => iprop(l ↦ r)) (Or.inr Hlr)).2
          iframe HR Hrecs
        ipureintro; exact hdom
    · ihave %hne := errReadable_ne _ $$ He
      cases err with
      | nil => exact absurd rfl hne
      | ok e =>
      try wp_auto
      iapply HΨ
      iright
      iframe He
      iunfold srv.clientVars
      iexists usl, ssl, ps, ls
      iframe
  clear hf
  ihave Hst : srv.clientVars urls_ptr srvs_ptr domain_ptr domain [] [] $$ [urls srvs domain]
  · iunfold srv.clientVars
    iexists slice.nil, slice.nil, [], []
    iframe
    ihave Hs1 := (ownSlice_nil (GF := GF) (V := Loc) (DFrac.own 1))
    ihave Hc1 := (ownSliceCap_nil (GF := GF) (V := Loc))
    isplitl [Hs1]
    · iexact Hs1
    isplitl [Hc1]
    · iexact Hc1
    isplitl []
    · iapply BigSepL2.bigSepL2_nil.2; itrivial
    ihave Hs2 := (ownSlice_nil (GF := GF) (V := Loc) (DFrac.own 1))
    ihave Hc2 := (ownSliceCap_nil (GF := GF) (V := Loc))
    isplitl [Hs2]
    · iexact Hs2
    isplitl [Hc2]
    · iexact Hc2
    iapply BigSepL2.bigSepL2_nil.2; itrivial
  wp_apply wp_GetSRVService $$ [$Hpkg]
  wp_apply (hup _ go!"https" [] []) $$ [$Hpkg $Hst] as %e1 H1
  ihave H1 : (∃ rh : List _root_.Perennial.net.SRV, ⌜∀ r ∈ rh, _root_.Perennial.net.domainName r.Target'⌝ ∗
      srv.clientVars urls_ptr srvs_ptr domain_ptr domain (rh.map (srv.clientURL go!"https")) rh ∗ errReadableOrNil e1 :
      IProp GF) $$ [H1]
  · icases H1 with (⟨%h1, %rh, Hst, %hd⟩ | ⟨#He1, Hst⟩)
    · subst h1
      iexists rh
      rw [List.nil_append, List.nil_append]
      iframe Hst
      isplitr
      · ipureintro; exact hd
      iapply errReadableOrNil_nil
    · iexists []
      isplitr
      · ipureintro; exact fun r h => nomatch h
      rw [List.map_nil]
      isplitl
      · iexact Hst
      iapply errReadableOrNil_of _ $$ He1
  icases H1 with ⟨%rh, %hd1, Hst, #He1⟩
  try wp_auto
  wp_apply wp_GetSRVService $$ [$Hpkg]
  wp_apply (hup _ go!"http" _ _) $$ [$Hpkg $Hst] as %e2 H2
  ihave H2 : (∃ rp : List _root_.Perennial.net.SRV, ⌜∀ r ∈ rp, _root_.Perennial.net.domainName r.Target'⌝ ∗
      srv.clientVars urls_ptr srvs_ptr domain_ptr domain
        (rh.map (srv.clientURL go!"https") ++ rp.map (srv.clientURL go!"http")) (rh ++ rp) ∗ errReadableOrNil e2 :
      IProp GF) $$ [H2]
  · icases H2 with (⟨%h1, %rp, Hst, %hd⟩ | ⟨#He2, Hst⟩)
    · subst h1
      iexists rp
      iframe Hst
      isplitr
      · ipureintro; exact hd
      iapply errReadableOrNil_nil
    · iexists []
      rw [List.map_nil, List.append_nil, List.append_nil]
      iframe Hst
      isplitr
      · ipureintro; exact fun r h => nomatch h
      iapply errReadableOrNil_of _ $$ He2
  icases H2 with ⟨%rp, %hd2, Hst, #He2⟩
  try wp_auto
  cases e1 with
  | nil =>
    try wp_auto
    srv_endpoints
  | ok x1 =>
    try wp_auto
    cases e2 with
    | nil =>
      try wp_auto
      srv_endpoints
    | ok x2 =>
      try wp_auto
      iunfold errReadableOrNil at He1
      iunfold errReadableOrNil at He2
      ihave #Ho1 := errOk_of_errReadable x1 $$ He1
      ihave #Ho2 := errOk_of_errReadable x2 $$ He2
      wp_apply (wp_slice_literal (V := GoInterface) [GoInterface.ok x1, GoInterface.ok x2])
      isplitr
      · ipureintro; rfl
      iintro %a ⟨Ha, -⟩
      wp_apply (wp_ErrorfErrs _ _ [GoInterface.ok x1, GoInterface.ok x2] [x1, x2]
          (fmt.errArgsWf_intro (ds := [⟨W8 119, false⟩, ⟨W8 119, false⟩]) (by decide) rfl
            ⟨Or.inr ⟨by simp, by decide, rfl⟩, Or.inr ⟨by simp, by decide, rfl⟩, trivial⟩)) $$ [Ha] as %w #Hw
      · iframe Ha
        iframe #
        try (iapply BigSepL.bigSepL_nil.2; itrivial)
      try wp_auto
      iapply HΦ
      iright
      isplitr
      · ipureintro; rfl
      iexists w
      iframe Hw
      ipureintro; rfl

end proof

end EtcdGrove
end Perennial
