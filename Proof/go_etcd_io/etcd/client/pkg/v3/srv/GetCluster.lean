/-
The proof of `Spec/go_etcd_io/etcd/client/pkg/v3/srv/GetCluster.lean` (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.srv.GetCluster
public import Spec.net.LookupSRV
public import Spec.net.ResolveTCPAddr
public import Net.Spec.net.JoinHostPort
public import Net.Spec.net.TCPAddr__String
public import Spec.fmt.ErrorfWraps
public import Spec.fmt.ErrorfPlainRd
public import Spec.strings.TrimSuffix
public import Spec.net.url.URL__String
public import Proof.fmt.SprintfPure
public import Proof.errors.ErrReadable

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.srv.Assumptions]

theorem errReadableOrNil_ok' (ii : GoInterfaceOk) : errReadableOrNil (GF := GF) (GoInterface.ok ii) ⊢ errReadable (GoInterface.ok ii) := .rfl

set_option hygiene false in
/-- The entry of the record, appended (`srv.go:79`): `nm` is the entry's name. -/
local macro "srv_append" n:term:max : tactic => `(tactic| (
  wp_apply (wp_slice_literal (V := GoInterface) [interface.mkOk go.string #$n, interface.mkOk go.string #scheme,
    interface.mkOk go.string #(_root_.Perennial.net.joinHostPortF (srv.shortHost r.Target') (_root_.Perennial.fmt.decimal (uint.Z r.Port')))])
  isplitr
  · ipureintro; rfl
  iintro %a3 ⟨Ha3, -⟩
  wp_apply (fmt.wp_Sprintf_pure hSprintf go!"%s=%s://%s"
      [.dir none _root_.Perennial.fmt.verb_s, .lit go!"=", .dir none _root_.Perennial.fmt.verb_s, .lit go!"://",
        .dir none _root_.Perennial.fmt.verb_s] _ _ _ _
      (by fmt_encode) (by fmt_fits) (.str _ _ _ (.str _ _ _ (.str _ _ _ .nil)))) $$ [Ha3] as %es ⟨-, %hes⟩
  · iframe Ha3
    try iexact Hfmt
  have hent : srv.clusterEntry scheme name es := by
    refine ⟨$n, r.Target', r.Port', hnm, hrd, ?_⟩
    simp (config := { decide := true }) [hes, _root_.Perennial.fmt.render, _root_.Perennial.fmt.dirOutFn]
  try wp_auto
  wp_apply wp_slice_literal (V := GoString) [es]
  isplitr
  · ipureintro; rfl
  iintro %a4 ⟨Ha4, -⟩
  wp_apply wp_slice_append (V := GoString) _ _ _ _ _ $$ [Hss Hcap Ha4] as %sp' ⟨Hss, Hcap, -⟩
  · iframe
  try wp_auto
  ihave Hrecs := Hback $$ Hr
  wp_for_post
  iframe
  iexists jj + W64 1, _, _, _, _, _
  iframe
  iframe #
  ipureintro
  refine ⟨by word, by word, fun s h => ?_⟩
  rcases List.mem_append.1 h with h | h
  · exact hss s h
  · rw [List.mem_singleton.1 h]; exact hent))

set_option hygiene false in
/-- The entry's generated name (`srv.go:70-73`): `tempName`, then incremented. -/
local macro "srv_number" : tactic => `(tactic| (
  wp_apply (wp_slice_literal (V := GoInterface) [interface.mkOk go.int #tn])
  isplitr
  · ipureintro; rfl
  iintro %a2 ⟨Ha2, -⟩
  wp_apply (fmt.wp_Sprintf_pure hSprintf go!"%d" [.dir none _root_.Perennial.fmt.verb_d] _ _ _ _
      (by fmt_encode) (by fmt_fits) (.int _ _ _ _ (.int _) .nil)) $$ [Ha2] as %nm ⟨-, %hn0⟩
  · iframe Ha2
    try iexact Hfmt
  have hnm : nm = name ∨ ∃ k : w64, nm = _root_.Perennial.fmt.decimal (sint.Z k) := by
    right; exists tn
    simp (config := { decide := true }) [hn0, _root_.Perennial.fmt.render, _root_.Perennial.fmt.dirOutFn,
      _root_.Perennial.fmt.decimalPad_zero]
  try wp_auto))

set_option hygiene false in
/-- The record's host and port (`srv.go:74-76`). -/
local macro "srv_host" : tactic => `(tactic| (
  wp_apply hTrim
  try wp_auto
  wp_apply wp_JoinHostPort
  try wp_auto))

set_option hygiene false in
/-- The scheme check of a record that is the caller's own (`srv.go:77-80`), and the entry. -/
local macro "srv_own" n:term:max : tactic => `(tactic| (
  srv_host
  by_cases hsch : v.Scheme' = scheme
  · rw [decide_eq_true hsch]
    try wp_auto
    srv_append $n
  · rw [decide_eq_false hsch]
    try wp_auto
    wp_apply wp_URLString url_ptr (DFrac.own 1) v hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2 $$ [url] as url
    · iframe url
      try iPkgInit
    try wp_auto
    wp_apply (wp_slice_literal (V := GoInterface)
      [interface.mkOk go.string #(scheme ++ go!"://" ++ _root_.Perennial.net.joinHostPortF (srv.shortHost r.Target') (_root_.Perennial.fmt.decimal (uint.Z r.Port'))),
        interface.mkOk go.string #service, interface.mkOk go.string #(_root_.Perennial.net.url.urlStringF v)])
    isplitr
    · ipureintro; rfl
    iintro %a5 ⟨Ha5, -⟩
    wp_apply (wp_ErrorfPlain _ _ [interface.mkOk go.string #(scheme ++ go!"://" ++ _root_.Perennial.net.joinHostPortF (srv.shortHost r.Target') (_root_.Perennial.fmt.decimal (uint.Z r.Port'))),
        interface.mkOk go.string #service, interface.mkOk go.string #(_root_.Perennial.net.url.urlStringF v)] []
        (fmt.errArgsWf_intro (ds := [⟨W8 115, false⟩, ⟨W8 115, false⟩, ⟨W8 115, false⟩]) (by decide) rfl
          ⟨Or.inl (argWf_string _), Or.inl (argWf_string _), Or.inl (argWf_string _), trivial⟩)
        ⟨_, rfl, by decide⟩) $$ [Ha5] as %e' ⟨#He', -⟩
    · iframe Ha5
      iframe #
      try (iapply BigSepL.bigSepL_nil.2; itrivial)
    ihave #He2 := errReadableOrNil_of _ $$ He'
    try wp_auto
    ihave Hrecs := Hback $$ Hr
    wp_for_post
    iframe
    iexists jj + W64 1, _, _, _, _, _
    iframe
    iframe #
    ipureintro
    exact ⟨by word, by word, hss⟩))

set_option hygiene false in
/-- `GetCluster`'s error return (`srv.go:89-91`): the closure's error `e`, wrapped. -/
local macro "srv_fail" : tactic => `(tactic| (
  try wp_auto
  ihave #Hok := errOk_of_errReadable e $$ He
  wp_apply (wp_slice_literal (V := GoInterface) [interface.mkOk go.string #service, GoInterface.ok e])
  isplitr
  · ipureintro; rfl
  iintro %a ⟨Ha, -⟩
  wp_apply (wp_ErrorfWraps _ _ [interface.mkOk go.string #service, GoInterface.ok e] [e] e
      (fmt.errArgsWf_intro (ds := [⟨W8 115, false⟩, ⟨W8 119, false⟩]) (by decide) rfl ⟨Or.inl (argWf_string _), Or.inr ⟨by simp, by decide, rfl⟩, trivial⟩)
      (by wraps_err) (by simp)) $$ [Ha] as %w ⟨#Hw, #Hwt⟩
  · iframe Ha
    iframe #
    try (iapply BigSepL.bigSepL_singleton.2; iexact Hok)
  try wp_auto
  iapply HΦ
  iframe Hap
  iright
  isplitr
  · ipureintro; rfl
  iapply errReadable_wrapsTo w _
  iframe #))

set_option maxHeartbeats 1600000 in
theorem srv.GetCluster.wp_proof
    (wp_LookupSRV : net.LookupSRV.spec (GF := GF) (hG := hG))
    (wp_ResolveTCPAddr : net.ResolveTCPAddr.spec (GF := GF) (hG := hG))
    (wp_JoinHostPort : _root_.Perennial.net.JoinHostPort.spec (GF := GF) (hG := hG))
    (wp_AddrString : _root_.Perennial.net.TCPAddr.String.spec (GF := GF) (hG := hG))
    (wp_TrimSuffix : strings.TrimSuffix.spec (GF := GF) (hG := hG))
    (wp_URLString : _root_.Perennial.net.url.URL.String.spec (GF := GF) (hG := hG))
    (hSprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (wp_ErrorfPlain : fmt.ErrorfPlainRd.spec (GF := GF) (hG := hG))
    (wp_ErrorfWraps : fmt.ErrorfWraps.spec (GF := GF) (hG := hG)) :
    srv.GetCluster.spec (GF := GF) (hG := hG) := by
  intro scheme service name dns apurls us dq hus
  wp_start as Hap
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hnet : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
  · iPkgInit
  ihave #Hsi := go_etcd_io.etcd.client.pkg.v3.srv.srvInit_of_isPkgInit $$ Hpkg
  iunfold go_etcd_io.etcd.client.pkg.v3.srv.srvInit at Hsi
  icases Hsi with ⟨#Hlk, #Hrs⟩
  have hTrim : ∀ t : GoString, {{ (True : IProp GF) }}
      (App (App (Val #(functions _root_.Perennial.strings.TrimSuffix [])) (Val #t)) (Val #(go!".")))
      {{ RET #(srv.shortHost t); True }} := fun t => wp_TrimSuffix t go!"."
  ihave %Hl := ownSlice_len _ _ _ $$ Hap
  try wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := _root_.Perennial.net.url.URL) go.string _) as %mref Hm
  try wp_auto
  ihave HI : (∃ (j : w64) (u0 : _root_.Perennial.net.url.URL) (m : GMap GoString _root_.Perennial.net.url.URL),
      "i" ∷ i_ptr ↦ j ∗ "url" ∷ url_ptr ↦ u0 ∗ "tcp2ap" ∷ tcp2ap_ptr ↦ mref ∗ "Hm" ∷ mref ↦$ m ∗ "Hap" ∷ apurls ↦*{dq} us ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z apurls.len ∧ ∀ k u, m.lookup k = some u → srv.urlShown u⌝ : IProp GF)
      $$ [i url tcp2ap Hm Hap]
  · iexists W64 0, _, ∅
    iframe
    ipureintro
    refine ⟨by word, by word, ?_⟩
    intro k u h; simp at h
  wp_for HI
  obtain ⟨hj0, hj1, hmu⟩ := Hj
  by_cases Hif : sint.Z j < sint.Z apurls.len
  · (try simp only [decide_eq_true Hif]); wp_pures; cleanup_bool_decide
    (try wp_auto); cleanup_bool_decide
    obtain ⟨u, hu⟩ : ∃ u, us[sint.nat j]? = some u := ⟨_, List.getElem?_eq_getElem (by rw [Hl.1]; word)⟩
    rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z apurls.len from ⟨hj0, Hif⟩)]
    wp_apply wp_load_slice_index apurls (sint.Z j) us dq u hj0 $$ [Hap] as Hap
    · iframe Hap; ipureintro; exact hu
    try wp_auto
    wp_apply wp_ResolveTCPAddr as %ta %terr #Hterr
    try wp_auto
    cases terr with
    | ok te =>
      try wp_auto
      wp_for_post
      iapply HΦ
      iframe Hap
      iright
      isplitr
      · ipureintro; rfl
      iunfold errReadableOrNil at Hterr
      iexact Hterr
    | nil =>
      try wp_auto
      wp_apply wp_AddrString as %ks -
      try wp_auto
      wp_apply (wp_mapInsert (K := GoString) (V := _root_.Perennial.net.url.URL) go.string) $$ Hm as Hm
      try wp_auto
      wp_for_post
      iframe
      iexists j + W64 1, _, _
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      intro k v hv
      by_cases hk : ks = k
      · subst hk
        rw [show (<[ks := u]> m : GMap GoString _root_.Perennial.net.url.URL).lookup ks = some u by simp [GMap.lookup_insert]] at hv
        cases hv
        exact hus _ (List.mem_of_getElem? hu)
      · exact hmu k v (by rw [← GMap.lookup_insert_ne _ _ hk]; exact hv)
  · (try simp only [decide_eq_false Hif, Bool.false_eq_true, ↓reduceIte]); wp_pures; cleanup_bool_decide
    (try simp only [Bool.false_eq_true, ↓reduceIte])
    (try wp_auto); cleanup_bool_decide
    wp_apply wp_LookupSRV as %cname %sl %err Hres
    try wp_auto
    icases Hres with (⟨%he, %ls, %recs, Hsl, Hrecs, %hdom⟩ | #He)
    · subst he
      try wp_auto
      ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
      ihave %Hlr := BigSepL2.bigSepL2_length $$ Hrecs
      ihave HJ : (∃ (jj : w64) (p0 : Loc) (e : GoInterface) (sp : GoSlice) (ss : List GoString) (tn : w64),
          "i" ∷ i_ptr ↦ jj ∗ "srv" ∷ srv_ptr ↦ p0 ∗ "err" ∷ err_ptr ↦ e ∗ "#He" ∷ errReadableOrNil e ∗
          "tempName" ∷ tempName_ptr ↦ tn ∗ "stringParts" ∷ stringParts_ptr ↦ sp ∗ "Hss" ∷ sp ↦* ss ∗
          "Hcap" ∷ ownSliceCap GoString sp (DFrac.own 1) ∗ "Hrecs" ∷ ([∗list] l;r ∈ ls;recs, l ↦ r) ∗ "Hsl" ∷ sl ↦* ls ∗
          "Hm" ∷ mref ↦$ m ∗ "tcp2ap" ∷ tcp2ap_ptr ↦ mref ∗ "name" ∷ name_ptr ↦ name ∗ "scheme" ∷ scheme_ptr ↦ scheme ∗
          "service" ∷ service_ptr ↦ service ∗
          "%Hj" ∷ ⌜0 ≤ sint.Z jj ∧ sint.Z jj ≤ sint.Z sl.len ∧ ∀ s ∈ ss, srv.clusterEntry scheme name s⌝ : IProp GF)
          $$ [i srv err tempName stringParts Hrecs Hsl Hm tcp2ap name scheme service]
      · iexists W64 0, _, _, _, [], _
        iframe
        isplitr
        · iapply errReadableOrNil_nil
        isplitl []
        · iapply ownSlice_nil
        isplitl []
        · iapply ownSliceCap_nil
        ipureintro
        exact ⟨by word, by word, fun s h => nomatch h⟩
      wp_for HJ
      obtain ⟨hk0, hk1, hss⟩ := Hj
      ihave %Hspl := ownSlice_len _ _ _ $$ Hss
      by_cases Hif2 : sint.Z jj < sint.Z sl.len
      · (try simp only [decide_eq_true Hif2]); wp_pures; cleanup_bool_decide
        (try wp_auto); cleanup_bool_decide
        obtain ⟨p, hp⟩ : ∃ p, ls[sint.nat jj]? = some p := ⟨_, List.getElem?_eq_getElem (by rw [Hsll.1]; word)⟩
        obtain ⟨r, hr⟩ : ∃ r, recs[sint.nat jj]? = some r :=
          ⟨_, List.getElem?_eq_getElem (by rw [← Hlr, Hsll.1]; word)⟩
        have hrd := hdom r (List.mem_of_getElem? hr)
        rw [ite_eq_left (show 0 ≤ sint.Z jj ∧ sint.Z jj < sint.Z sl.len from ⟨hk0, Hif2⟩)]
        wp_apply wp_load_slice_index sl (sint.Z jj) ls (DFrac.own 1) p hk0 $$ [Hsl] as Hsl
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
            (by fmt_encode) (by fmt_fits) (.int _ _ _ _ (.uint16 _) .nil)) $$ [$Ha1] as %ps ⟨-, %hps⟩
        have eps : ps = _root_.Perennial.fmt.decimal (uint.Z r.Port') := by
          simp (config := { decide := true }) [hps, _root_.Perennial.fmt.render, _root_.Perennial.fmt.dirOutFn,
            _root_.Perennial.fmt.decimalPad_zero]
        subst eps
        clear hps
        try wp_auto
        wp_apply wp_JoinHostPort
        try wp_auto
        wp_apply wp_ResolveTCPAddr as %ta %terr #Hterr
        try wp_auto
        cases terr with
        | ok te =>
          try wp_auto
          ihave Hrecs := Hback $$ Hr
          wp_for_post
          iframe
          iexists jj + W64 1, _, _, _, _, _
          iframe
          iframe #
          ipureintro
          exact ⟨by word, by word, hss⟩
        | nil =>
          try wp_auto
          wp_apply wp_AddrString as %ks -
          try wp_auto
          wp_apply (wp_map_lookup2 (K := GoString) (V := _root_.Perennial.net.url.URL) go.string _ mref m ks (DFrac.own 1))
            $$ Hm as Hm
          try wp_auto
          cases hlk : m.lookup ks with
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, _root_.decide_false, Option.getD_none]
            try wp_auto
            srv_number
            srv_host
            srv_append nm
          | some v =>
            have hv := hmu ks v hlk
            simp only [Option.isSome_some, _root_.decide_true, Option.getD_some]
            try wp_auto
            by_cases hne : name = []
            · rw [decide_eq_true hne]
              try wp_auto
              srv_number
              srv_own nm
            · rw [decide_eq_false hne]
              have hnm : name = name ∨ ∃ k : w64, name = _root_.Perennial.fmt.decimal (sint.Z k) := Or.inl rfl
              try wp_auto
              srv_own name
      · (try simp only [decide_eq_false Hif2, Bool.false_eq_true, ↓reduceIte]); wp_pures; cleanup_bool_decide
        (try simp only [Bool.false_eq_true, ↓reduceIte])
        (try wp_auto); cleanup_bool_decide
        cases ss with
        | nil =>
          simp only [List.length_nil] at Hspl
          rw [decide_eq_true (show sp.len = W64 0 by word)]
          try wp_auto
          cases e with
          | nil =>
            try wp_auto
            iapply HΦ
            iframe Hap
            ileft
            isplitr
            · ipureintro; rfl
            iexists []
            iframe
            ipureintro; exact hss
          | ok e =>
            iunfold errReadableOrNil at He
            srv_fail
        | cons s0 ss =>
          simp only [List.length_cons] at Hspl
          rw [decide_eq_false (show ¬ sp.len = W64 0 by intro h; have h2 := Hspl.1; rw [h] at h2; word)]
          try wp_auto
          iapply HΦ
          iframe Hap
          ileft
          isplitr
          · ipureintro; rfl
          iexists _
          iframe
          ipureintro; exact hss
    · ihave %hne := errReadable_ne _ $$ He
      cases err with
      | nil => exact absurd rfl hne
      | ok e =>
      try wp_auto
      srv_fail

end proof

end EtcdGrove
end Perennial
