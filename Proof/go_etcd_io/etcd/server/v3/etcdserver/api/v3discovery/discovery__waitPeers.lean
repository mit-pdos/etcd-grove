/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery/discovery__waitPeers.lean` over `waitPeers` (`discovery.go`).
Lean-first (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__waitPeers
public import Perennial.Spec.strings.TrimSpace
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__add
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.getMemberKeyPrefix
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.String
public import Spec.go_etcd_io.etcd.client.v3.WithPrefix
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.WatchElem
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__Len
public import Spec.go_etcd_io.etcd.client.v3.WithRev
public import Spec.go_uber_org.zap.Int

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery
  go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Assumptions]

set_option maxHeartbeats 1600000 in
theorem discovery.waitPeers.wp_proof
    (wp_WithPrefix : EtcdGrove.WithPrefix.spec (GF := GF) (hG := hG))
    (wp_WithRev : EtcdGrove.WithRev.spec (GF := GF) (hG := hG))
    (wp_pfx : getMemberKeyPrefix.spec (GF := GF) (hG := hG))
    (wp_Len : clusterInfo.Len.spec (GF := GF) (hG := hG))
    (wp_Int : EtcdGrove.zap.Int'.spec (GF := GF) (hG := hG))
    (wp_TrimSpace : _root_.Perennial.strings.TrimSpace.spec (GF := GF) (hG := hG))
    (wp_add : clusterInfo.add.spec (GF := GF) (hG := hG))
    (wp_Warn : EtcdGrove.zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_Info : EtcdGrove.zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_String : EtcdGrove.zap.String.spec (GF := GF) (hG := hG)) :
    discovery.waitPeers.spec (GF := GF) (hG := hG) := by
  intro d dc dq t tok id γ dup size cls n rev c ms₀ htok hrev0 hrevc
  unfold discTextOk at htok
  wp_start as ⟨Hd, #Hlaw, #Hreads, Hcls, #Hregs⟩
  iunfold ownDisc at Hd
  icases Hd with ⟨%lg, %cl, %clk, %n0, Hd⟩
  iNamed Hd
  ihave #Hcli' := Hcli
  iunfold discCli at Hcli'
  icases Hcli' with ⟨-, ⟨%w, #HW, #Hw⟩, -⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iunfold discReads at Hreads
  icases Hreads with ⟨⟨%σ00, #Hp00⟩, #Hrd⟩
  imod Hrd $$ %σ00 Hp00 with #HAU
  iunfold discReadAU at HAU
  icases HAU with ⟨%Q, #HAU, #HQ⟩
  -- the revision after `rev` does not overflow
  ihave %Hreg : ⌜∃ σ, DiscLaw tok size σ ∧ c ≤ σ.rev⌝ $$ []
  · iunfold regsAt at Hregs
    icases Hregs with ⟨%σ, -, %h⟩
    ipureintro; exact ⟨σ, h.1, h.2.1⟩
  obtain ⟨σr, Hwr, hcrr⟩ := Hreg
  have hrb := (log_facts Hwr.log).2.2
  try wp_auto
  wp_apply wp_pfx tok (by omega)
  try wp_auto
  wp_apply context.wp_Background
  try wp_auto
  wp_apply wp_WithPrefix as %f1 #Hf1
  try wp_auto
  wp_apply wp_WithRev (rev + W64 1) as %f2 #Hf2
  try wp_auto
  wp_apply wp_slice_literal (l := [f1, f2])
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨Hosl, -⟩
  ipersist Hosl
  try wp_auto
  ihave #Hopts := optsAt_two _ f1 f2 _ _ $$ [$Hosl $Hf1 $Hf2]
  imod bgWatcher_of_kvWatcherW _ γ $$ Hw with #Hw
  iunfold bgWatcher at Hw
  ihave #HWW := Hw $$ %(memberPfx tok) %_ %([withPrefixM, withRevM (rev + W64 1)]) %(rev + W64 1) %Q
  have hwok := memsWatch_ok (memberPfx tok) (memberPfx_ne tok) (rev + W64 1)
  wp_apply HWW $$ [] as %wch %γw ⟨#Hsp, Hcons, #Hcur⟩
  · iframe #
    ipureintro
    exact ⟨hwok.1, hwok.2, by word, memsWatch_size _ _ (by have := memberPfx_length tok; omega)⟩
  try wp_auto
  try wp_auto
  wp_apply wp_Int _ _ as %l1 -
  try wp_auto
  wp_apply wp_Len cls tok ms₀ $$ [Hcls] as ⟨Hcls, %Hlen0⟩
  · iframe Hcls
  try wp_auto
  wp_apply wp_Int _ _ as %l2 -
  try wp_auto
  wp_apply wp_slice_literal (l := [l1, l2])
  isplitr
  · ipureintro; rfl
  iintro %lsl -
  try wp_auto
  wp_apply wp_Info lg _ _ $$ []
  · iframe #
  try wp_auto
  rw [show rev + W64 1 - W64 1 = rev by word]
  ihave HI : (∃ (rs : List go_etcd_io.etcd.client.v3.WatchResponse) (wv : go_etcd_io.etcd.client.v3.WatchResponse)
      (cw : w64) (c1 : Nat) (ms1 : List memberInfo),
      "Hcons" ∷ spscConsumer γw.spsc rs ∗ "wresp" ∷ wresp_ptr ↦ wv ∗ "#Hcw" ∷ monoListIdxOwn γw.cur rs.length cw ∗
      "Hcls" ∷ ownCls cls tok ms1 ∗ "#Hregs1" ∷ regsAt γ tok size c1 ms1 ∗
      "%Hc1" ∷ ⌜c ≤ c1 ∧ sint.nat cw ≤ c1⌝ : IProp GF) $$ [Hcons wresp Hcls]
  · iexists [], _, rev, c, ms₀
    iframe
    iframe #
    ipureintro; exact ⟨Nat.le_refl _, by word⟩
  wp_for HI
  wp_apply wp_spsc_receive γw.spsc wch _ _ rs $$ [Hcons] as %v %ok Hv
  · iframe Hcons
    iframe #
  cases ok
  · -- the channel closed
    simp only [Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    wp_for_post
    try wp_auto
    wp_apply wp_Int _ _ as %l1 -
    try wp_auto
    wp_apply wp_Len cls tok ms1 $$ [Hcls] as ⟨Hcls, %Hlen0⟩
    · iframe Hcls
    try wp_auto
    wp_apply wp_Int _ _ as %l2 -
    try wp_auto
    wp_apply wp_slice_literal (l := [l1, l2])
    isplitr
    · ipureintro; rfl
    iintro %lsl -
    try wp_auto
    wp_apply wp_Info lg _ _ $$ []
    · iframe #
    try wp_auto
    iapply HΦ
    isplitl [Hret Htmo]
    · iunfold ownDisc
      iexists lg, cl, clk, _
      iframe
      iframe #
    iexists c1, ms1
    iframe Hcls
    iframe Hregs1
    ipureintro; exact Hc1.1
  simp only [↓reduceIte]
  icases Hv with ⟨He, Hcons⟩
  imod discWatch_elem γ tok size ms1 (rev + W64 1) γw _ rs.length c1 σ00.rev cw Hc1.2 v Q $$ [He]
    with ⟨%r, %cw', %evs, %σ, %c2, #Hr, #Hcw', #Hes, #Hp, %Hx⟩
  · iframe He
    iframe #
  obtain ⟨Hw, hc12, hcr, hcwc, hold, hevs, hcov⟩ := Hx
  icases respAt_elim $$ Hr with ⟨#Hevs, -, -⟩
  icases eventsAt_elim $$ Hevs with ⟨%ls, #Hls, %Hlen, #Hea⟩
  iunfold eventsIs at Hes
  icases Hes with ⟨%Hel, #Hes⟩
  ihave %Hl := ownSlice_len $$ Hls
  ihave %Hr1 : ⌜∃ σ1, IsRegs tok σ1 c1 ms1⌝ $$ []
  · iunfold regsAt at Hregs1
    icases Hregs1 with ⟨%σ1, -, %h⟩
    ipureintro; exact ⟨σ1, h.2.2⟩
  obtain ⟨σ1, Hir1⟩ := Hr1
  try wp_auto
  ihave HJ : (∃ (j : w64) (e0 : Loc) (ms : List memberInfo),
      "i" ∷ i_ptr ↦ j ∗ "ev" ∷ ev_ptr ↦ e0 ∗ "Hcls" ∷ ownCls cls tok ms ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z v.Events'.len ∧
        Adding tok σ c2 ms1 (evs.map fun ev => regOf ev.kv) (sint.nat j) ms⌝ : IProp GF) $$ [i ev Hcls]
  · iexists W64 0, _, ms1
    iframe
    ipureintro
    refine ⟨by word, by word, ⟨Hir1.1, Hir1.2.1, hold, fun m hm => hm, ?_⟩⟩
    intro x hx; exact absurd (show x ∈ List.take 0 _ from hx) (by simp)
  wp_for HJ
  by_cases Hif : sint.Z j < sint.Z v.Events'.len
  · (try simp only [decide_eq_true Hif]); wp_pures; cleanup_bool_decide
    (try wp_auto); cleanup_bool_decide
    obtain ⟨hj0, hj1, hA⟩ := Hj
    obtain ⟨l, hl⟩ : ∃ l, ls[sint.nat j]? = some l := ⟨_, List.getElem?_eq_getElem (by rw [Hl.1]; word)⟩
    obtain ⟨e, he⟩ : ∃ e, r.events[sint.nat j]? = some e :=
      ⟨_, List.getElem?_eq_getElem (by rw [← Hlen, Hl.1]; word)⟩
    obtain ⟨evm, hev⟩ : ∃ evm, evs[sint.nat j]? = some evm :=
      ⟨_, List.getElem?_eq_getElem (by rw [← Hel, ← Hlen, Hl.1]; word)⟩
    rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z v.Events'.len from ⟨hj0, Hif⟩)]
    wp_apply wp_load_slice_index v.Events' (sint.Z j) ls DFrac.discard l hj0 $$ [Hls] as -
    · iframe #; ipureintro; exact hl
    ihave #Hea' := Hea $$ %(sint.nat j) %l %e %hl %he
    ihave #Hei := Hes $$ %(sint.nat j) %e %evm %he %hev
    iunfold eventIs at Hei
    icases Hei with ⟨-, #Hkv⟩
    have hx : (evs.map fun ev => regOf ev.kv)[sint.nat j]? = some (regOf evm.kv) := by rw [List.getElem?_map, hev]; rfl
    have hor : Reg tok σ c2 (regOf evm.kv) ∨ (regOf evm.kv).peerURLsMap' = [] := hevs evm (List.mem_of_getElem? hev)
    generalize evm.kv = v at hx hor ⊢
    icases eventAt_elim $$ Hea' with ⟨%keySl, #Hty, #Hkvf, -, -, -⟩
    icases kvValAt_elim $$ Hkv with ⟨%kSl, %vSl, #Hkf, #HkS, #Hcr, -, -, #Hvf, #HvS, -⟩
    try wp_auto
    wp_apply wp_bytes_to_string kSl v.key DFrac.discard $$ [HkS] as -
    · iframe #
    try wp_auto
    wp_apply wp_TrimSpace
    try wp_auto
    wp_apply wp_bytes_to_string vSl v.value DFrac.discard $$ [HvS] as -
    · iframe #
    try wp_auto
    wp_apply wp_TrimSpace
    try wp_auto
    have hvl : (strings.trimSpace v.value).length ≤ 2 ^ 27 := by
      rcases hor with hr | hn
      · have h1 := reg_val_length Hw hcr hr
        have h2 := congrArg memberInfo.peerURLsMap' (trimReg_reg Hw hcr hr)
        change strings.trimSpace v.value = v.value at h2
        rw [h2]; exact h1
      · change v.value = [] at hn
        rw [hn, trim_nil]; decide
    have wadd := wp_add cls tok ms ⟨strings.trimSpace v.key, strings.trimSpace v.value, v.createRev⟩ (by omega)
      (by change (strings.trimSpace v.value).length < 2 ^ 63; omega) (hA.room Hw hcr hx hor)
    dsimp only at wadd
    wp_apply wadd $$ [Hcls] as %aerr Hadd
    · iframe Hcls
    icases Hadd with (⟨%Ha, %ms2, Hcls, %Hms2⟩ | ⟨%Ha, #Hsays, Hcls⟩)
    · obtain ⟨rfl, had⟩ := Ha
      have hA' := hA.add Hw hcr hx hor had Hms2.1 Hms2.2
      try wp_auto
      try wp_auto
      wp_apply wp_String as %g1 -
      try wp_auto
      wp_apply wp_String as %g2 -
      try wp_auto
      wp_apply wp_slice_literal (l := [g1, g2])
      isplitr
      · ipureintro; rfl
      iintro %gsl -
      try wp_auto
      wp_apply wp_Info lg _ _ $$ []
      · iframe #
      try wp_auto
      wp_for_post
      iframe
      iexists j + W64 1, _, ms2
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word]; exact hA'
    · have hA' := hA.skip Hw hcr hx Ha.2
      iunfold errSays at Hsays
      icases Hsays with ⟨%ae, %amsg, %hae, #Hmsg⟩
      subst hae
      try wp_auto
      wp_apply Hmsg
      try wp_auto
      wp_apply wp_String as %g1 -
      try wp_auto
      wp_apply wp_String as %g2 -
      try wp_auto
      wp_apply wp_slice_literal (l := [g1, g2])
      isplitr
      · ipureintro; rfl
      iintro %gsl -
      try wp_auto
      wp_apply wp_Warn lg _ _ $$ []
      · iframe #
      try wp_auto
      wp_for_post
      iframe
      iexists j + W64 1, _, ms
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word]; exact hA'
  · (try simp only [decide_eq_false Hif, Bool.false_eq_true, ↓reduceIte]); wp_pures; cleanup_bool_decide
    (try simp only [Bool.false_eq_true, ↓reduceIte])
    (try wp_auto); cleanup_bool_decide
    have Hir2 : IsRegs tok σ c2 ms := Hj.2.2.done (by rw [List.length_map, ← Hel, ← Hlen, Hl.1]; word) hcov
    iclear Hregs1
    ihave #Hregs1 : regsAt γ tok size c2 ms $$ []
    · iunfold regsAt
      iexists σ
      iframe Hp
      ipureintro; exact ⟨Hw, hcr, Hir2⟩
    replace Hc1 : c ≤ c2 ∧ sint.nat cw' ≤ c2 := ⟨by omega, hcwc⟩
    wp_apply wp_Len cls tok ms $$ [Hcls] as ⟨Hcls, %Hlm⟩
    · iframe Hcls
    try wp_auto
    wp_if_destruct
    · try wp_auto
      wp_for_post
      try wp_auto
      wp_apply wp_Int _ _ as %l1 -
      try wp_auto
      wp_apply wp_Len cls tok ms $$ [Hcls] as ⟨Hcls, %Hlen0⟩
      · iframe Hcls
      try wp_auto
      wp_apply wp_Int _ _ as %l2 -
      try wp_auto
      wp_apply wp_slice_literal (l := [l1, l2])
      isplitr
      · ipureintro; rfl
      iintro %lsl -
      try wp_auto
      wp_apply wp_Info lg _ _ $$ []
      · iframe #
      try wp_auto
      iapply HΦ
      isplitl [Hret Htmo]
      · iunfold ownDisc
        iexists lg, cl, clk, _
        iframe
        iframe #
      iexists c2, ms
      iframe Hcls
      iframe Hregs1
      ipureintro; exact Hc1.1
    try wp_auto
    wp_for_post
    iframe
    iexists rs ++ [v], _, cw', c2, ms
    iframe
    rw [List.length_append]
    iframe Hcw' Hregs1
    ipureintro; exact Hc1

end proof

end v3discovery
end EtcdGrove
end Perennial
