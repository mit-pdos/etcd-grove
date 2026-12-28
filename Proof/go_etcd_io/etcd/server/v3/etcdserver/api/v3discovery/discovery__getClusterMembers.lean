/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery/discovery__getClusterMembers.lean` over `getClusterMembers` (`discovery.go`).
Lean-first (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__getClusterMembers
public import Spec.context.WithTimeoutBackgroundMd
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Ops
public import Perennial.Spec.strings.TrimSpace
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__add
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.getMemberKeyPrefix
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.String
public import Spec.go_etcd_io.etcd.client.v3.WithPrefix
public import Spec.go_etcd_io.etcd.client.v3.kv__Get
public import Spec.go_uber_org.zap.Error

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
theorem discovery.getClusterMembers.wp_proof
    (hWT : context.WithTimeoutBackgroundMd.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (wp_Get : EtcdGrove.kv.Get.spec (GF := GF) (hG := hG))
    (wp_WithPrefix : EtcdGrove.WithPrefix.spec (GF := GF) (hG := hG))
    (wp_Error : EtcdGrove.zap.Error.spec (GF := GF) (hG := hG))
    (wp_pfx : getMemberKeyPrefix.spec (GF := GF) (hG := hG))
    (wp_TrimSpace : _root_.Perennial.strings.TrimSpace.spec (GF := GF) (hG := hG))
    (wp_add : clusterInfo.add.spec (GF := GF) (hG := hG))
    (wp_Warn : EtcdGrove.zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_Info : EtcdGrove.zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_String : EtcdGrove.zap.String.spec (GF := GF) (hG := hG)) :
    discovery.getClusterMembers.spec (GF := GF) (hG := hG) := by
  intro d dc dq t tok id γ dup size σ₀ htok
  unfold discTextOk at htok
  wp_start as ⟨Hlt, Hd, #Hlaw, #Hreads, #Hp0⟩
  iunfold ownDisc at Hd
  icases Hd with ⟨%lg, %cl, %clk, %n0, Hd⟩
  iNamed Hd
  ihave #Hcli' := Hcli
  iunfold discCli at Hcli'
  icases Hcli' with ⟨⟨%api, #HKV, #Hkv⟩, -, -⟩
  ihave #Hkv := isKvW_none api γ dup $$ Hkv
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iunfold discReads at Hreads
  icases Hreads with ⟨-, #Hrd⟩
  imod Hrd $$ %σ₀ Hp0 with #HAU
  iunfold discReadAU at HAU
  icases HAU with ⟨%Q, #HAU, #HQ⟩
  try wp_auto
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply wp_pfx tok (by omega)
  try wp_auto
  wp_apply context.wp_Background
  try wp_auto
  wp_apply (client.wp_WithTimeout_bgMd hWT wp_ErrAny hAs _) $$ []
    as %cctx %cd %cancel ⟨#Hcancel, #Hok, #Hce, -, -, -⟩
  try wp_auto
  wp_apply wp_WithPrefix as %f1 #Hf1
  try wp_auto
  wp_apply wp_slice_literal (l := [f1])
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨Hosl, -⟩
  ipersist Hosl
  try wp_auto
  ihave #Hopts := optsAt_one _ f1 _ $$ [$Hosl $Hf1]
  wp_apply (wp_Get api γ dup cctx cd (memberPfx tok) _ [withPrefixM] iprop(True) Q) $$ [Hlt]
    as %resp %err ⟨Hlt, -, Hout⟩
  · iframe Hlt
    iframe #
    isplitl []
    · iapply optsAt_res $$ Hopts
    isplitl []
    · rw [(memsGet_ok (memberPfx tok) (memberPfx_ne tok)).2.2.1]; iapply sortNamesIf_false
    isplitl []
    · ipureintro; exact ⟨(memsGet_ok (memberPfx tok) (memberPfx_ne tok)).1, (memsGet_ok (memberPfx tok) (memberPfx_ne tok)).2.1⟩
    isplitl []
    · imodintro
      iright
      try iframe HAU
      ipureintro; rw [(memsGet_ok (memberPfx tok) (memberPfx_ne tok)).2.2.2]; rfl
    ipureintro; exact memsGet_size _ (by have := memberPfx_length tok; omega)
  icases Hout with (⟨%Herr, %mr, %σ, #Hm, #Hq, %Hσ⟩ | ⟨%Herr, #Hke⟩)
  · subst Herr
    have hkvs := memsGet_kvs _ (memberPfx_ne tok) _ _ _ Hσ.2.1
    have hr0 : (opGetModel (memberPfx tok) [withPrefixM]).base.rev = W64 0 := congrArg (fun o => o.base.rev) (memsGet_ok (memberPfx tok) (memberPfx_ne tok)).2.2.2
    have hs0 : (opGetModel (memberPfx tok) [withPrefixM]).base.serializable = false :=
      congrArg (fun o => o.base.serializable) (memsGet_ok (memberPfx tok) (memberPfx_ne tok)).2.2.2
    rw [hs0]
    try simp only [Bool.false_eq_true, ↓reduceIte]
    imod HQ $$ %σ Hq with ⟨#Hpast, %Hge⟩
    ihave #Hlaw' := Hlaw
    iunfold discLaw at Hlaw'
    imod Hlaw' $$ %σ Hpast with %Hw
    replace hkvs : mr.kvs = σ.kvs.filter fun v => decide (memberPfx tok <+: v.key) := by
      have h : mr.kvs = (σ.at (σ.readRev (opGetModel (memberPfx tok) [withPrefixM]).base.rev)).kvs.filter
        fun v => decide (memberPfx tok <+: v.key) := hkvs
      rw [hr0] at h
      rw [show σ.readRev (W64 0) = σ.rev by simp [KVState.readRev], KVState.at_rev] at h
      exact h
    have hcσ : σ.rev ≤ σ.rev := Nat.le_refl _
    have hrg : ∀ m, Reg tok σ σ.rev m ↔ m ∈ mr.kvs.map regOf := by
      intro m
      unfold Reg
      rw [hkvs, KVState.at_rev, List.mem_map]
      constructor
      · rintro ⟨v, hv, hp, rfl⟩
        exact ⟨v, List.mem_filter.2 ⟨hv, decide_eq_true hp⟩, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, (List.mem_filter.1 hv).1, of_decide_eq_true (List.mem_filter.1 hv).2, rfl⟩
    iunfold rangeRespMsg at Hm
    icases Hm with ⟨%Hnn, %hd, %sl, %ps, #Hh, #Hhf, #Hks, #Hsl, #Hms, -, -⟩
    iunfold txn.kvsIs at Hms
    icases Hms with ⟨%Hlen, #Hms⟩
    ihave %Hl := ownSlice_len $$ Hsl
    try wp_auto
    obtain ⟨clp, hclp⟩ : ∃ x : Loc, x = «$r0_ptr» := ⟨_, rfl⟩
    subst hclp
    irename «$r0» => Hc0
    iStructNamed Hc0
    irename : ("_" ∷ (True : IProp GF)) => Htr
    iclear Htr
    ihave Hcls : ownCls clp tok [] $$ [clusterToken members]
    · iunfold ownCls
      iexists slice.nil
      iframe
      isplitl []
      · iapply ownSlice_nil
      iapply ownSliceCap_nil
    ihave HI : (∃ (j : w64) (p1 : Loc) (ms : List memberInfo), "i" ∷ i_ptr ↦ j ∗ "kv" ∷ kv_ptr ↦ p1 ∗
        "Hcls" ∷ ownCls clp tok ms ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z sl.len ∧
          Adding tok σ σ.rev [] (mr.kvs.map regOf) (sint.nat j) ms⌝ : IProp GF) $$ [i kv Hcls]
    · iexists W64 0, _, []
      iframe
      ipureintro
      refine ⟨by word, by word, ⟨List.Pairwise.nil, by simp, by simp, by simp, ?_⟩⟩
      intro x hx; exact absurd (show x ∈ List.take 0 _ from hx) (by simp)
    wp_for HI
    by_cases Hif : sint.Z j < sint.Z sl.len
    · (try simp only [decide_eq_true Hif]); wp_pures; cleanup_bool_decide
      (try wp_auto); cleanup_bool_decide
      obtain ⟨hj0, hj1, hA⟩ := Hj
      obtain ⟨p, hp⟩ : ∃ p, ps[sint.nat j]? = some p := ⟨_, List.getElem?_eq_getElem (by rw [Hl.1]; word)⟩
      obtain ⟨v, hv⟩ : ∃ v, mr.kvs[sint.nat j]? = some v :=
        ⟨_, List.getElem?_eq_getElem (by rw [← Hlen, Hl.1]; word)⟩
      ihave #Hkvi := Hms $$ %(sint.nat j) %p %v %hp %hv
      iunfold txn.kvIs at Hkvi
      icases Hkvi with ⟨%kSl, %vSl, #Hkf, #HkS, #Hcr, -, -, #Hvf, #HvS, -, %Hpn⟩
      have hx : (mr.kvs.map regOf)[sint.nat j]? = some (regOf v) := by rw [List.getElem?_map, hv]; rfl
      have hor : Reg tok σ σ.rev (regOf v) ∨ (regOf v).peerURLsMap' = [] :=
        Or.inl ((hrg _).2 (List.mem_of_getElem? hx))
      rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len from ⟨hj0, Hif⟩)]
      wp_apply wp_load_slice_index sl (sint.Z j) ps DFrac.discard p hj0 $$ [Hsl] as -
      · iframe #; ipureintro; exact hp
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
        · have h1 := reg_val_length Hw hcσ hr
          have h2 := congrArg memberInfo.peerURLsMap' (trimReg_reg Hw hcσ hr)
          change strings.trimSpace v.value = v.value at h2
          rw [h2]; exact h1
        · change v.value = [] at hn
          rw [hn, trim_nil]; decide
      have wadd := wp_add clp tok ms ⟨strings.trimSpace v.key, strings.trimSpace v.value, v.createRev⟩ (by omega)
        (by change (strings.trimSpace v.value).length < 2 ^ 63; omega) (hA.room Hw hcσ hx hor)
      dsimp only at wadd
      wp_apply wadd $$ [Hcls] as %aerr Hadd
      · iframe Hcls
      icases Hadd with (⟨%Ha, %ms', Hcls, %Hms'⟩ | ⟨%Ha, #Hsays, Hcls⟩)
      · obtain ⟨rfl, had⟩ := Ha
        have hA' := hA.add Hw hcσ hx hor had Hms'.1 Hms'.2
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
        iexists j + W64 1, _, ms'
        iframe
        ipureintro
        refine ⟨by word, by word, ?_⟩
        rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word]; exact hA'
      · have hA' := hA.skip Hw hcσ hx Ha.2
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
      iunfold hdrFull at Hhf
      icases Hhf with ⟨%Hhn, -, -, #Hhr, -, -⟩
      (try wp_auto)
      wp_apply Hcancel
      try wp_auto
      iapply HΦ
      iframe Hlt
      isplitl [Hret Htmo]
      · iunfold ownDisc
        iexists lg, cl, clk, _
        iframe
        iframe #
      ileft
      isplitr
      · ipureintro; rfl
      iexists σ.rev, ms
      iframe Hcls
      isplitl []
      · iunfold regsAt
        iexists σ
        iframe Hpast
        ipureintro
        refine ⟨Hw, Nat.le_refl _, Hj.2.2.done ?_ fun m hm => Or.inr ((hrg m).1 hm)⟩
        rw [List.length_map, ← Hlen, Hl.1]; word
      ipureintro; exact ⟨Hge, Hσ.2.2.2.1⟩
  · obtain ⟨Hne, Hnull⟩ := Herr
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
    try wp_auto
    wp_apply wp_String as %f1 -
    try wp_auto
    wp_apply wp_Error as %f2 -
    try wp_auto
    wp_apply wp_slice_literal (l := [f1, f2])
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    try wp_auto
    wp_apply wp_Warn lg _ _ $$ []
    · iframe #
    try wp_auto
    wp_apply Hcancel
    try wp_auto
    iapply HΦ
    iframe Hlt
    isplitl [Hret Htmo]
    · iunfold ownDisc
      iexists lg, cl, clk, _
      iframe
      iframe #
    iright
    ipureintro; exact Hne

end proof

end v3discovery
end EtcdGrove
end Perennial
