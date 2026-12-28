/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery/discovery__getClusterSize.lean` over `getClusterSize` (`discovery.go`).
Lean-first (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__getClusterSize
public import Spec.context.WithTimeoutBackgroundMd
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Ops
public import Spec.go_etcd_io.etcd.client.v3.kv__Get
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error
public import Perennial.Spec.strconv.ParseInt
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.getClusterSizeKey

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

theorem discovery.getClusterSize.wp_proof
    (hWT : context.WithTimeoutBackgroundMd.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (wp_Get : EtcdGrove.kv.Get.spec (GF := GF) (hG := hG))
    (wp_ParseInt : _root_.Perennial.strconv.ParseInt.spec (GF := GF) (hG := hG))
    (wp_Warn : EtcdGrove.zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_String : EtcdGrove.zap.String.spec (GF := GF) (hG := hG))
    (wp_Error : EtcdGrove.zap.Error.spec (GF := GF) (hG := hG))
    (wp_key : getClusterSizeKey.spec (GF := GF) (hG := hG)) :
    discovery.getClusterSize.spec (GF := GF) (hG := hG) := by
  intro d dc dq t tok id γ dup size htok
  unfold discTextOk at htok
  wp_start as ⟨Hlt, Hd, #Hlaw, #Hreads⟩
  iunfold ownDisc at Hd
  icases Hd with ⟨%lg, %cl, %clk, %n0, Hd⟩
  iNamed Hd
  ihave #Hcli' := Hcli
  iunfold discCli at Hcli'
  icases Hcli' with ⟨⟨%api, #HKV, #Hkv⟩, -, -⟩
  ihave #Hkv := isKvW_none api γ dup $$ Hkv
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hinit := discInit_of_isPkgInit $$ Hpkg
  ihave ⟨%xn, #Hxn, #Hxnok⟩ := discErr_ok (X := ErrSizeNotFound) (m := go!"discovery: size key not found")
    (by simp [discErrMsgs]) $$ Hinit
  iunfold discReads at Hreads
  icases Hreads with ⟨⟨%σ0, #Hp0⟩, #Hrd⟩
  imod Hrd $$ %σ0 Hp0 with #HAU
  iunfold discReadAU at HAU
  icases HAU with ⟨%Q, #HAU, #HQ⟩
  try wp_auto
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply wp_key tok (by omega)
  try wp_auto
  wp_apply context.wp_Background
  try wp_auto
  wp_apply (client.wp_WithTimeout_bgMd hWT wp_ErrAny hAs _) $$ []
    as %cctx %cd %cancel ⟨#Hcancel, #Hok, #Hce, -, -, -⟩
  try wp_auto
  wp_apply (wp_Get api γ dup cctx cd (sizeKey tok) slice.nil [] iprop(True) Q) $$ [Hlt]
    as %resp %err ⟨Hlt, -, Hout⟩
  · iframe Hlt
    iframe #
    isplitl []
    · iapply optsAt_res; iapply optsAt_nil
    isplitl []
    · rw [(sizeGet_ok (sizeKey tok)).2.2.2]; iapply sortNamesIf_false
    isplitl []
    · ipureintro; exact ⟨(sizeGet_ok (sizeKey tok)).1, (sizeGet_ok (sizeKey tok)).2.1⟩
    isplitl []
    · imodintro
      iright
      try iframe HAU
      ipureintro; rw [(sizeGet_ok (sizeKey tok)).2.2.1]; rfl
    ipureintro; exact sizeGet_size _ (by have := sizeKey_length tok; omega)
  icases Hout with (⟨%Herr, %mr, %σ, #Hm, #Hq, %Hσ⟩ | ⟨%Herr, #Hke⟩)
  · subst Herr
    rw [(sizeGet_ok (sizeKey tok)).2.2.1] at Hσ
    try rw [(sizeGet_ok (sizeKey tok)).2.2.1]
    try simp only [Bool.false_eq_true, ↓reduceIte]
    imod HQ $$ %σ Hq with ⟨#Hpast, -⟩
    iunfold discLaw at Hlaw
    imod Hlaw $$ %σ Hpast with %Hw
    have hkvs := (srvRangeOk_getKey _ _ _ _ Hσ.2.1).1
    rw [show σ.readRev (W64 0) = σ.rev by simp [KVState.readRev], KVState.at_rev] at hkvs
    iunfold rangeRespMsg at Hm
    icases Hm with ⟨%Hnn, %hd, %sl, %ps, -, -, #Hks, #Hsl, #Hms, -, -⟩
    iunfold txn.kvsIs at Hms
    icases Hms with ⟨%Hlen, #Hms⟩
    ihave %Hl := ownSlice_len $$ Hsl
    try wp_auto
    wp_if_destruct
    · -- no size key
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
      iframe Hxnok
      iapply discErr_readable (X := ErrSizeNotFound) (m := go!"discovery: size key not found") (by simp [discErrMsgs]) _ $$ Hinit Hxn
    · obtain ⟨v, rest, hv⟩ : ∃ v rest, mr.kvs = v :: rest := by
        cases h : mr.kvs with
        | nil => exfalso; rw [h] at Hlen; have := Hl.1; simp at Hlen; subst Hlen; simp at this; apply Hif; word
        | cons v rest => exact ⟨v, rest, rfl⟩
      obtain ⟨p, prest, hp⟩ : ∃ p rest, ps = p :: rest := by
        cases h : ps with
        | nil => rw [h, hv] at Hlen; simp at Hlen
        | cons p rest => exact ⟨p, rest, rfl⟩
      have hvm : v ∈ σ.kvs ∧ v.key = sizeKey tok := by
        have hm : v ∈ mr.kvs := by rw [hv]; simp
        rw [hkvs] at hm
        exact ⟨(List.mem_filter.1 hm).1, of_decide_eq_true (List.mem_filter.1 hm).2⟩
      have hval := Hw.size.2.2 v hvm.1 hvm.2
      ihave #Hkvi := Hms $$ %0 %p %v %(by rw [hp]; rfl) %(by rw [hv]; rfl)
      iunfold txn.kvIs at Hkvi
      icases Hkvi with ⟨%kSl, %vSl, -, -, -, -, -, #Hvf, #HvS, -, -⟩
      have hlt : 0 < sint.Z sl.len := by have := Hl.1; rw [hp] at this; simp at this; word
      try wp_auto
      try rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len from ⟨by decide, hlt⟩)]
      wp_apply wp_load_slice_index sl (sint.Z (W64 0)) ps DFrac.discard p (by decide) $$ [Hsl] as -
      · iframe #; ipureintro; rw [hp]; rfl
      try wp_auto
      wp_apply wp_bytes_to_string vSl v.value DFrac.discard $$ [HvS] as -
      · iframe #
      try wp_auto
      wp_apply wp_ParseInt v.value (W64 10) (W64 0) (by decide) (by decide) (by decide) (by decide) as %x %perr Hpi
      have hP : internal.strconv.parseInt v.value (sint.nat (W64 10)) (sint.nat (W64 0)) = .ok (sint.Z size) := by
        rw [hval]; exact internal.strconv.parseInt_fmtInt10_0 size
      ihave %Hpi : ⌜x = W64 (sint.Z size) ∧ perr = interface.nil⌝ $$ [Hpi]
      · rw [show internal.strconv.parseInt v.value 10 0 = .ok (sint.Z size) from hP]
        iexact Hpi
      obtain ⟨hx, rfl⟩ := Hpi
      have hx : x = size := by rw [hx]; word
      subst hx
      try wp_auto
      rw [show decide (sint.Z x ≤ sint.Z (W64 0)) = false from _root_.decide_eq_false (by have := Hw.size.1; word)]
      try simp only [Bool.false_eq_true, ↓reduceIte]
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
      ileft
      ipureintro; exact ⟨rfl, rfl⟩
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
    isplitr
    · iapply kvErr_errReadable _ Hne $$ Hke
    iunfold kvErr at Hke
    icases Hke with ⟨-, #H, -⟩
    iexact H

end proof

end v3discovery
end EtcdGrove
end Perennial
