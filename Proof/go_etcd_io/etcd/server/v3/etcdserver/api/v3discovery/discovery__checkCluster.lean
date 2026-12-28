/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery/discovery__checkCluster.lean` over `checkCluster` (`discovery.go`).
Lean-first (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__checkCluster
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__getClusterSize
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__getClusterMembers
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__logAndBackoffForRetry
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.getMemberKey
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Spec.errors.IsStatusErr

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
theorem discovery.checkCluster.wp_proof
    (wp_size : discovery.getClusterSize.spec (GF := GF) (hG := hG))
    (wp_members : discovery.getClusterMembers.spec (GF := GF) (hG := hG))
    (wp_backoff : discovery.logAndBackoffForRetry.spec (GF := GF) (hG := hG))
    (wp_key : getMemberKey.spec (GF := GF) (hG := hG))
    (wp_idString : EtcdGrove.types.ID.String.spec (GF := GF) (hG := hG))
    (wp_Is : EtcdGrove.errors.IsStatusErr.spec (GF := GF) (hG := hG)) :
    discovery.checkCluster.spec (GF := GF) (hG := hG) := by
  intro d dc dq t tok id γ dup size σ₀ htok
  unfold discTextOk at htok
  iloeb as IH
  wp_start as ⟨Hlt, Hd, #Hlaw, #Hreads, #Hp0⟩
  ihave #Hinit := discInit_of_isPkgInit $$ Hpkg
  ihave #Hnr : globalAddr nRetries ↦□ W64 4294967295 $$ []
  · iunfold discInit at Hinit
    icases Hinit with ⟨-, #H, -⟩; iexact H
  ihave ⟨%xtm, #Hxtm, #Hxtmok⟩ := discErr_ok (X := ErrTooManyRetries) (m := go!"discovery: too many retries")
    (by simp [discErrMsgs]) $$ Hinit
  ihave #Pty : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave ⟨%xsn, #Hxsn, #Hxsnok, #Hsnd⟩ := discErr_val (X := ErrSizeNotFound) (m := go!"discovery: size key not found")
    (by simp [discErrMsgs]) $$ Hinit
  ihave ⟨%xbs, #Hxbs, #Hxbsok, #Hbsd⟩ := discErr_val (X := ErrBadSizeKey) (m := go!"discovery: size key is bad")
    (by simp [discErrMsgs]) $$ Hinit
  ihave ⟨%xfc, #Hxfc, #Hxfcok⟩ := discErr_ok (X := ErrFullCluster) (m := go!"discovery: cluster is full")
    (by simp [discErrMsgs]) $$ Hinit
  ihave #Hdsn := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hxsnok
  ihave #Hdbs := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hxbsok
  try wp_auto
  wp_apply wp_size d dc dq t tok id γ dup size htok $$ [Hlt Hd] as %n %err ⟨Hlt, Hd, Hs⟩
  · iframe Hlt Hd
    iframe #
  icases Hs with (%Hs | ⟨#Hrd, #Heok⟩)
  case' _ => skip
  rotate_left
  · -- the size was not read
    ihave %Hne := errReadable_ne _ $$ Hrd
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
    try wp_auto
    ihave ⟨%mE, %vf, #HmE, #Hvfc, %Hvf⟩ := err_desc _ $$ Hinit Heok
    wp_apply (wp_Is _ _ (some (mE, go!"discovery: size key not found"))
      (Or.inr (Or.inl ⟨_, rfl, _root_.Perennial.errors.newVar_isPointerError xsn⟩))) $$ [] as %b1 ⟨%Hb, -⟩
    · iframe #
      iapply go_etcd_io.etcd.cache.v3.isDescs_some $$ HmE Hsnd
    have Hb1 := fun h => (Hb h).1
    clear Hb
    cases b1
    case true =>
      try wp_auto
      iapply HΦ
      iframe Hlt Hd
      iright
      iunfold checkErr
      iright
      iapply (is_notFull (X := ErrSizeNotFound) (msg := go!"discovery: size key not found") (by simp [discErrMsgs]) (by decide) _ _ vf mE
        ((Hb1 rfl) _ _ rfl) Hvf) $$ Hinit Hrd Heok HmE Hvfc Hxsn
    try wp_auto
    wp_apply (wp_Is _ _ (some (mE, go!"discovery: size key is bad"))
      (Or.inr (Or.inl ⟨_, rfl, _root_.Perennial.errors.newVar_isPointerError xbs⟩))) $$ [] as %b2 ⟨%Hb, -⟩
    · iframe #
      iapply go_etcd_io.etcd.cache.v3.isDescs_some $$ HmE Hbsd
    have Hb2 := fun h => (Hb h).1
    clear Hb
    cases b2
    case true =>
      try wp_auto
      iapply HΦ
      iframe Hlt Hd
      iright
      iunfold checkErr
      iright
      iapply (is_notFull (X := ErrBadSizeKey) (msg := go!"discovery: size key is bad") (by simp [discErrMsgs]) (by decide) _ _ vf mE
        ((Hb2 rfl) _ _ rfl) Hvf) $$ Hinit Hrd Heok HmE Hvfc Hxbs
    try wp_auto
    wp_method_call
    wp_call
    iunfold ownDisc at Hd
    icases Hd with ⟨%lg, %cl, %clk, %n1, Hd⟩
    iNamed Hd
    try wp_auto
    wp_if_destruct
    · try wp_auto
      wp_apply wp_backoff d dc dq t tok id γ dup _ $$ [Hret Htmo] as Hd
      · iunfold ownDisc
        iexists lg, cl, clk, _
        iframe
        iframe #
      try wp_auto
      wp_method_call
      wp_apply IH $$ [Hlt Hd] as %cls1 %n1' %rev1 %err1 ⟨Hlt, Hd, Hpost⟩
      · iframe Hlt Hd
        iframe #
      try wp_auto
      iapply HΦ
      iframe Hlt Hd
      iexact Hpost
    · try wp_auto
      iapply HΦ
      iframe Hlt
      isplitl [Hret Htmo]
      · iunfold ownDisc
        iexists lg, cl, clk, _
        iframe
        iframe #
      iright
      iunfold checkErr
      iright
      iapply (discErr_notFull (X := ErrTooManyRetries) (m := go!"discovery: too many retries") (by simp [discErrMsgs])
        (by decide) _) $$ Hinit Hxtm
  obtain ⟨rfl, rfl⟩ := Hs
  try wp_auto
  wp_apply wp_members d dc dq t tok id γ dup n σ₀ htok $$ [Hlt Hd] as %cls %rev %err ⟨Hlt, Hd, Hm⟩
  · iframe Hlt Hd
    iframe #
  icases Hm with (⟨%Herr, %c, %ms, Hcls, #Hregs, %Hc⟩ | %Hne)
  rotate_left
  · cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
    try wp_auto
    wp_method_call
    wp_call
    iunfold ownDisc at Hd
    icases Hd with ⟨%lg, %cl, %clk, %n1, Hd⟩
    iNamed Hd
    try wp_auto
    wp_if_destruct
    · try wp_auto
      wp_apply wp_backoff d dc dq t tok id γ dup _ $$ [Hret Htmo] as Hd
      · iunfold ownDisc
        iexists lg, cl, clk, _
        iframe
        iframe #
      try wp_auto
      wp_method_call
      wp_apply IH $$ [Hlt Hd] as %cls1 %n1' %rev1 %err1 ⟨Hlt, Hd, Hpost⟩
      · iframe Hlt Hd
        iframe #
      try wp_auto
      iapply HΦ
      iframe Hlt Hd
      iexact Hpost
    · try wp_auto
      iapply HΦ
      iframe Hlt
      isplitl [Hret Htmo]
      · iunfold ownDisc
        iexists lg, cl, clk, _
        iframe
        iframe #
      iright
      iunfold checkErr
      iright
      iapply (discErr_notFull (X := ErrTooManyRetries) (m := go!"discovery: too many retries") (by simp [discErrMsgs])
        (by decide) _) $$ Hinit Hxtm
  subst Herr
  iunfold ownDisc at Hd
  icases Hd with ⟨%lg, %cl, %clk, %n0, Hd⟩
  iNamed Hd
  try wp_auto
  wp_apply wp_idString id as %ids %hids
  subst hids
  try wp_auto
  wp_apply wp_key tok (types.idStr id) (by have := types.idStr_length id; omega)
  try wp_auto
  ihave %Hreg : ⌜∃ σ, DiscLaw tok n σ ∧ c ≤ σ.rev ∧ IsRegs tok σ c ms⌝ $$ []
  · iunfold regsAt at Hregs
    icases Hregs with ⟨%σ, -, %h⟩
    ipureintro; exact ⟨σ, h⟩
  obtain ⟨σ, Hw, hcσ, Hir⟩ := Hreg
  have hsz := Hw.size
  iunfold ownCls at Hcls
  icases Hcls with ⟨%sl, Hctok, Hms, Hsl, Hcap⟩
  ihave %Hl := ownSlice_len $$ Hsl
  try wp_auto
  try unfold slice.forRange
  try wp_auto
  ihave HI : (∃ (k : Nat) (mv : memberInfo), "i" ∷ i_ptr ↦ W64 (k : Int) ∗ "idx" ∷ idx_ptr ↦ W64 (k : Int) ∗
      "m" ∷ m_ptr ↦ mv ∗
      "%Hn" ∷ ⌜k ≤ ms.length ∧ memberKey tok (types.idStr id) ∉ (ms.take k).map (·.peerRegKey') ∧
        (0 < k → (k : Int) ≤ sint.Z n - 1)⌝ : IProp GF) $$ [i idx m]
  · iexists 0, _
    iframe
    ipureintro; simp
  wp_for HI
  by_cases hn : k < ms.length
  · have hc : sint.Z (W64 (k : Int)) < sint.Z sl.len := by have := Hl.1; have := Hl.2; word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by have := Hl.1; have := Hl.2; word
    have hsn : (sint.Z (W64 (k : Int))).toNat = k := by have := Hl.1; have := Hl.2; word
    simp only [decide_eq_true hc, ↓reduceIte]
    try wp_auto
    try simp only [h0, hc, _root_.and_self, ↓reduceIte]
    obtain ⟨e, he⟩ : ∃ e, ms[k]? = some e := ⟨_, List.getElem?_eq_getElem hn⟩
    have ht : ms.take (k + 1) = ms.take k ++ [e] := by rw [List.take_add_one, he]; rfl
    wp_apply (wp_load_slice_index (t := memberInfo.ty) sl (sint.Z (W64 (k : Int))) ms (DFrac.own 1) e h0) $$ [Hsl] as Hsl
    · iframe; ipureintro; rw [hsn]; exact he
    try wp_auto
    by_cases hk : e.peerRegKey' = memberKey tok (types.idStr id)
    · simp only [hk, _root_.decide_true, ↓reduceIte]
      try wp_auto
      wp_for_post
      iapply HΦ
      iframe Hlt
      isplitl [Htmo Hret]
      · iunfold ownDisc
        iexists lg, cl, clk, _
        iframe
        iframe #
      ileft
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      iexists c, ms
      iframe Hregs
      isplitl [Hctok Hms Hsl Hcap]
      · iunfold ownCls
        iexists sl
        iframe
      ipureintro
      refine ⟨Hc.1, Hc.2, fun m hm hmk => ?_⟩
      have hme : m = e := ((Hir.2.2 m).1 hm).key_inj ((Hir.2.2 e).1 (List.mem_of_getElem? he)) (by rw [hmk, hk])
      subst hme
      have hlt : k < sint.nat n := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; word
        · have := Hn.2.2 h; word
      exact List.mem_of_getElem? (i := k) (by rw [List.getElem?_take_of_lt hlt]; exact he)
    · simp only [hk, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
      try wp_auto
      wp_if_destruct
      · -- the cluster is full
        try wp_auto
        wp_for_post
        iapply HΦ
        iframe Hlt
        isplitl [Htmo Hret]
        · iunfold ownDisc
          iexists lg, cl, clk, _
          iframe
          iframe #
        iright
        iunfold checkErr
        ileft
        iframe Hxfc
        isplitl []
        · ipureintro; exact ⟨by simp, rfl⟩
        iexists c, ms
        iframe Hregs
        isplitl [Hctok Hms Hsl Hcap]
        · iunfold ownCls
          iexists sl
          iframe
        ipureintro
        refine ⟨Hc.1, ?_⟩
        have := Hl.1; have := Hl.2; have := hsz.1; have := hsz.2.1
        word
      try wp_auto
      wp_for_post
      iframe
      iexists k + 1, _
      rw [show W64 (((k + 1 : Nat) : Int)) = W64 (k : Int) + W64 1 by word]
      iframe
      ipureintro
      refine ⟨by omega, ?_, fun _ => ?_⟩
      · rw [ht, List.map_append, List.mem_append]
        simp only [List.map_cons, List.map_nil, List.mem_singleton]
        exact fun h => h.elim Hn.2.1 fun h => hk h.symm
      · have := Hl.1; have := Hl.2; word
  · have hc : ¬ sint.Z (W64 (k : Int)) < sint.Z sl.len := by have := Hl.1; have := Hl.2; word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    rw [List.take_of_length_le (by omega)] at Hn
    iapply HΦ
    iframe Hlt
    isplitl [Htmo Hret]
    · iunfold ownDisc
      iexists lg, cl, clk, _
      iframe
      iframe #
    ileft
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    iexists c, ms
    iframe Hregs
    isplitl [Hctok Hms Hsl Hcap]
    · iunfold ownCls
      iexists sl
      iframe
    ipureintro
    exact ⟨Hc.1, Hc.2, fun m hm hmk => absurd (hmk ▸ List.mem_map_of_mem hm) Hn.2.1⟩

end proof

end v3discovery
end EtcdGrove
end Perennial
