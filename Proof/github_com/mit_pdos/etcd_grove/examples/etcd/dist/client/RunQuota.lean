/-
Lean-first (no Rocq counterpart).

# `RunQuota` of `examples/etcd/dist/client/quota.go` (#102 item 16)
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunQuota
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.quotaPut
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.quotaAlarms
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.quotaRead
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.quotaFree
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.quotaRefused
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QuotaCalls
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QuotaNew
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthLeaseRunLemmas
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Spec.context.WithTimeoutBackground
public import Spec.context.ErrAny
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchClientDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.MembersDefs
public import Spec.strconv.Itoa
public import Spec.strconv.FormatBool
public import Spec.errors.IsStatusErr
public import Spec.go_etcd_io.etcd.client.v3.Client__Close

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
attribute [-instance] pure_wp_slice_for_range
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- Two states whose histories extend each other are one. -/
theorem quSame {σ₀ σ σ' : KVState} (h : KVExt σ₀ σ) (h' : KVExt σ₀ σ') (h1 : σ.changes <+: σ'.changes)
    (h2 : σ'.changes <+: σ.changes) : σ'.rev = σ.rev ∧ σ'.kvs = σ.kvs :=
  KVExt.same h' h (List.IsPrefix.eq_of_length_le h2 h1.length_le)

/-- What the first read's answer says of the frozen store. -/
def quFullIs (σ : KVState) (l : Loc) : IProp GF :=
  iprop(⌜l = null⌝ ∨ ∃ m : RangeRespM, ⌜l ≠ null⌝ ∗ rangeRespMsg l m ∗
    ⌜m.kvs = quSel quFill σ ∧ m.hdr.revision = W64 (σ.rev : Int) ∧ kvRevFits σ.rev⌝)

instance quFullIs_persistent (σ : KVState) (l : Loc) : Persistent (quFullIs (GF := GF) σ l) := by
  unfold quFullIs; infer_instance

/-- What the `Delete`'s answer says of the frozen store. -/
def quDelIs (σ : KVState) (l : Loc) : IProp GF :=
  iprop(⌜l = null⌝ ∨ ∃ m : DelRespM, ⌜l ≠ null⌝ ∗ delRespMsg l m ∗
    ⌜m.deleted = W64 ((quSel quFill σ).length : Int) ∧
      m.hdr.revision = W64 ((kvOpStep (.deleteRange quDelOp) σ).rev : Int) ∧ kvRevFits (σ.rev + 1)⌝)

instance quDelIs_persistent (σ : KVState) (l : Loc) : Persistent (quDelIs (GF := GF) σ l) := by
  unfold quDelIs; infer_instance

set_option maxHeartbeats 12800000 in
set_option maxRecDepth 8192 in
theorem RunQuota.wp_proof
    (hreg : quotaReg.law (GF := GF) (hG := hG))
    (wp_newClient : newClient.remoteSpec (GF := GF) (hG := hG))
    (wp_ended : ended.spec (GF := GF) (hG := hG))
    (wp_quotaPut : quotaPut.spec (GF := GF) (hG := hG))
    (wp_quotaAlarms : quotaAlarms.spec (GF := GF) (hG := hG))
    (wp_quotaRead : quotaRead.spec (GF := GF) (hG := hG))
    (wp_quotaRefused : ∀ γ : KVNames, quotaRefused.spec (maintenanceReceiver (GF := GF) (quMember γ)))
    (wp_quotaFree : ∀ γ : KVNames, quotaFree.spec (maintenanceReceiver (GF := GF) (quMember γ)))
    (wp_Is : errors.IsStatusErr.spec (GF := GF) (hG := hG))
    (wp_AlarmDisarm : ∀ γ : KVNames, alarmDisarmCall (GF := GF) (hG := hG) γ)
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_Itoa : EtcdGrove.strconv.Itoa.spec (GF := GF) (hG := hG))
    (wp_FormatBool : EtcdGrove.strconv.FormatBool.spec (GF := GF) (hG := hG))
    (wp_Close : EtcdGrove.Client.Close.spec (GF := GF) (hG := hG)) :
    RunQuota.spec (GF := GF) (hG := hG) := by
  intro π eps addrs hV Htb hpl hAs
  wp_start as ⟨Hlt, #Heps, Hsh⟩
  iunfold quotaShare at Hsh
  icases Hsh with ⟨%Γ, %γr, %γs, %σ₀, %Hfacts, #Hms, #Hkvi, #Hregs, #Hhalf, Hst, Hdar⟩
  obtain ⟨Hauth, Hcret, Hfresh, Hkv0, -, -⟩ := Hfacts
  imod (quInv_alloc Γ.kv γs σ₀ Hkv0) $$ [Hst Hdar] with ⟨%g, #Hinv, Hc, Ht, #Hp0⟩
  · iframe Hst Hdar; iframe #
  ihave ⟨%Haddr, #Hmem⟩ := quMembers_of_regs hreg Γ addrs Hauth $$ Hregs
  imod (auth.modeTag_alloc (GF := GF) auth.AuthMode.off) with ⟨%tg, #Htg⟩
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave #Pstr : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  ihave #Hrpc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  icases errNoSpace_of_init $$ Hrpc with ⟨%x, #Hx, %Hd⟩
  ihave #Htd : descIs (interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x) noSpaceDesc $$ []
  · iapply descIs_etcdError_of x noSpaceDesc Hd
  ihave %Helen := ownSlice_len $$ Heps
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  -- the client of every member
  wp_apply (wp_newClient eps addrs (tableWEnv Γ addrs tg (Classical.choice hV)) Htb hpl) $$ [$Hlt]
    as %acl %cerr ⟨Hlt, Hcl⟩
  · iframe #
  icases Hcl with (⟨%Hcerr, #Hnc, -, #Hnp, %cfg, -, %Hcfg, #Hmt⟩ | %Hcfail)
  rotate_left
  · obtain ⟨Hcerr, -⟩ := Hcfail
    cases cerr with
    | nil => exact absurd rfl Hcerr
    | ok ei => ?_
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst Hcerr
  ihave #Hacl := quCl_of_new acl addrs _ Γ cfg Hauth $$ [Hnc Hnp Hms Hmt Hmem]
  · iframe #
  ihave #Hclose := isNewClient_close acl _ _ $$ Hnc
  (try wp_auto)
  ihave ⟨%dv0, defer, #Hdv0⟩ : iprop(∃ dv' : GoFunc, defer ↦ dv' ∗
      □ (∀ Ψ : val → IProp GF, ▷ Ψ #() -∗ WP (App (Val #dv') (Val #())) {{ Ψ }})) $$ [defer]
  · iexists _
    iframe defer
    iintro !> %Ψ HΨ
    wp_auto
    wp_apply wp_Close as %ce -
    · iframe #
    (try wp_auto)
    iexact HΨ
  -- a client of each member
  wp_apply (wp_slice_make2 (V := Loc) eps.len) as %clsl ⟨Hclsl, -⟩
  · ipureintro; word
  have hel : (sint.Z eps.len).toNat = addrs.length := by have := Helen.1; have := Helen.2; word
  (try wp_auto)
  unfold slice.forRange
  (try wp_auto)
  rename Loc => j_ptr
  irename : (j_ptr ↦ W64 0 : IProp GF) => jj
  ihave IC : (∃ (t : Nat) (iv : w64) (k : GoString) (cs : List Loc) (dv : GoFunc),
      "jj" ∷ j_ptr ↦ W64 (t : Int) ∗ "i" ∷ i_ptr ↦ iv ∗ "ep" ∷ ep_ptr ↦ k ∗ "Hlt" ∷ levelTok 0 ∗
      "defer" ∷ defer ↦ dv ∗
      "#Hdv" ∷ □ (∀ Ψ : val → IProp GF, ▷ Ψ #() -∗ WP (App (Val #dv) (Val #())) {{ Ψ }}) ∗
      "Hclsl" ∷ clsl ↦* (cs ++ List.replicate (addrs.length - cs.length) (zero_val Loc)) ∗
      "#Hcs" ∷ ([∗list] c;a ∈ cs;addrs.take t, quMem (maintenanceReceiver (quMember Γ.kv)) Γ c a) ∗
      "%Hj" ∷ ⌜t ≤ addrs.length ∧ cs.length = t⌝ : IProp GF) $$ [jj i ep Hlt defer Hclsl]
  · iexists 0, _, _, [], _
    simp only [named, List.length_nil, Nat.sub_zero, List.nil_append, List.take_zero]
    iframe
    iframe #
    isplitl [Hclsl]
    · iExactEq Hclsl
      first | rw [hel] | congr 2
    isplitl
    · iapply BigSepL2.bigSepL2_nil.2; itrivial
    ipureintro; exact ⟨Nat.zero_le _, by simp⟩
  wp_for IC
  ihave %Hcll := ownSlice_len $$ Hclsl
  have hrl : (cs ++ List.replicate (addrs.length - cs.length) (zero_val Loc)).length = addrs.length := by
    simp; omega
  rw [hrl] at Hcll
  by_cases ht : t < addrs.length
  · have hc : sint.Z (W64 (t : Int)) < sint.Z eps.len := by word
    have h0 : 0 ≤ sint.Z (W64 (t : Int)) := by word
    have hst : (sint.Z (W64 (t : Int))).toNat = t := by word
    have hcc : sint.Z (W64 (t : Int)) < sint.Z clsl.len := by word
    simp only [hc, _root_.decide_true, ↓reduceIte]
    (try wp_auto)
    (try simp only [h0, hc, _root_.and_self, ↓reduceIte])
    obtain ⟨a0, ha0⟩ : ∃ q, addrs[t]? = some q := ⟨_, List.getElem?_eq_getElem ht⟩
    have hmem0 : a0 ∈ addrs := List.mem_of_getElem? ha0
    wp_apply wp_load_slice_index eps (sint.Z (W64 (t : Int))) addrs DFrac.discard a0 h0 $$ [] as -
    · iframe #; ipureintro; rw [hst]; exact ha0
    (try wp_auto)
    wp_apply wp_slice_literal (V := GoString) (l := [a0])
    try (isplitr; (ipureintro; rfl))
    iintro %esl ⟨Hesl, -⟩
    simp only [go.arrayLiteralSize, List.foldl]
    ipersist Hesl
    (try wp_auto)
    wp_apply (wp_newClient _ [a0] (tableWEnv Γ [a0] tg (Classical.choice hV)) Htb
        (plainEndpoints_singleton a0 (hpl.2 a0 hmem0))) $$ [$Hlt] as %cl %cerr ⟨Hlt, Hcl⟩
    · iframe #
    icases Hcl with (⟨%Hcerr, #Hnc1, -, #Hnp1, %cfg1, -, %Hcfg1, #Hmt1⟩ | %Hcfail)
    rotate_left
    · obtain ⟨Hcerr, -⟩ := Hcfail
      cases cerr with
      | nil => exact absurd rfl Hcerr
      | ok ei => ?_
      (try wp_auto)
      wp_apply wp_ended as %r -
      (try wp_auto)
      wp_for_post
      (try wp_auto)
      wp_apply Hdv
      (try wp_auto)
      iapply HΦ; iframe Hlt
    subst Hcerr
    ihave #Hms1 := membersAt_get addrs Γ t a0 ha0 $$ Hms
    ihave #Hmem1 : quMember (GF := GF) Γ.kv a0 $$ []
    · iapply (BigSepL.bigSepL_lookup (Φ := fun _ a => quMember (GF := GF) Γ.kv a) ha0) $$ Hmem
    ihave #Hcl1 := quMem_of_new cl a0 _ Γ cfg1 Hauth Hcfg1.2.1 (Haddr a0 hmem0) $$ [Hnc1 Hnp1 Hms1 Hmt1 Hmem1]
    · iframe #
    ihave #Hclose1 := isNewClient_close cl _ _ $$ Hnc1
    (try wp_auto)
    (try simp only [h0, hcc, _root_.and_self, ↓reduceIte])
    wp_apply (wp_store_slice_index clsl (sint.Z (W64 (t : Int))) _ cl) $$ [Hclsl] as Hclsl
    · iframe Hclsl; ipureintro; rw [hrl]; omega
    (try wp_auto)
    ihave ⟨%dv', defer, #Hdv'⟩ : iprop(∃ dv' : GoFunc, defer ↦ dv' ∗
        □ (∀ Ψ : val → IProp GF, ▷ Ψ #() -∗ WP (App (Val #dv') (Val #())) {{ Ψ }})) $$ [defer]
    · iexists _
      iframe defer
      iintro !> %Ψ HΨ
      wp_auto
      wp_apply wp_Close as %ce -
      · iframe #
      (try wp_auto)
      iapply Hdv
      iexact HΨ
    iclear Hdv
    wp_for_post
    iframe
    iexists t+1, _, _, cs ++ [cl], dv'
    rw [show W64 (t : Int) + W64 1 = W64 ((t + 1 : Nat) : Int) by word]
    simp only [named]
    iframe; iframe #
    isplitl [Hclsl]
    · iExactEq Hclsl
      rw [hst, ← Hj.2, etcdstart.set_replicate_snoc _ _ _ _ (by omega)]
      simp
    isplitl
    · rw [List.take_add_one, ha0]
      simp only [Option.toList_some]
      iapply BigSepL2.bigSepL2_app_wand $$ Hcs
      iapply BigSepL2.bigSepL2_singleton.2
      iexact Hcl1
    ipureintro
    exact ⟨by omega, by simp; omega⟩
  have hexit : ¬ sint.Z (W64 (t : Int)) < sint.Z eps.len := by word
  simp only [hexit, _root_.decide_false, Bool.false_eq_true,
    show (#false : val) ≠ #true from fun h => absurd (go.intoVal_inj h) (by decide), _root_.decide_true, ↓reduceIte]
  (try wp_auto)
  have hcsl : cs.length = addrs.length := by omega
  rw [hcsl, Nat.sub_self, List.replicate_zero, List.append_nil, List.take_of_length_le (by omega)]
  have hal0 : 0 < addrs.length := List.length_pos_iff.2 hpl.1
  ipersist clis
  ipersist all
  ipersist eps
  -- the fill: until the alarm is listed
  wp_join iprop(∃ (onb : Bool) (asl : GoSlice) (ks : List GoString), on_ptr ↦ onb ∗ acked_ptr ↦ asl ∗ asl ↦* ks ∗
      levelTok 0 ∗ clsl ↦* cs ∗ ⌜∀ k ∈ ks, quFill <+: k⌝ ∗
      ((⌜onb = false⌝ ∗ ghostVar g.c 1 σ₀ ∗ ghostVar g.t 1 ()) ∨
        (⌜onb = true⌝ ∗ ∃ σ : KVState, quFrozen g σ ∗ ⌜∀ k ∈ ks, quHas σ.kvs k⌝)))
    at next with [i on acked Hlt Hclsl Hc Ht] as ⟨%onb, %asl, %ks, on, acked, Hasl, Hlt, Hclsl, %Hpk, HS⟩
  · (try wp_auto)
    ihave IF : (∃ (iv : w64) (onb : Bool) (asl : GoSlice) (ks : List GoString), "i" ∷ i_ptr ↦ iv ∗ "on" ∷ on_ptr ↦ onb ∗
        "acked" ∷ acked_ptr ↦ asl ∗ "Hasl" ∷ asl ↦* ks ∗ "Hcap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
        "Hlt" ∷ levelTok 0 ∗ "Hclsl" ∷ clsl ↦* cs ∗ "#Hks" ∷ ([∗list] k ∈ ks, quFired g k) ∗
        "%Hpk" ∷ ⌜0 ≤ sint.Z iv ∧ ∀ k ∈ ks, quFill <+: k⌝ ∗
        "HS" ∷ ((⌜onb = false⌝ ∗ ghostVar g.c 1 σ₀ ∗ ghostVar g.t 1 ()) ∨
          (⌜onb = true⌝ ∗ ∃ σ : KVState, quFrozen g σ ∗ ⌜∀ k ∈ ks, quHas σ.kvs k⌝)) : IProp GF)
        $$ [i on acked Hlt Hclsl Hc Ht]
    · iexists _, false, slice.nil, []
      simp only [named]
      iframe i on acked Hlt Hclsl
      isplitl []
      · iapply ownSlice_nil
      isplitl []
      · iapply ownSliceCap_nil
      isplitl []
      · iapply BigSepL.bigSepL_nil.2; itrivial
      isplitl []
      · ipureintro; exact ⟨by decide, by simp⟩
      ileft
      iframe Hc Ht
    wp_for IF
    -- the loop's exit, whatever ended it
    have hq : sint.Z (W64 300) = 300 := by decide
    by_cases hi : sint.Z iv < sint.Z (W64 300)
    rotate_left
    · simp only [decide_eq_false hi]
      (try wp_auto)
      simp only [_root_.decide_false, Bool.false_eq_true, show (#false : val) ≠ #true from fun h => absurd (go.intoVal_inj h) (by decide), _root_.decide_true, ↓reduceIte]
      (try wp_auto)
      isplitr
      · first | itrivial | (ipureintro; rfl)
      iexists onb, asl, ks
      iframe
      ipureintro; exact Hpk.2
    simp only [decide_eq_true hi]
    (try wp_auto)
    cases onb
    rotate_left
    · simp only [Bool.not_true, _root_.decide_false, Bool.false_eq_true, show (#false : val) ≠ #true from fun h => absurd (go.intoVal_inj h) (by decide), _root_.decide_true, ↓reduceIte]
      (try wp_auto)
      isplitr
      · first | itrivial | (ipureintro; rfl)
      iexists true, asl, ks
      icases HS with (⟨%hf, -⟩ | ⟨-, HS⟩)
      · cases hf
      iframe on acked Hasl Hlt Hclsl
      isplitr
      · ipureintro; exact Hpk.2
      iright
      iframe HS
      ipureintro; rfl
    simp only [Bool.not_false, _root_.decide_true, ↓reduceIte]
    (try wp_auto)
    icases HS with (⟨-, Hc, Ht⟩ | ⟨%hf, -⟩)
    rotate_left
    · cases hf
    have hcl : sint.Z clsl.len = addrs.length := by word
    have hcl0 : ¬ sint.Z clsl.len = 0 := by omega
    simp only [hcl0, ↓reduceIte]
    (try wp_auto)
    obtain ⟨hr0, hr1⟩ : 0 ≤ sint.Z (BitVec.srem iv clsl.len) ∧ sint.Z (BitVec.srem iv clsl.len) < sint.Z clsl.len := by
      have h1 : sint.Z (BitVec.srem iv clsl.len) = (sint.Z iv).tmod (sint.Z clsl.len) := BitVec.toInt_srem _ _
      rw [h1]
      exact ⟨Int.tmod_nonneg _ Hpk.1, Int.tmod_lt_of_pos _ (by omega)⟩
    generalize BitVec.srem iv clsl.len = ix at hr0 hr1 ⊢
    (try simp only [hr0, hr1, _root_.and_self, ↓reduceIte])
    obtain ⟨c0, hc0⟩ : ∃ q, cs[(sint.Z ix).toNat]? = some q := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨a0, ha0⟩ : ∃ q, addrs[(sint.Z ix).toNat]? = some q := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    wp_apply wp_load_slice_index clsl (sint.Z ix) cs (DFrac.own 1) c0 hr0 $$ [Hclsl] as Hclsl
    · iframe Hclsl; ipureintro; exact hc0
    ihave #Hc0 := BigSepL2.bigSepL2_lookup
      (Φ := fun _ c a => quMem (maintenanceReceiver (quMember Γ.kv)) Γ c a) hc0 ha0 $$ Hcs
    iunfold quMem at Hc0
    icases Hc0 with ⟨#Hcl0, -⟩
    (try wp_auto)
    wp_apply wp_Itoa as %s %Hs
    have hkey : (go!"qu/fill/" ++ s).length ≤ 100 := by
      have : s.length ≤ 66 := by rw [Hs]; exact fmtInt_length_le _ _
      rw [List.length_append]
      have : (go!"qu/fill/").length = 8 := rfl
      omega
    have hkp : quFill <+: go!"qu/fill/" ++ s := ⟨s, rfl⟩
    (try wp_auto)
    wp_apply (wp_quotaPut Γ c0 [a0] g σ₀ 0 (go!"qu/fill/" ++ s) hAs hkey) $$ [$Hlt] as %err ⟨Hlt, Hout⟩
    · iframe #
    (try wp_auto)
    icases Hout with (⟨%Herr, #HQ⟩ | ⟨%Hne, #Hst⟩)
    · subst Herr
      iunfold quPutQ at HQ
      icases HQ with ⟨#Hf, -⟩
      (try wp_auto)
      wp_apply wp_slice_literal (V := GoString)
      isplitr
      · ipureintro; rfl
      iintro %l1 ⟨Hl1, -⟩
      (try wp_auto)
      wp_apply wp_slice_append $$ [$Hasl $Hcap $Hl1] as %asl' ⟨Hasl, Hcap, -⟩
      (try wp_auto)
      ihave #Hsn : statusErrOk (GF := GF) GoInterface.nil $$ []
      · iunfold statusErrOk; iintro !> %e %h; cases h
      ihave #Hnd := descIs_nil (GF := GF)
      wp_apply (wp_Is GoInterface.nil _ (some (go!"", noSpaceDesc)) (Or.inl ⟨x, rfl⟩)) $$ [] as %b' ⟨%Hb, -⟩
      · iframe #
        iapply isDescs_some $$ Hnd Htd
      cases b' with
      | true =>
        exfalso
        rcases (Hb rfl).1 _ _ rfl with h | h
        · simp [interface.mkOk] at h
        · exact absurd h (by decide)
      | false => ?_
      (try wp_auto)
      wp_for_post
      iframe
      iexists _, false, asl', ks ++ [go!"qu/fill/" ++ s]
      simp only [named]
      iframe
      isplitl []
      · iapply BigSepL.bigSepL_snoc.2
        iframe #
      isplitl []
      · ipureintro
        refine ⟨by word, fun k hk => ?_⟩
        rcases List.mem_append.1 hk with h | h
        · exact Hpk.2 k h
        · rw [List.mem_singleton.1 h]; exact hkp
      ileft
      iframe Hc Ht
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei => ?_
    (try wp_auto)
    wp_apply (wp_Is _ _ none (Or.inl ⟨x, rfl⟩)) $$ [] as %b' -
    · iframe #
      iapply isDescs_none
    cases b' with
    | false =>
      (try wp_auto)
      wp_for_post
      iframe
      iexists _, false, asl, ks
      simp only [named]
      iframe
      iframe #
      isplitl []
      · ipureintro; exact ⟨by word, Hpk.2⟩
      ileft
      iframe Hc Ht
    | true => ?_
    (try wp_auto)
    wp_apply (wp_quotaAlarms Γ c0 [a0] hAs) $$ [$Hlt]
    · iframe #
    first
      | iintro !> %al ⟨Hlt, %aps, %ams, Hal, -, -, Halm⟩
      | iintro %al ⟨Hlt, %aps, %ams, Hal, -, -, Halm⟩
    ihave %Hall := ownSlice_len $$ Hal
    by_cases hal : sint.Z (W64 0) < sint.Z al.len
    · ihave ⟨%r, #Har⟩ := Halm $$ %(by intro h; subst h; simp at Hall; word)
      iapply fupd_wp
      imod quArm γr Γ.kv g σ₀ σ₀ r ks $$ [Hc Ht] with ⟨%σ, Hfr, %Hhas⟩
      · iframe Hc Ht; iframe #
      imodintro
      (try wp_auto)
      (try simp only [hal, _root_.decide_true])
      (try wp_auto)
      wp_for_post
      iframe
      iexists _, true, asl, ks
      simp only [named]
      iframe
      iframe #
      isplitl []
      · ipureintro; exact ⟨by word, Hpk.2⟩
      iright
      isplitl []
      · first | itrivial | (ipureintro; rfl)
      iexists σ
      iframe Hfr
      ipureintro; exact Hhas
    · (try wp_auto)
      (try simp only [hal, _root_.decide_false])
      (try wp_auto)
      wp_for_post
      iframe
      iexists _, false, asl, ks
      simp only [named]
      iframe
      iframe #
      isplitl []
      · ipureintro; exact ⟨by word, Hpk.2⟩
      ileft
      iframe Hc Ht
  -- no alarm listed: the end
  (try wp_auto)
  cases onb
  · (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    wp_apply Hdv
    (try wp_auto)
    iapply HΦ; iframe Hlt
  icases HS with (⟨%hf, -⟩ | ⟨-, %σ, Hfr, %Hhas⟩)
  · cases hf
  (try wp_auto)
  -- the first read, of the frozen store
  iapply fupd_wp
  imod (monoListLbOwn_nil (GF := GF) (A := List mvcc.Change) g.h) with #Hl0
  imod quFrozen_acc Γ.kv g σ₀ σ [] $$ [Hfr] with ⟨Hfr, #Hlσ, %Hσ⟩
  · iframe Hfr; iframe #
  imodintro
  obtain ⟨-, Hext, -⟩ := Hσ
  wp_apply (wp_quotaRead Γ acl addrs g σ₀ σ.changes [] quFill asl ks (DFrac.own 1) (quFrozen g σ) hAs (by decide)
      (by decide) Hpk) $$ [$Hlt Hasl Hfr] as %fp ⟨Hlt, Hasl, Hfr, Hfull⟩
  · iframe Hasl Hfr
    iframe #
    isplitl
    · iapply BigSepL.bigSepL_nil.2; itrivial
    iintro %σ' #HQ Hfr
    iunfold quReadQ at HQ
    icases HQ with ⟨#Hlb', %h⟩
    imod quFrozen_acc Γ.kv g σ₀ σ σ'.changes $$ [Hfr] with ⟨Hfr, -, %h2⟩
    · iframe Hfr; iframe #
    imodintro
    iframe Hfr
    ipureintro
    rw [(quSame Hext h.2.1 h.1 h2.1).2]
    exact Hhas
  iapply fupd_wp
  ihave HF : (|={⊤}=> quFrozen g σ ∗ quFullIs σ fp : IProp GF) $$ [Hfr Hfull]
  · iunfold quFullIs
    icases Hfull with (%h | ⟨%m, %σ', %hnn, #Hm, #HQ, %Hm⟩)
    · imodintro; iframe Hfr; ileft; ipureintro; exact h
    iunfold quReadQ at HQ
    icases HQ with ⟨#Hlb', %h⟩
    imod quFrozen_acc Γ.kv g σ₀ σ σ'.changes $$ [Hfr] with ⟨Hfr, -, %h2⟩
    · iframe Hfr; iframe #
    imodintro
    iframe Hfr
    iright
    iexists m
    iframe #
    ipureintro
    obtain ⟨e1, e2⟩ := quSame Hext h.2.1 h.1 h2.1
    refine ⟨hnn, ?_, by rw [Hm.2.1, e1], by rw [← e1]; exact Hm.2.2⟩
    rw [Hm.1]; unfold quSel; rw [e2]
  imod HF with ⟨Hfr, #HF⟩
  imodintro
  (try wp_auto)
  -- the writes are refused
  iunfold quFrozen at Hfr
  icases Hfr with ⟨Hc, Ht, #Hp1⟩
  wp_apply (wp_quotaRefused Γ.kv Γ clsl cs addrs (DFrac.own 1) g σ₀ hAs) $$ [$Hlt $Hclsl $Ht] as %n1 ⟨Hlt, Hclsl, Ht⟩
  · iframe #
  (try wp_auto)
  -- the keys deleted
  wp_apply (wp_quotaFree Γ.kv Γ γr acl addrs clsl eps cs addrs (DFrac.own 1) g σ₀ (some σ) hAs Hfresh Hcret)
    $$ [$Hlt $Hclsl Hc] as %dp ⟨Hlt, Hclsl, Hdel⟩
  · iframe #
    simp only [Option.isSome_some, ↓reduceIte]
    iframe Hc
    iexact Hp1
  iapply fupd_wp
  ihave HD : (|={⊤}=> ghostVar g.t 1 () ∗ quDelIs σ dp ∗ (⌜dp = null⌝ ∨
      ghostVar g.c (1 : Qp).half (kvOpStep (.deleteRange quDelOp) σ) ∗
        monoListLbOwn g.h (kvOpStep (.deleteRange quDelOp) σ).changes) : IProp GF) $$ [Ht Hdel]
  · iunfold quDelIs
    icases Hdel with (%h | ⟨%m, %σ', %hnn, #Hm, HQ, %Hm⟩)
    · imodintro; iframe Ht
      isplitl []
      · ileft; ipureintro; exact h
      ileft; ipureintro; exact h
    iunfold quDelQ at HQ
    icases HQ with ⟨#Hlb', (⟨%he, Hc⟩ | #H2)⟩
    rotate_left
    · imod quPhase_absurd Γ.kv g σ₀ $$ [Ht] with %hf
      · iframe Ht; iframe #
      exact hf.elim
    subst he
    iunfold quDelLb at Hlb'
    icases Hlb' with ⟨#Hlb', -⟩
    imodintro
    iframe Ht
    isplitl []
    · iright
      iexists m
      iframe #
      ipureintro; exact ⟨hnn, Hm⟩
    iright
    iframe Hc
    iframe #
  imod HD with ⟨Ht, #HD, HD'⟩
  imodintro
  (try wp_auto)
  ipersist full
  ipersist refused
  ipersist del
  ipersist acked
  -- the revision and the number of keys deleted are the frozen store's
  wp_join iprop(True) at next with [] as -
  · iunfold quFullIs at HF
    iunfold quDelIs at HD
    icases HF with (%h1 | ⟨%mf, %hfn, #Hmf, %Hmf⟩)
    · subst h1
      (try wp_auto)
      first | done | itrivial | wp_join_done
    icases HD with (%h1 | ⟨%md, %hdn, #Hmd, %Hmd⟩)
    · subst h1
      simp only [hfn]
      (try wp_auto)
      first | done | itrivial | wp_join_done
    iunfold rangeRespMsg at Hmf
    icases Hmf with ⟨-, %h, %sl, %ps, #HhF, #Hhf, #HkF, #Hsl, #Hkvs, -, -⟩
    iunfold hdrFull at Hhf
    icases Hhf with ⟨%hhn, -, -, #HrevF, -, -⟩
    iunfold delRespMsg at Hmd
    icases Hmd with ⟨-, %dh, %dsl, %dps, #DhF, #Dhf, #DdF, -⟩
    iunfold hdrFull at Dhf
    icases Dhf with ⟨%dhn, -, -, #DrevF, -, -⟩
    iunfold txn.kvsIs at Hkvs
    icases Hkvs with ⟨%Hpl, -⟩
    ihave %Hsll := ownSlice_len $$ Hsl
    (try wp_auto)
    have hkl : sint.Z sl.len = ((quSel quFill σ).length : Int) := by rw [← Hmf.1]; word
    have hrev' := (quDel_step σ).2.2.2.1
    have hf1 := Hmf.2.2.lt
    simp only [hfn, hdn, _root_.decide_false, Bool.not_false]
    (try wp_auto)
    (try simp only [hdn, _root_.decide_false, Bool.not_false])
    (try wp_auto)
    by_cases hz : quSel quFill σ = []
    · have hl0 : ¬ sint.Z (W64 0) < sint.Z sl.len := by rw [hkl, hz]; decide
      have hr : md.hdr.revision = mf.hdr.revision := by rw [Hmd.2.1, Hmf.2.1, hrev', ite_eq_left hz]
      have hd : md.deleted = sl.len := by rw [Hmd.1]; word
      (try simp only [hl0, hr, hd, _root_.decide_false])
      (try wp_auto)
      (try simp only [hr, hd, _root_.decide_true, Bool.not_true])
      (try wp_auto)
      first | done | (isplitr <;> first | itrivial | (ipureintro; rfl))
    · have hpos : 0 < (quSel quFill σ).length := List.length_pos_iff.2 hz
      have hl0 : sint.Z (W64 0) < sint.Z sl.len := by rw [hkl]; word
      have hr : md.hdr.revision = mf.hdr.revision + W64 1 := by
        rw [Hmd.2.1, Hmf.2.1, hrev', ite_eq_right hz]; word
      have hd : md.deleted = sl.len := by rw [Hmd.1]; word
      (try simp only [hl0, _root_.decide_true])
      (try wp_auto)
      (try simp only [hr, hd, _root_.decide_true, Bool.not_true])
      (try wp_auto)
      first | done | (isplitr <;> first | itrivial | (ipureintro; rfl))
  (try wp_auto)
  -- refused still, the keys gone
  wp_apply (wp_quotaRefused Γ.kv Γ clsl cs addrs (DFrac.own 1) g σ₀ hAs) $$ [$Hlt $Hclsl $Ht] as %n2 ⟨Hlt, Hclsl, Ht⟩
  · iframe #
  (try wp_auto)
  -- the second read, of the frozen store too, if the `Delete` was answered
  ihave ⟨%l0, #Hl1, HD'⟩ : (∃ l0 : List (List mvcc.Change), monoListLbOwn g.h l0 ∗
      (⌜dp = null⌝ ∨ ⌜l0 = (kvOpStep (.deleteRange quDelOp) σ).changes⌝ ∗
        ghostVar g.c (1 : Qp).half (kvOpStep (.deleteRange quDelOp) σ)) : IProp GF) $$ [HD']
  · icases HD' with (%h | ⟨Hc, #Hl⟩)
    · iexists []
      iframe #
      ileft; ipureintro; exact h
    · iexists _
      iframe Hl
      iright
      iframe Hc
      ipureintro; rfl
  wp_apply (wp_quotaRead Γ acl addrs g σ₀ l0 [] quFill slice.nil [] (DFrac.own 1) iprop(True) hAs (by decide)
      (by decide) (by simp)) $$ [$Hlt] as %ep ⟨Hlt, -, -, Hempty⟩
  · iframe #
    isplitl []
    · iapply BigSepL.bigSepL_nil.2; itrivial
    isplitl []
    · iapply ownSlice_nil
    isplitl []
    · itrivial
    iintro %σ' - -
    imodintro
    isplitl []
    · itrivial
    ipureintro; simp
  iapply fupd_wp
  ihave HE : (|={⊤}=> ghostVar g.t 1 () ∗ (⌜dp = null ∨ ep = null⌝ ∨ ∃ m : RangeRespM, ⌜ep ≠ null⌝ ∗ rangeRespMsg ep m ∗
      ⌜m.kvs = [] ∧ m.hdr.revision = W64 ((kvOpStep (.deleteRange quDelOp) σ).rev : Int)⌝) : IProp GF)
      $$ [Ht HD' Hempty]
  · icases Hempty with (%h | ⟨%m, %σ', %hnn, #Hm, #HQ, %Hm⟩)
    · imodintro; iframe Ht; ileft; ipureintro; exact Or.inr h
    icases HD' with (%h | ⟨%hl0, Hc⟩)
    · imodintro; iframe Ht; ileft; ipureintro; exact Or.inl h
    iunfold quReadQ at HQ
    icases HQ with ⟨#Hlb', %h⟩
    ihave Hfr : quFrozen (GF := GF) g (kvOpStep (.deleteRange quDelOp) σ) $$ [Hc Ht]
    · iunfold quFrozen
      iframe Hc Ht
      iexact Hp1
    imod quFrozen_acc Γ.kv g σ₀ _ σ'.changes $$ [Hfr] with ⟨Hfr, -, %h2⟩
    · iframe Hfr; iframe #
    iunfold quFrozen at Hfr
    icases Hfr with ⟨-, Ht, -⟩
    imodintro
    iframe Ht
    iright
    iexists m
    iframe #
    ipureintro
    subst hl0
    obtain ⟨e1, e2⟩ := quSame h2.2.1 h.2.1 h.1 h2.1
    refine ⟨hnn, ?_, by rw [Hm.2.1, e1]⟩
    rw [Hm.1, ← quDel_empty σ]
    unfold quSel; rw [e2]
  imod HE with ⟨Ht, #HE⟩
  imodintro
  (try wp_auto)
  ipersist refusedEmpty
  ipersist empty
  wp_join iprop(True) at next with [] as -
  · icases HE with (%h1 | ⟨%me, %hen, #Hme, %Hme⟩)
    · by_cases h2 : dp = null
      · subst h2
        (try wp_auto)
        first | done | itrivial | wp_join_done
      · have h3 := h1.resolve_left h2
        subst h3
        simp only [h2]
        (try wp_auto)
        first | done | itrivial | wp_join_done
    iunfold quDelIs at HD
    icases HD with (%h1 | ⟨%md, %hdn, #Hmd, %Hmd⟩)
    · subst h1
      (try wp_auto)
      first | done | itrivial | wp_join_done
    iunfold rangeRespMsg at Hme
    icases Hme with ⟨-, %h, %sl, %ps, #HhF, #Hhf, #HkF, #Hsl, #Hkvs, -, -⟩
    iunfold hdrFull at Hhf
    icases Hhf with ⟨%hhn, -, -, #HrevF, -, -⟩
    iunfold delRespMsg at Hmd
    icases Hmd with ⟨-, %dh, %dsl, %dps, #DhF, #Dhf, #DdF, -⟩
    iunfold hdrFull at Dhf
    icases Dhf with ⟨%dhn, -, -, #DrevF, -, -⟩
    iunfold txn.kvsIs at Hkvs
    icases Hkvs with ⟨%Hpl, -⟩
    ihave %Hsll := ownSlice_len $$ Hsl
    (try wp_auto)
    have hkl : sl.len = W64 0 := by rw [Hme.1] at Hpl; simp at Hpl; subst Hpl; simp at Hsll; word
    simp only [hen, hdn, _root_.decide_false, Bool.not_false]
    (try wp_auto)
    (try simp only [hen, _root_.decide_false, Bool.not_false])
    (try wp_auto)
    (try simp only [Hme.2, Hmd.2.1, hkl, _root_.decide_true, Bool.not_true])
    (try wp_auto)
    (try simp only [hkl, _root_.decide_true, Bool.not_true])
    (try wp_auto)
    first | done | (isplitr <;> first | itrivial | (ipureintro; rfl))
  (try wp_auto)
  iapply fupd_wp
  imod quRecover Γ.kv g σ₀ $$ [Ht] with #Hp2
  · iframe Ht; iframe #
  imod quDisarm Γ.kv g σ₀ $$ [] with #Hds
  · iframe #
  imodintro
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoString) (l := [go!"qu/again"])
  try (isplitr; (ipureintro; rfl))
  iintro %agsl ⟨Hagsl, -⟩
  simp only [go.arrayLiteralSize, List.foldl]
  ipersist Hagsl
  (try simp only [show max (max ((0 : Int) + 1) 0) 0 = 1 from by decide])
  (try simp only [show max (max ((0 : Nat) + 1) 0) 0 = 1 from by decide])
  (try wp_auto)
  ipersist again
  have hag : (go!"qu/again").length ≤ 100 := by decide
  ihave ⟨%mp, #HMf, #Harec⟩ : (∃ mp : Loc, clientF acl go!"Maintenance" ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty) #mp : GoInterface) ∗
      alarmReceiver Γ.kv mp addrs : IProp GF) $$ []
  · iunfold quCl at Hacl
    icases Hacl with ⟨-, %api, %mp, %VV, -, #HMf, #Harec⟩
    iexists mp
    iframe #
  -- the recovery: the alarm disarmed, a put, until one succeeds
  wp_join iprop(∃ w : Bool, written_ptr ↦ w ∗ levelTok 0 ∗ clsl ↦* cs ∗ (⌜w = true⌝ → quFired g (go!"qu/again")))
    at next with [i written Hlt Hclsl] as ⟨%w, written, Hlt, Hclsl, #Hwr⟩
  · ihave IR : (∃ (iv : w64) (w : Bool), "i" ∷ i_ptr ↦ iv ∗ "written" ∷ written_ptr ↦ w ∗ "Hlt" ∷ levelTok 0 ∗
        "Hclsl" ∷ clsl ↦* cs ∗ "#Hwr" ∷ (⌜w = true⌝ → quFired g (go!"qu/again")) : IProp GF)
        $$ [i written Hlt Hclsl]
    · iexists _, false
      simp only [named]
      iframe i written Hlt Hclsl
      iintro %h; cases h
    wp_for IR
    by_cases hi : sint.Z iv < sint.Z (W64 10)
    rotate_left
    · simp only [decide_eq_false hi]
      (try wp_auto)
      simp only [_root_.decide_false, Bool.false_eq_true, show (#false : val) ≠ #true from fun h => absurd (go.intoVal_inj h) (by decide), _root_.decide_true, ↓reduceIte]
      (try wp_auto)
      isplitr
      · first | itrivial | (ipureintro; rfl)
      iexists w
      iframe
      iframe #
    simp only [decide_eq_true hi]
    (try wp_auto)
    cases w
    rotate_left
    · simp only [Bool.not_true, _root_.decide_false, Bool.false_eq_true, show (#false : val) ≠ #true from fun h => absurd (go.intoVal_inj h) (by decide), _root_.decide_true, ↓reduceIte]
      (try wp_auto)
      isplitr
      · first | itrivial | (ipureintro; rfl)
      iexists true
      iframe written Hlt Hclsl
      iintro -
      iapply Hwr
      itrivial
    simp only [Bool.not_false, _root_.decide_true, ↓reduceIte]
    (try wp_auto)
    wp_apply (wp_quotaAlarms Γ acl addrs hAs) $$ [$Hlt] as %al ⟨Hlt, %aps, %ams, Hal, #Hams, %Hns, -⟩
    · iframe #
    ipersist Hal
    ihave %Hall := ownSlice_len $$ Hal
    ihave %Haml := BigSepL2.bigSepL2_length (Φ := fun _ m p => alarmMemberAt (GF := GF) p m) $$ Hams
    (try wp_auto)
    wp_join iprop(levelTok 0) at next with [a i Hlt] as Hlt
    · rename Loc => j_ptr
      ihave IA : (∃ (u : Nat) (p : Loc), "i" ∷ j_ptr ↦ W64 (u : Int) ∗ "a" ∷ a_ptr ↦ p ∗ "Hlt" ∷ levelTok 0 ∗
          "%Hu" ∷ ⌜u ≤ aps.length⌝ : IProp GF) $$ [i a Hlt]
      · iexists 0, _
        simp only [named]
        iframe
        ipureintro; omega
      wp_for IA
      by_cases hu : u < aps.length
      · have hc : sint.Z (W64 (u : Int)) < sint.Z al.len := by word
        have h0 : 0 ≤ sint.Z (W64 (u : Int)) := by word
        have hst : (sint.Z (W64 (u : Int))).toNat = u := by word
        simp only [hc, _root_.decide_true, ↓reduceIte]
        (try wp_auto)
        (try simp only [h0, hc, _root_.and_self, ↓reduceIte])
        obtain ⟨p0, hp0⟩ : ∃ q, aps[u]? = some q := ⟨_, List.getElem?_eq_getElem hu⟩
        obtain ⟨m0, hm0⟩ : ∃ q, ams[u]? = some q := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        ihave #Hm0 := BigSepL2.bigSepL2_lookup (Φ := fun _ m p => alarmMemberAt (GF := GF) p m) hm0 hp0 $$ Hams
        wp_apply wp_load_slice_index al (sint.Z (W64 (u : Int))) aps DFrac.discard p0 h0 $$ [] as -
        · iframe #; ipureintro; rw [hst]; exact hp0
        (try wp_auto)
        wp_apply wp_Background
        (try wp_auto)
        wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
          as %dctx %dcd %dcancel ⟨#Hdcancel, #Hdctx, #Hdce, -⟩
        (try wp_auto)
        wp_apply (wp_AlarmDisarm Γ.kv mp p0 m0 addrs dctx dcd (Hns m0 (List.mem_of_getElem? hm0))) $$ [$Hlt]
          as %dresp %derr Hlt
        · iframe #
        (try wp_auto)
        wp_apply Hdcancel
        (try wp_auto)
        wp_for_post
        iframe
        iexists u+1, _
        rw [show W64 (u : Int) + W64 1 = W64 ((u + 1 : Nat) : Int) by word]
        simp only [named]
        iframe
        ipureintro; omega
      have hexit : ¬ sint.Z (W64 (u : Int)) < sint.Z al.len := by word
      simp only [hexit, _root_.decide_false, Bool.false_eq_true, show (#false : val) ≠ #true from fun h => absurd (go.intoVal_inj h) (by decide), _root_.decide_true, ↓reduceIte]
      (try wp_auto)
      isplitr
      · first | itrivial | (ipureintro; rfl)
      iexact Hlt
    (try wp_auto)
    have h00 : (0 : Int) ≤ sint.Z (W64 0) := by decide
    wp_apply wp_load_slice_index (slice.mk agsl (W64 1) (W64 1)) (sint.Z (W64 0)) [go!"qu/again"] DFrac.discard
        go!"qu/again" h00 $$ [] as -
    · iframe #; ipureintro; rfl
    (try wp_auto)
    wp_apply (wp_quotaPut Γ acl addrs g σ₀ 2 (go!"qu/again") hAs hag) $$ [$Hlt] as %err ⟨Hlt, Hout⟩
    · iframe #
    (try wp_auto)
    icases Hout with (⟨%Herr, #HQ⟩ | ⟨%Hne, -⟩)
    · subst Herr
      iunfold quPutQ at HQ
      icases HQ with ⟨#Hf, -⟩
      (try wp_auto)
      wp_for_post
      iframe
      iexists _, true
      simp only [named]
      iframe
      iintro -
      iexact Hf
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei => ?_
    (try wp_auto)
    wp_apply (wp_quotaFree Γ.kv Γ γr acl addrs clsl eps cs addrs (DFrac.own 1) g σ₀ none hAs Hfresh Hcret)
      $$ [$Hlt $Hclsl] as %dp' ⟨Hlt, Hclsl, -⟩
    · iframe #
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      isplitl
      · iexact Hp2
      itrivial
    (try wp_auto)
    wp_for_post
    iframe
    iexists _, false
    simp only [named]
    iframe
    iintro %h; cases h
  (try wp_auto)
  ipersist written
  -- the last read, of the key put again
  wp_join iprop(levelTok 0) at next with [Hlt] as Hlt
  · cases w
    · (try wp_auto)
      isplitr
      · first | itrivial | (ipureintro; rfl)
      iexact Hlt
    (try wp_auto)
    ihave #Hf : quFired g (go!"qu/again") $$ []
    · iapply Hwr
      ipureintro; rfl
    have h00 : (0 : Int) ≤ sint.Z (W64 0) := by decide
    wp_apply wp_load_slice_index (slice.mk agsl (W64 1) (W64 1)) (sint.Z (W64 0)) [go!"qu/again"] DFrac.discard
        go!"qu/again" h00 $$ [] as -
    · iframe #; ipureintro; rfl
    (try wp_auto)
    wp_apply (wp_quotaRead Γ acl addrs g σ₀ [] [go!"qu/again"] (go!"qu/again") (slice.mk agsl (W64 1) (W64 1))
        [go!"qu/again"] DFrac.discard iprop(True) hAs hag (by decide) (by simp)) $$ [$Hlt] as %rp ⟨Hlt, -⟩
    · iframe #
      isplitl []
      · itrivial
      iintro %σ' #HQ -
      iunfold quReadQ at HQ
      icases HQ with ⟨-, %h⟩
      imodintro
      isplitl []
      · itrivial
      ipureintro
      intro k hk
      exact h.2.2.2 k hk (by rw [List.mem_singleton.1 hk]; decide)
    (try wp_auto)
    isplitr
    · first | itrivial | (ipureintro; rfl)
    iexact Hlt
  (try wp_auto)
  by_cases h1 : n1 = W64 0
  · simp only [h1, _root_.decide_true, ↓reduceIte]
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    wp_apply Hdv
    (try wp_auto)
    iapply HΦ; iframe Hlt
  simp only [h1, _root_.decide_false]
  (try wp_auto)
  by_cases h2 : n2 = W64 0
  · (try simp only [h2, _root_.decide_true, ↓reduceIte])
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    wp_apply Hdv
    (try wp_auto)
    iapply HΦ; iframe Hlt
  (try simp only [h2, _root_.decide_false])
  (try wp_auto)
  -- the note's text
  wp_apply wp_Itoa as %s1 -
  (try wp_auto)
  wp_apply wp_Itoa as %s2 -
  (try wp_auto)
  wp_apply wp_Itoa as %s3 -
  (try wp_auto)
  by_cases h3 : dp = null
  all_goals
    simp only [h3, _root_.decide_true, _root_.decide_false, Bool.not_true, Bool.not_false]
    (try wp_auto)
    wp_apply wp_FormatBool as %s4 -
    (try wp_auto)
    wp_apply wp_FormatBool as %s5 -
    (try wp_auto)
    wp_apply Hdv
    (try wp_auto)
    iapply HΦ; iframe Hlt

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
