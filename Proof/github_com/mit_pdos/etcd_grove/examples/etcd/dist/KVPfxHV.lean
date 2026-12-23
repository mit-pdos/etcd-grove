/- Lean-first (no Rocq counterpart).

# The shared KV: a prefix whose ghost value has its history (#102 item 7)

`KVPfxDist`'s shared KV has prefixes of two kinds: `kvPfxH`'s, whose owner holds half of a ghost variable at the prefix's
key-values, and `kvPfxHV`'s, whose owner holds half of one at the prefix's key-values and history (`pfxVH`). Here are the
laws of the second kind, `KVPfxHist`'s (the k8s deployment's shared KV, all of whose owners pay time receipts) without the
receipts, and what an owner knows of the KV's past states (`kvPfxV_past`, `kvPfxV_pastNow`, `kvPfxV_pastOf`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVPfxHist
public import Proof.go_etcd_io.etcd.client.v3.KVPast

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The prefixes' items without their history, at a state where they are the same. -/
theorem viewsQ_keep (ps : List (GoString × GName)) (σ σ' : KVState) (h : ∀ e ∈ ps, pfxView e.1 σ' = pfxView e.1 σ) :
    ([∗list] _k ↦ e ∈ ps, ghostVar (GF := GF) e.2 (1 : Qp).half (pfxView e.1 σ)) ⊢
      [∗list] _k ↦ e ∈ ps, ghostVar e.2 (1 : Qp).half (pfxView e.1 σ') := by
  apply BigSepL.bigSepL_mono
  intro k e hk
  rw [h e (List.mem_of_getElem? hk)]

/-- **An owner's update of the KV, fired at most once**, the step holding the history's authority (`kvPfxP_au1H`'s,
without receipts). -/
theorem kvPfxV_au1H (γk : KVNames) (p : GoString) (γ : GName) (okp : mvcc.Change → Prop) (γh : GName)
    (σ₀ : KVState) (s : String) (hs : s ≠ "share")
    (W : PfxV → IProp GF) [hW : ∀ v, Timeless (W v)] (l0 : List (List mvcc.Change))
    (f : KVState → KVState) (hf : PfxLocal p f)
    (hok : ∀ σ new, (f σ).changes = σ.changes ++ new → ∀ cs ∈ new, ∀ c ∈ cs, okp c)
    (Q : KVState → IProp GF) :
    kvPfxHV γk p γ okp γh σ₀ ∗
      inv (client.kvClientN .@ s) iprop(∃ v, ghostVar γ (1 : Qp).half v ∗ W v) ∗
      monoListLbOwn γh l0 ∗
      (∀ σ, ⌜l0 <+: σ.changes ∧ KVExt σ₀ σ ∧ PfxChOk p okp σ.changes ∧ kvRoom σ⌝ -∗
        monoListAuthOwn γh 1 σ.changes -∗ W (pfxVH p σ) -∗ |={kvPfxCbE}=>
          (monoListAuthOwn γh 1 (f σ).changes ∗ W (pfxVH p (f σ)) ∗ Q σ)) ⊢
    AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
      <{ etcdKV γk (f σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }> := by
  have Hm := client.kvClientN_mask
  have Hm2 := kvShareN_mask s hs
  iintro ⟨#Hpfx, #Hinv, #Hl0, Hstep⟩
  iunfold kvPfxHV at Hpfx
  icases Hpfx with ⟨%ps, %qs, %i, %ok, %Hps, #Hsh⟩
  obtain ⟨Hap, Hi, Hok⟩ := Hps
  have Hi' : (ps ++ qs)[ps.length + i]? = some (p, γ) := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact Hi
  iunfold kvPfxInv at Hsh
  iauintro
  unfold atomic_acc
  iinv Hinv with >Hw Hclosew
  icases Hw with ⟨%v, Hhalf, HW⟩
  iinv Hsh with >Hs Hcloses
  icases Hs with ⟨%σ, Hσ, Hps, Hviews, Hh, %Hσok⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hmask with -
    imod Hcloses $$ [Hσ Hps Hviews Hh] with -
    · inext; iexists σ; iframe Hσ Hps Hviews Hh; ipureintro; exact Hσok
    imod Hclosew $$ [Hhalf HW] with -
    · inext; iexists v; iframe Hhalf HW
    imodintro
    itrivial
  · iintro ⟨Hσ, %Hroom⟩
    imod Hmask with -
    obtain ⟨hc, hb, new, hnew, hloc⟩ := hf.2 σ
    icases (viewsP_acc qs i p γ Hi σ).1 $$ Hviews with ⟨Hown, Hrest⟩
    ihave %Hv := ghostVar_agree γ v _ (pfxVH p σ) _ $$ Hhalf Hown
    subst Hv
    imod (ghostVar_update_halves (pfxVH p (f σ)) γ (pfxVH p σ) (pfxVH p σ)) $$ Hhalf Hown
      with ⟨Hhalf, Hown⟩
    ihave %Hp := mono_list_auth_lb_valid (GF := GF) γh 1 σ.changes l0 $$ Hh Hl0
    have hpre : σ.changes <+: (f σ).changes := by rw [hnew]; exact List.prefix_append _ _
    have hpre' : l0 <+: σ.changes ∧ KVExt σ₀ σ ∧ PfxChOk p okp σ.changes ∧ kvRoom σ :=
      ⟨Hp.2, Hσok.1, fun cs hcs c hc hpc =>
        (Hok c).1 (Hσok.2 (p, γ) (List.mem_of_getElem? Hi') cs hcs c hc hpc), Hroom⟩
    imod (fupd_mask_subseteq (kvPfxCbE_sub s)) with Hclcb
    imod Hstep $$ %σ %hpre' Hh HW with ⟨Hh, HW, HQ⟩
    imod Hclcb with -
    ihave Hrest := viewsP_frame qs i σ (f σ) (viewsP_local Hap.right Hi hf σ) $$ Hrest
    ihave Hps := viewsQ_keep ps σ (f σ) (fun e he => hf.1 σ e.1 (Hap.across he (List.mem_of_getElem? Hi)).1
      (Hap.across he (List.mem_of_getElem? Hi)).2) $$ Hps
    have hnext : KVExt σ₀ (f σ) ∧ ∀ e ∈ ps ++ qs, PfxChOk e.1 (ok e.1) (f σ).changes := by
      refine ⟨⟨by rw [hc]; exact Hσok.1.1, by rw [hb]; exact Hσok.1.2.1,
        Hσok.1.2.2.trans hpre⟩, ?_⟩
      rw [hnew]
      exact pfxChOk_step (ps ++ qs) ok (ps.length + i) p γ Hap Hi' σ.changes new hloc
        (fun cs hcs c hc' => (Hok c).2 (hok σ new hnew cs hcs c hc')) Hσok.2
    imod Hcloses $$ [Hσ Hps Hown Hrest Hh] with -
    · inext; iexists (f σ); iframe Hσ Hps Hh
      isplitl [Hown Hrest]
      · iapply (viewsP_acc qs i p γ Hi (f σ)).2
        iframe Hown Hrest
      ipureintro; exact hnext
    imod Hclosew $$ [Hhalf HW] with -
    · inext; iexists (pfxVH p (f σ)); iframe Hhalf HW
    imodintro
    iexact HQ

/-- **An owner's persistent read update of the KV** (`kvPfxP_readAuH`'s, without receipts). -/
theorem kvPfxV_readAuH (γk : KVNames) (p : GoString) (γ : GName) (okp : mvcc.Change → Prop) (γh : GName)
    (σ₀ : KVState) (s : String) (hs : s ≠ "share")
    (W : PfxV → IProp GF) [hW : ∀ v, Timeless (W v)] (l0 : List (List mvcc.Change))
    (Q : KVState → IProp GF) :
    kvPfxHV γk p γ okp γh σ₀ ∗
      inv (client.kvClientN .@ s) iprop(∃ v, ghostVar γ (1 : Qp).half v ∗ W v) ∗
      monoListLbOwn γh l0 ∗
      □ (∀ σ, ⌜l0 <+: σ.changes ∧ KVExt σ₀ σ ∧ PfxChOk p okp σ.changes ∧ kvRoom σ⌝ -∗
        monoListAuthOwn γh 1 σ.changes -∗ W (pfxVH p σ) -∗ |={kvPfxCbE}=>
          (monoListAuthOwn γh 1 σ.changes ∗ W (pfxVH p σ) ∗ □ Q σ)) ⊢
    □ AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
      <{ etcdKV γk σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }> := by
  have Hm := client.kvClientN_mask
  have Hm2 := kvShareN_mask s hs
  iintro ⟨#Hpfx, #Hinv, #Hl0, #Hstep⟩
  iunfold kvPfxHV at Hpfx
  icases Hpfx with ⟨%ps, %qs, %i, %ok, %Hps, #Hsh⟩
  obtain ⟨Hap, Hi, Hok⟩ := Hps
  have Hi' : (ps ++ qs)[ps.length + i]? = some (p, γ) := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact Hi
  iunfold kvPfxInv at Hsh
  iintro !>
  iauintro
  unfold atomic_acc
  iinv Hinv with >Hw Hclosew
  icases Hw with ⟨%v, Hhalf, HW⟩
  iinv Hsh with >Hs Hcloses
  icases Hs with ⟨%σ, Hσ, Hps, Hviews, Hh, %Hσok⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hmask with -
    imod Hcloses $$ [Hσ Hps Hviews Hh] with -
    · inext; iexists σ; iframe Hσ Hps Hviews Hh; ipureintro; exact Hσok
    imod Hclosew $$ [Hhalf HW] with -
    · inext; iexists v; iframe Hhalf HW
    imodintro
    itrivial
  · iintro ⟨Hσ, %Hroom⟩
    imod Hmask with -
    ihave %Hp := mono_list_auth_lb_valid (GF := GF) γh 1 σ.changes l0 $$ Hh Hl0
    icases (viewsP_acc qs i p γ Hi σ).1 $$ Hviews with ⟨Hown, Hrest⟩
    ihave %Hv := ghostVar_agree γ v _ (pfxVH p σ) _ $$ Hhalf Hown
    subst Hv
    have hpre' : l0 <+: σ.changes ∧ KVExt σ₀ σ ∧ PfxChOk p okp σ.changes ∧ kvRoom σ :=
      ⟨Hp.2, Hσok.1, fun cs hcs c hc hpc =>
        (Hok c).1 (Hσok.2 (p, γ) (List.mem_of_getElem? Hi') cs hcs c hc hpc), Hroom⟩
    imod (fupd_mask_subseteq (kvPfxCbE_sub s)) with Hclcb
    imod Hstep $$ %σ %hpre' Hh HW with ⟨Hh, HW, #HQ⟩
    imod Hclcb with -
    imod Hcloses $$ [Hσ Hps Hown Hrest Hh] with -
    · inext; iexists σ; iframe Hσ Hps Hh
      isplitl [Hown Hrest]
      · iapply (viewsP_acc qs i p γ Hi σ).2
        iframe Hown Hrest
      ipureintro; exact Hσok
    imod Hclosew $$ [Hhalf HW] with -
    · inext; iexists (pfxVH p σ); iframe Hhalf HW
    imodintro
    iintro !>
    iexact HQ

end ghost

section seen
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [go_etcd_io.raft.v3.Assumptions]

theorem kvN_share_mask : (↑kvN : CoPset) ⊆ ⊤ \ ↑kvShareN := by
  intro x hx
  rw [Std.LawfulSet.mem_diff]
  refine ⟨CoPset.mem_full, fun h => ?_⟩
  have h2 := client.kvClientN_mask x (nclose_subseteq client.kvClientN "share" x h)
  rw [Std.LawfulSet.mem_diff] at h2
  exact h2.2 hx

/-- **What the shared KV's owners know of a past state** (#102 item 7, 2026-12-22): of a state `σ` the cluster's KV has
been in (`kvPast`: what a serializable get answers with), its changes a lower bound of the shared history, those under
the prefix `p` within its discipline `okp`. `σ` extends the start's `σ₀`, or, read before the share was allocated, `σ₀`
extends it. -/
theorem kvPfxV_past (γk : KVNames) (p : GoString) (γ : GName)
    (okp : mvcc.Change → Prop) (γh : GName) (σ₀ : KVState) (γr : ServerRaftNames) (σ : KVState) :
    ⊢ kvPfxHV (GF := GF) (Gg := hG.goose_globalGS) γk p γ okp γh σ₀ -∗ kvInv γr γk -∗ client.kvPast γk σ ={⊤}=∗
      monoListLbOwn γh σ.changes ∗ ⌜PfxChOk p okp σ.changes ∧ (KVExt σ₀ σ ∨ KVExt σ σ₀)⌝ := by
  iintro #Hpfx #Hkv #Hpast
  iunfold kvPfxHV at Hpfx
  icases Hpfx with ⟨%ps, %qs, %i, %ok, %Hps, #Hsh⟩
  obtain ⟨-, Hi, Hok⟩ := Hps
  have Hi' : (ps ++ qs)[ps.length + i]? = some (p, γ) := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact Hi
  iunfold kvPfxInv at Hsh
  iinv Hsh with >Hs Hcloses
  icases Hs with ⟨%σ', Hσ, Hps, Hviews, Hh, %Hσok⟩
  imod (client.kvPast_leM γr γk (⊤ \ ↑kvShareN) kvN_share_mask σ σ') $$ Hkv Hpast Hσ with ⟨Hσ, %Hle⟩
  ihave #Hl := monoListLbOwn_get γh 1 σ'.changes $$ Hh
  imod Hcloses $$ [Hσ Hps Hviews Hh] with -
  · inext; iexists σ'; iframe Hσ Hps Hviews Hh; ipureintro; exact Hσok
  imodintro
  obtain ⟨hc, hb, hp⟩ := Hle
  isplitl []
  · iapply (monoListLbOwn_le σ.changes hp) $$ Hl
  ipureintro
  refine ⟨pfxChOk_prefix hp fun cs hcs c hcc hk =>
    (Hok c).1 (Hσok.2 (p, γ) (List.mem_of_getElem? Hi') cs hcs c hcc hk), ?_⟩
  have h0 := Hσok.1
  rcases List.prefix_or_prefix_of_prefix h0.2.2 hp with h | h
  · exact Or.inl ⟨hc.trans h0.1, hb.trans h0.2.1, h⟩
  · exact Or.inr ⟨(hc.trans h0.1).symm, (hb.trans h0.2.1).symm, h⟩

/-- **The shared KV's state now**: one of the past, its changes a lower bound of the shared history. -/
theorem kvPfxV_pastNow (γk : KVNames) (p : GoString) (γ : GName) (okp : mvcc.Change → Prop) (γh : GName)
    (σ₀ : KVState) (γr : ServerRaftNames) :
    ⊢ kvPfxHV (GF := GF) γk p γ okp γh σ₀ -∗ kvInv γr γk ={⊤}=∗
      ∃ σ, monoListLbOwn γh σ.changes ∗ client.kvPast γk σ ∗ ⌜KVExt σ₀ σ⌝ := by
  iintro #Hpfx #Hkv
  iunfold kvPfxHV at Hpfx
  icases Hpfx with ⟨%ps, %qs, %i, %ok, -, #Hsh⟩
  iunfold kvPfxInv at Hsh
  iinv Hsh with >Hs Hcloses
  icases Hs with ⟨%σ, Hσ, Hps, Hviews, Hh, %Hσok⟩
  imod (client.kvPast_now γr γk (⊤ \ ↑kvShareN) kvN_share_mask σ) $$ Hkv Hσ with ⟨Hσ, #Hp⟩
  ihave #Hl := monoListLbOwn_get γh 1 σ.changes $$ Hh
  imod Hcloses $$ [Hσ Hps Hviews Hh] with -
  · inext; iexists σ; iframe Hσ Hps Hviews Hh; ipureintro; exact Hσok
  imodintro
  iexists σ
  iframe Hl Hp
  ipureintro; exact Hσok.1

/-- **An extension of the start whose changes are a lower bound of the history, beyond those of a past state, is a
past state.** -/
theorem kvPfxV_pastOf (γk : KVNames) (p : GoString) (γ : GName) (okp : mvcc.Change → Prop) (γh : GName)
    (σ₀ : KVState) (γr : ServerRaftNames) (σa σ : KVState) (ha : KVExt σ₀ σa) (hσ : KVExt σ₀ σ)
    (hp : σa.changes <+: σ.changes) :
    ⊢ kvPfxHV (GF := GF) γk p γ okp γh σ₀ -∗ kvInv γr γk -∗ client.kvPast γk σa -∗
      monoListLbOwn γh σ.changes ={⊤}=∗ client.kvPast γk σ := by
  iintro #Hpfx #Hkv #Hpa #Hl
  iunfold kvPfxHV at Hpfx
  icases Hpfx with ⟨%ps, %qs, %i, %ok, -, #Hsh⟩
  iunfold kvPfxInv at Hsh
  iinv Hsh with >Hs Hcloses
  icases Hs with ⟨%σ', Hσ, Hps, Hviews, Hh, %Hσok⟩
  ihave %Hpre := mono_list_auth_lb_valid (GF := GF) γh 1 σ'.changes σ.changes $$ Hh Hl
  imod (client.kvPast_between γr γk (⊤ \ ↑kvShareN) kvN_share_mask σa σ σ' (hσ.1.trans ha.1.symm) hp
    (hσ.2.1.trans Hσok.1.2.1.symm) Hpre.2) $$ Hkv Hpa Hσ with ⟨Hσ, #Hp⟩
  imod Hcloses $$ [Hσ Hps Hviews Hh] with -
  · inext; iexists σ'; iframe Hσ Hps Hviews Hh; ipureintro; exact Hσok
  imodintro
  iexact Hp

end seen

end etcd_dist
end EtcdGrove
end Perennial

end
