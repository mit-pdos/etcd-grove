/- Lean-first (no Rocq counterpart).

# The store orchestrator's seed phase (k8s-dist K12b-18, option (T) of K12b-17)

`RunStore.spec`'s two seed AUs (`storeOrchShare`) are built at boot over the shared KV's prefix share, so
the owner's half of the registry prefix's ghost variable must sit in an invariant before either seed fires
(`kvPfxP_au1HE`'s form), and must come out after both, for `kInvD`. This module makes that invariant
cancelable. Iris's `cinv` needs `CInvG GF`, which the deployment's `GF` does not have; its cancel needs only
fractions, so the token is a ghost variable `ghostVar γc q ()` and the invariant holds
`(∃ v, ghostVar γs ½ v ∗ W v) ∨ ghostVar γc 1 ()` (`seedInv`).

- `kvPfxP_au1HT`: `kvPfxP_au1HE` over that invariant, with a token fraction in the AU's private state
  (given back on abort, in the post on commit).
- `seedW`: the seed phase's record (which seeds fired, at which states, in which order, `seedRec`).
- `seedInv_cancel`: the whole token cancels the invariant and gives the owner's half with the record.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVPfxHist

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver etcd_dist

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The seed phase's invariant body**: the owner's half with its record `W`, or (cancelled) the whole token. -/
def seedInvBody (γ γc : GName) (W : PfxV → IProp GF) : IProp GF :=
  iprop((∃ v, ghostVar γ (1 : Qp).half v ∗ W v) ∨ ghostVar γc (1 : Qp) ())

instance seedInvBody_timeless (γ γc : GName) (W : PfxV → IProp GF) [∀ v, Timeless (W v)] :
    Timeless (seedInvBody (GF := GF) γ γc W) := by
  unfold seedInvBody; infer_instance

/-- The whole token excludes any other fraction of it. -/
theorem seedTok_excl (γc : GName) (q : Qp) :
    ⊢ ghostVar (GF := GF) γc (1 : Qp) () -∗ ghostVar γc q () -∗ False := by
  iintro H1 H2
  icases ghostVar_valid_2 γc () 1 () q $$ H1 H2 with %H
  exact absurd H.1 (by have := q.2; have : (1 : Qp).val = 1 := rfl; grind)

/-- **`kvPfxP_au1HE` over the cancelable seed invariant** (see the file header): the token fraction `q` is the
AU's private state, given back on abort and in the post on commit. -/
theorem kvPfxP_au1HT (E : CoPset) (hE : (↑client.kvClientN : CoPset) ⊆ E)
    (γk : KVNames) (p : GoString) (γ : GName) (okp : mvcc.Change → Prop) (γh : GName)
    (σ₀ : KVState) (s : String) (hs : s ≠ "share")
    (W : PfxV → IProp GF) [hW : ∀ v, Timeless (W v)] (l0 : List (List mvcc.Change))
    (γc : GName) (q : Qp)
    (f : KVState → KVState) (hf : PfxLocal p f)
    (hok : ∀ σ new, (f σ).changes = σ.changes ++ new → ∀ cs ∈ new, ∀ c ∈ cs, okp c)
    (h1 : ∀ σ, (f σ).rev ≤ σ.rev + 1)
    (Q : KVState → IProp GF) :
    kvPfxHP γk p γ okp γh σ₀ ∗
      inv (client.kvClientN .@ s) (seedInvBody γ γc W) ∗ ghostVar γc q () ∗
      monoListLbOwn γh l0 ∗ ⧗ 1 ∗
      (∀ σ, ⌜l0 <+: σ.changes ∧ KVExt σ₀ σ ∧ PfxChOk p okp σ.changes ∧ kvRoom σ ∧
          σ.rev - σ₀.rev + 1 < receiptBound GF⌝ -∗ ⧗ (σ.rev + 1 - (f σ).rev) -∗
        monoListAuthOwn γh 1 σ.changes -∗ W (pfxVH p σ) -∗ |={E \ ↑client.kvClientN}=>
          (monoListAuthOwn γh 1 (f σ).changes ∗ W (pfxVH p (f σ)) ∗ Q σ)) ⊢
    AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ E, ∅
      <{ etcdKV γk (f σ) ∗ ⌜kvRoom σ⌝, COMM iprop(ghostVar γc q () ∗ Q σ) }> := by
  have Hm := hE
  have Hm2 := kvShareN_maskE E hE s hs
  iintro ⟨#Hpfx, #Hinv, Htok, #Hl0, Hr1, Hstep⟩
  iunfold kvPfxHP at Hpfx
  icases Hpfx with ⟨%ps, %i, %ok, %Hps, #Hsh⟩
  obtain ⟨Hap, Hi, Hok⟩ := Hps
  iunfold kvPfxInvP at Hsh
  iauintro
  unfold atomic_acc
  iinv Hinv with >Hw Hclosew
  iunfold seedInvBody at Hw
  icases Hw with (⟨%v, Hhalf, HW⟩ | Hfull)
  rotate_left
  · iexfalso
    iapply seedTok_excl γc q $$ Hfull Htok
  iinv Hsh with >Hs Hcloses
  icases Hs with ⟨%σ, Hσ, Hviews, Hh, Hrc, %Hσok⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hmask with -
    imod Hcloses $$ [Hσ Hviews Hh Hrc] with -
    · inext; iexists σ; iframe Hσ Hviews Hh Hrc; ipureintro; exact Hσok
    imod Hclosew $$ [Hhalf HW] with -
    · inext; iunfold seedInvBody; ileft; iexists v; iframe Hhalf HW
    imodintro
    iframe Hr1 Htok
    itrivial
  · iintro ⟨Hσ, %Hroom⟩
    imod Hmask with -
    ihave Hrc := (receipt_add (GF := GF) (σ.rev - σ₀.rev) 1).2 $$ [Hrc Hr1]
    · iframe Hrc Hr1
    ihave ⟨Hrc, %Hrb⟩ := persistent_entails_left (receipt_lt (GF := GF) _) $$ Hrc
    obtain ⟨hc, hb, new, hnew, hloc⟩ := hf.2 σ
    icases (viewsP_acc ps i p γ Hi σ).1 $$ Hviews with ⟨Hown, Hrest⟩
    ihave %Hv := ghostVar_agree γ v _ (pfxVH p σ) _ $$ Hhalf Hown
    subst Hv
    imod (ghostVar_update_halves (pfxVH p (f σ)) γ (pfxVH p σ) (pfxVH p σ)) $$ Hhalf Hown
      with ⟨Hhalf, Hown⟩
    ihave %Hp := mono_list_auth_lb_valid (GF := GF) γh 1 σ.changes l0 $$ Hh Hl0
    have hpre : σ.changes <+: (f σ).changes := by rw [hnew]; exact List.prefix_append _ _
    have hpre' : l0 <+: σ.changes ∧ KVExt σ₀ σ ∧ PfxChOk p okp σ.changes ∧ kvRoom σ ∧
        σ.rev - σ₀.rev + 1 < receiptBound GF :=
      ⟨Hp.2, Hσok.1, fun cs hcs c hc hpc =>
        (Hok c).1 (Hσok.2 (p, γ) (List.mem_of_getElem? Hi) cs hcs c hc hpc), Hroom, Hrb⟩
    imod (fupd_mask_subseteq (kvPfxCbE_subE E s)) with Hclcb
    have hfr : σ.rev ≤ (f σ).rev := by
      have := congrArg List.length hnew; simp only [KVState.rev, hc, List.length_append] at this ⊢; omega
    have hsplit : σ.rev - σ₀.rev + 1 = ((f σ).rev - σ₀.rev) + (σ.rev + 1 - (f σ).rev) := by
      have := h1 σ; have := Hσok.1.rev_le; omega
    ihave ⟨Hrc, Hsur⟩ := (receipt_add (GF := GF) ((f σ).rev - σ₀.rev) (σ.rev + 1 - (f σ).rev)).1 $$ [Hrc]
    · rw [← hsplit]; iexact Hrc
    imod Hstep $$ %σ %hpre' Hsur Hh HW with ⟨Hh, HW, HQ⟩
    imod Hclcb with -
    ihave Hrest := viewsP_frame ps i σ (f σ) (viewsP_local Hap Hi hf σ) $$ Hrest
    have hnext : KVExt σ₀ (f σ) ∧ ∀ e ∈ ps, PfxChOk e.1 (ok e.1) (f σ).changes := by
      refine ⟨⟨by rw [hc]; exact Hσok.1.1, by rw [hb]; exact Hσok.1.2.1,
        Hσok.1.2.2.trans hpre⟩, ?_⟩
      rw [hnew]
      exact pfxChOk_step ps ok i p γ Hap Hi σ.changes new hloc
        (fun cs hcs c hc' => (Hok c).2 (hok σ new hnew cs hcs c hc')) Hσok.2
    imod Hcloses $$ [Hσ Hown Hrest Hh Hrc] with -
    · inext; iexists (f σ); iframe Hσ Hh Hrc
      isplitl [Hown Hrest]
      · iapply (viewsP_acc ps i p γ Hi (f σ)).2
        iframe Hown Hrest
      ipureintro; exact hnext
    imod Hclosew $$ [Hhalf HW] with -
    · inext; iunfold seedInvBody; ileft; iexists (pfxVH p (f σ)); iframe Hhalf HW
    imodintro
    iframe Htok HQ

/-- **Cancelling the seed invariant**: the whole token gives the owner's half and the record back. -/
theorem seedInv_cancel (E : CoPset) (N : Namespace) (hN : (↑N : CoPset) ⊆ E)
    (γ γc : GName) (W : PfxV → IProp GF) [∀ v, Timeless (W v)] :
    inv N (seedInvBody γ γc W) ∗ ghostVar γc (1 : Qp) () ⊢
      |={E}=> ∃ v, ghostVar γ (1 : Qp).half v ∗ W v := by
  iintro ⟨#Hinv, Htok⟩
  iinv Hinv with >Hw Hclose
  iunfold seedInvBody at Hw
  icases Hw with (⟨%v, Hhalf, HW⟩ | Hfull)
  · imod Hclose $$ [Htok] with -
    · inext; iunfold seedInvBody; iright; iexact Htok
    imodintro
    iexists v
    iframe Hhalf HW
  · iexfalso
    iapply seedTok_excl γc 1 $$ Hfull Htok

/-- **Allocating the seed invariant** from the owner's half and an initial record. -/
theorem seedInv_alloc (E : CoPset) (N : Namespace) (γ : GName) (W : PfxV → IProp GF) (v : PfxV) :
    ghostVar γ (1 : Qp).half v ∗ W v ⊢
      |={E}=> ∃ γc, inv N (seedInvBody γ γc W) ∗ ghostVar γc (1 : Qp).half () ∗
        ghostVar γc (1 : Qp).half () := by
  iintro ⟨Hhalf, HW⟩
  imod (ghostVar_alloc (GF := GF) ()) with ⟨%γc, Htok⟩
  imod (inv_alloc N E (seedInvBody γ γc W)) $$ [Hhalf HW] with #Hinv
  · inext; iunfold seedInvBody; ileft; iexists v; iframe Hhalf HW
  imodintro
  iexists γc
  iframe Hinv
  iapply (ghostVar_split_half γc 1 ()).1 $$ Htok

end ghost

end k8s_dist
end EtcdGrove
end Perennial

end
