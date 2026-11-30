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

section pure
variable [GooseExts]

/-- **The seed phase's record, pure** (see the file header): which of the two seeds fired (`oA`, `oB`: the
state each fired at), in which order (the first's post-state's changes a prefix of the second's state's), and
the owner's view `v` of the prefix `p` after the last; the start's state `σ₀`. -/
def seedRec (p : GoString) (σ₀ : KVState) (fA fB : KVState → KVState) (v : PfxV) :
    Option KVState → Option KVState → Prop
  | none, none => v = pfxVH p σ₀
  | some a, none => KVExt σ₀ a ∧ pfxVH p a = pfxVH p σ₀ ∧ v = pfxVH p (fA a)
  | none, some b => KVExt σ₀ b ∧ pfxVH p b = pfxVH p σ₀ ∧ v = pfxVH p (fB b)
  | some a, some b => KVExt σ₀ a ∧ KVExt σ₀ b ∧
      ((pfxVH p a = pfxVH p σ₀ ∧ (fA a).changes <+: b.changes ∧ pfxVH p b = pfxVH p (fA a) ∧
          v = pfxVH p (fB b)) ∨
       (pfxVH p b = pfxVH p σ₀ ∧ (fB b).changes <+: a.changes ∧ pfxVH p a = pfxVH p (fB b) ∧
          v = pfxVH p (fA a)))

theorem seedRec_swap {p : GoString} {σ₀ : KVState} {fA fB : KVState → KVState} {v : PfxV}
    {oA oB : Option KVState} (h : seedRec p σ₀ fA fB v oA oB) : seedRec p σ₀ fB fA v oB oA := by
  cases oA <;> cases oB <;> simp only [seedRec] at h ⊢
  · exact h
  · exact h
  · exact h
  · exact ⟨h.2.1, h.1, h.2.2.symm⟩

/-- **The first seed fires** at `σ`, the second fired (if it did) before. -/
theorem seedRec_step {p : GoString} {σ₀ : KVState} {f1 f2 : KVState → KVState} {σ : KVState}
    {o2 : Option KVState} (h : seedRec p σ₀ f1 f2 (pfxVH p σ) none o2) (hσ : KVExt σ₀ σ)
    (h2 : ∀ b, o2 = some b → (f2 b).changes <+: σ.changes) :
    seedRec p σ₀ f1 f2 (pfxVH p (f1 σ)) (some σ) o2 := by
  cases o2 with
  | none => exact ⟨hσ, h, rfl⟩
  | some b =>
    simp only [seedRec] at h
    exact ⟨hσ, h.1, Or.inr ⟨h.2.1, h2 b rfl, h.2.2, rfl⟩⟩

/-- **After both seeds, in revision order** (`a` first): the owner's view is the second's post-state's. -/
theorem seedRec_final {p : GoString} {σ₀ : KVState} {fA fB : KVState → KVState} {v : PfxV}
    {a b : KVState} (h : seedRec p σ₀ fA fB v (some a) (some b)) (hab : a.rev < b.rev)
    (hfB : b.changes <+: (fB b).changes) :
    pfxVH p a = pfxVH p σ₀ ∧ (fA a).changes <+: b.changes ∧ pfxVH p b = pfxVH p (fA a) ∧
      v = pfxVH p (fB b) := by
  simp only [seedRec] at h
  obtain ⟨ha, hb, h | h⟩ := h
  · exact h
  · exfalso
    have hl := (hfB.trans h.2.1).length_le
    rw [ha.rev_eq, hb.rev_eq] at hab
    omega

end pure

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

/-- A seed's post-state's changes, as a lower bound of the history, once it fired. -/
def lbOpt (γh : GName) (f : KVState → KVState) : Option KVState → IProp GF
  | none => iprop(True)
  | some a => monoListLbOwn γh (f a).changes

instance lbOpt_timeless (γh : GName) (f : KVState → KVState) (o : Option KVState) :
    Timeless (lbOpt (GF := GF) γh f o) := by
  cases o <;> unfold lbOpt <;> infer_instance

instance lbOpt_persistent (γh : GName) (f : KVState → KVState) (o : Option KVState) :
    Persistent (lbOpt (GF := GF) γh f o) := by
  cases o <;> unfold lbOpt <;> infer_instance

/-- A fired seed's lower bound is a prefix of the history. -/
theorem lbOpt_prefix (γh : GName) (f : KVState → KVState) (o : Option KVState)
    (l : List (List mvcc.Change)) :
    ⊢ monoListAuthOwn (GF := GF) γh 1 l -∗ lbOpt γh f o -∗ ⌜∀ b, o = some b → (f b).changes <+: l⌝ := by
  iintro Hh Hl
  cases o with
  | none => ipureintro; intro b hb; cases hb
  | some a =>
    iunfold lbOpt at Hl
    ihave %Hp := mono_list_auth_lb_valid (GF := GF) γh 1 l _ $$ Hh Hl
    ipureintro; intro b hb; cases hb; exact Hp.2

/-- **The seed phase's record** (the seed invariant's `W`): each seed's flag's half (the other half in its
AU, then its post), the fired seeds' lower bounds of the history, and `seedRec`. -/
def seedW (γA γB γh : GName) (fA fB : KVState → KVState) (p : GoString) (σ₀ : KVState) (v : PfxV) :
    IProp GF :=
  iprop(∃ oA oB : Option KVState, ghostVar γA (1 : Qp).half oA ∗ ghostVar γB (1 : Qp).half oB ∗
    lbOpt γh fA oA ∗ lbOpt γh fB oB ∗ ⌜seedRec p σ₀ fA fB v oA oB⌝)

instance seedW_timeless (γA γB γh : GName) (fA fB : KVState → KVState) (p : GoString) (σ₀ : KVState)
    (v : PfxV) : Timeless (seedW (GF := GF) γA γB γh fA fB p σ₀ v) := by
  unfold seedW; infer_instance

theorem seedW_swap (γA γB γh : GName) (fA fB : KVState → KVState) (p : GoString) (σ₀ : KVState)
    (v : PfxV) : seedW (GF := GF) γA γB γh fA fB p σ₀ v ⊢ seedW γB γA γh fB fA p σ₀ v := by
  iintro H
  iunfold seedW at H
  iunfold seedW
  icases H with ⟨%oA, %oB, HA, HB, #HlA, #HlB, %Hr⟩
  iexists oB, oA
  iframe HA HB HlA HlB
  ipureintro; exact seedRec_swap Hr

/-- **The seed record at the start**: both flags at `none` (one half each in the record, the other halves for
the AUs), the view at the start's state. -/
theorem seedW_init (γh : GName) (fA fB : KVState → KVState) (p : GoString) (σ₀ : KVState) :
    ⊢ |==> ∃ γA γB : GName, seedW (GF := GF) γA γB γh fA fB p σ₀ (pfxVH p σ₀) ∗
      ghostVar γA (1 : Qp).half (none : Option KVState) ∗ ghostVar γB (1 : Qp).half (none : Option KVState) := by
  imod (ghostVar_alloc (GF := GF) (none : Option KVState)) with ⟨%γA, HA⟩
  imod (ghostVar_alloc (GF := GF) (none : Option KVState)) with ⟨%γB, HB⟩
  ihave ⟨HA1, HA2⟩ := (ghostVar_split_half (GF := GF) γA 1 (none : Option KVState)).1 $$ HA
  ihave ⟨HB1, HB2⟩ := (ghostVar_split_half (GF := GF) γB 1 (none : Option KVState)).1 $$ HB
  imodintro
  iexists γA, γB
  iframe HA2 HB2
  iunfold seedW
  iexists none, none
  iframe HA1 HB1
  isplit
  · iunfold lbOpt; ipureintro; trivial
  isplit
  · iunfold lbOpt; ipureintro; trivial
  · ipureintro; rfl

/-- **A seed's post** (`storeOrchShare`'s `Q`, but the token): its flag at the state it fired at, its
post-state's changes in the history, and the pure facts of the firing (the revision bound). -/
def seedQ (γ1 γh : GName) (f : KVState → KVState) (σ₀ σ : KVState) : IProp GF :=
  iprop(ghostVar γ1 (1 : Qp).half (some σ) ∗ monoListLbOwn γh (f σ).changes ∗
    ⌜KVExt σ₀ σ ∧ kvRoom σ ∧ σ.rev - σ₀.rev + 1 < receiptBound GF⌝)

/-- **The first seed's step** (`kvPfxP_au1HT`'s step, at `W := seedW`). -/
theorem seedStep (E' : CoPset) (γ1 γ2 γh : GName) (f1 f2 : KVState → KVState) (p : GoString)
    (σ₀ : KVState) (okp : mvcc.Change → Prop) (l0 : List (List mvcc.Change))
    (hf1 : ∀ σ, σ.changes <+: (f1 σ).changes) (σ : KVState) :
    ghostVar (GF := GF) γ1 (1 : Qp).half (none : Option KVState) ⊢
      ⌜l0 <+: σ.changes ∧ KVExt σ₀ σ ∧ PfxChOk p okp σ.changes ∧ kvRoom σ ∧
          σ.rev - σ₀.rev + 1 < receiptBound GF⌝ -∗ ⧗ (σ.rev + 1 - (f1 σ).rev) -∗
        monoListAuthOwn γh 1 σ.changes -∗ seedW γ1 γ2 γh f1 f2 p σ₀ (pfxVH p σ) -∗ |={E'}=>
          (monoListAuthOwn γh 1 (f1 σ).changes ∗ seedW γ1 γ2 γh f1 f2 p σ₀ (pfxVH p (f1 σ)) ∗
            seedQ γ1 γh f1 σ₀ σ) := by
  iintro Hmine %Hpre _ Hh HW
  iunfold seedW at HW
  iunfold seedW
  icases HW with ⟨%o1, %o2, H1, H2, _, #Hl2, %Hr⟩
  ihave %Ho1 := ghostVar_agree γ1 _ _ o1 _ $$ Hmine H1
  subst Ho1
  ihave %h2 := lbOpt_prefix γh f2 o2 σ.changes $$ Hh Hl2
  imod (ghostVar_update_halves (some σ) γ1 (none : Option KVState) none) $$ Hmine H1 with ⟨Hmine, H1⟩
  imod (monoListAuthOwn_update (f1 σ).changes (hf1 σ)) $$ Hh with ⟨Hh, #Hlb⟩
  imodintro
  iframe Hh
  isplitl [H1 H2]
  · iexists (some σ), o2
    iframe H1 H2 Hl2
    isplit
    · iunfold lbOpt; iexact Hlb
    · ipureintro; exact seedRec_step Hr Hpre.2.1 h2
  · iunfold seedQ
    iframe Hmine Hlb
    ipureintro; exact ⟨Hpre.2.1, Hpre.2.2.2.1, Hpre.2.2.2.2⟩

/-- **The second seed's step**: `seedStep` through `seedW_swap`. -/
theorem seedStepB (E' : CoPset) (γA γB γh : GName) (fA fB : KVState → KVState) (p : GoString)
    (σ₀ : KVState) (okp : mvcc.Change → Prop) (l0 : List (List mvcc.Change))
    (hfB : ∀ σ, σ.changes <+: (fB σ).changes) (σ : KVState) :
    ghostVar (GF := GF) γB (1 : Qp).half (none : Option KVState) ⊢
      ⌜l0 <+: σ.changes ∧ KVExt σ₀ σ ∧ PfxChOk p okp σ.changes ∧ kvRoom σ ∧
          σ.rev - σ₀.rev + 1 < receiptBound GF⌝ -∗ ⧗ (σ.rev + 1 - (fB σ).rev) -∗
        monoListAuthOwn γh 1 σ.changes -∗ seedW γA γB γh fA fB p σ₀ (pfxVH p σ) -∗ |={E'}=>
          (monoListAuthOwn γh 1 (fB σ).changes ∗ seedW γA γB γh fA fB p σ₀ (pfxVH p (fB σ)) ∗
            seedQ γB γh fB σ₀ σ) := by
  iintro Hmine %Hpre Hr Hh HW
  ihave HW := seedW_swap γA γB γh fA fB p σ₀ _ $$ HW
  imod seedStep E' γB γA γh fB fA p σ₀ okp l0 hfB σ $$ Hmine %Hpre Hr Hh HW with ⟨Hh, HW, HQ⟩
  ihave HW := seedW_swap γB γA γh fB fA p σ₀ _ $$ HW
  imodintro
  iframe Hh HW HQ

/-- **The seed AUs** (`storeOrchShare`'s, over the seed invariant): seed `A` (`b = true`) or `B`. -/
theorem seedAU (b : Bool) (E : CoPset) (hE : (↑client.kvClientN : CoPset) ⊆ E)
    (γk : KVNames) (p : GoString) (γ : GName) (okp : mvcc.Change → Prop) (γh : GName)
    (σ₀ : KVState) (s : String) (hs : s ≠ "share") (l0 : List (List mvcc.Change))
    (γc γA γB : GName) (fA fB : KVState → KVState)
    (hf : PfxLocal p (if b then fA else fB))
    (hok : ∀ σ new, ((if b then fA else fB) σ).changes = σ.changes ++ new → ∀ cs ∈ new, ∀ c ∈ cs, okp c)
    (h1 : ∀ σ, ((if b then fA else fB) σ).rev ≤ σ.rev + 1)
    (hfA : ∀ σ, σ.changes <+: (fA σ).changes) (hfB : ∀ σ, σ.changes <+: (fB σ).changes) :
    kvPfxHP γk p γ okp γh σ₀ ∗
      inv (client.kvClientN .@ s) (seedInvBody γ γc (seedW γA γB γh fA fB p σ₀)) ∗
      ghostVar γc (1 : Qp).half () ∗ ghostVar (GF := GF) (if b then γA else γB) (1 : Qp).half (none : Option KVState) ∗
      monoListLbOwn γh l0 ∗ ⧗ 1 ⊢
    AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ E, ∅
      <{ etcdKV γk ((if b then fA else fB) σ) ∗ ⌜kvRoom σ⌝,
         COMM iprop(ghostVar γc (1 : Qp).half () ∗
           seedQ (if b then γA else γB) γh (if b then fA else fB) σ₀ σ) }> := by
  have hstep : ∀ σ, ghostVar (GF := GF) (if b then γA else γB) (1 : Qp).half (none : Option KVState) ⊢
      ⌜l0 <+: σ.changes ∧ KVExt σ₀ σ ∧ PfxChOk p okp σ.changes ∧ kvRoom σ ∧
          σ.rev - σ₀.rev + 1 < receiptBound GF⌝ -∗ ⧗ (σ.rev + 1 - ((if b then fA else fB) σ).rev) -∗
        monoListAuthOwn γh 1 σ.changes -∗ seedW γA γB γh fA fB p σ₀ (pfxVH p σ) -∗
        |={E \ ↑client.kvClientN}=>
          (monoListAuthOwn γh 1 ((if b then fA else fB) σ).changes ∗
            seedW γA γB γh fA fB p σ₀ (pfxVH p ((if b then fA else fB) σ)) ∗
            seedQ (if b then γA else γB) γh (if b then fA else fB) σ₀ σ) := by
    intro σ
    cases b
    · exact seedStepB _ γA γB γh fA fB p σ₀ okp l0 hfB σ
    · exact seedStep _ γA γB γh fA fB p σ₀ okp l0 hfA σ
  iintro ⟨#Hpfx, #Hinv, Htok, Hmine, #Hl0, Hr1⟩
  iapply (kvPfxP_au1HT E hE γk p γ okp γh σ₀ s hs (seedW γA γB γh fA fB p σ₀) l0 γc (1 : Qp).half
    _ hf hok h1)
  iframe Hpfx Hinv Htok Hl0 Hr1
  iintro %σ
  iapply hstep σ $$ Hmine

/-- **The seed phase's end** (`storeOrchShare`'s wand): both seeds' token halves cancel the invariant; with
the seeds in revision order, the owner's half is at the second's post-state and the record says what the
prefix's view was at each seed. -/
theorem seedInv_end (E : CoPset) (N : Namespace) (hN : (↑N : CoPset) ⊆ E)
    (γ γc γA γB γh : GName) (fA fB : KVState → KVState) (p : GoString) (σ₀ σ1 σ2 : KVState)
    (h12 : σ1.rev < σ2.rev) (hfB : σ2.changes <+: (fB σ2).changes) :
    inv N (seedInvBody γ γc (seedW γA γB γh fA fB p σ₀)) ∗
      ghostVar (GF := GF) γc (1 : Qp).half () ∗ ghostVar γc (1 : Qp).half () ∗
      ghostVar γA (1 : Qp).half (some σ1) ∗ ghostVar γB (1 : Qp).half (some σ2) ⊢
    |={E}=> ghostVar γ (1 : Qp).half (pfxVH p (fB σ2)) ∗
      ⌜pfxVH p σ1 = pfxVH p σ₀ ∧ (fA σ1).changes <+: σ2.changes ∧ pfxVH p σ2 = pfxVH p (fA σ1)⌝ := by
  iintro ⟨#Hinv, Ht1, Ht2, HA, HB⟩
  ihave Ht := (ghostVar_split_half (GF := GF) γc 1 ()).2 $$ [Ht1 Ht2]
  · iframe Ht1 Ht2
  imod seedInv_cancel E N hN γ γc (seedW γA γB γh fA fB p σ₀) $$ [Hinv Ht] with ⟨%v, Hhalf, HW⟩
  · iframe Hinv Ht
  iunfold seedW at HW
  icases HW with ⟨%oA, %oB, HA', HB', -, -, %Hr⟩
  ihave %HoA := ghostVar_agree γA _ _ oA _ $$ HA HA'
  ihave %HoB := ghostVar_agree γB _ _ oB _ $$ HB HB'
  subst HoA HoB
  obtain ⟨h1, h2, h3, h4⟩ := seedRec_final Hr h12 hfB
  subst h4
  imodintro
  iframe Hhalf
  ipureintro; exact ⟨h1, h2, h3⟩

end ghost

end k8s_dist
end EtcdGrove
end Perennial

end
