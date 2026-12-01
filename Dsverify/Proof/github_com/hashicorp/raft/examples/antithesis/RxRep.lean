/-
Lean-first (no Rocq counterpart).

# #68 H2b: the reply reports (`rxRep`) at the deployment's choices (helper hh, 2026-12-01;
`notes/hraft-antithesis-h2-refinement.md` §12.6, over §11 I1/I2, §12.0 D1-D3, FC1, FC2)

The response cases of the reply obligations (`RxLaws.lean`'s `aeRepH`, `rvRepH`), proved at the reply freeze:

* **the frozen image** (`ant_viewImg`): at the reply's report the open answered entry's record `im` agrees with the
  image on `ub`, `log`, `vterm`, `sc` (`SlotOk.frz`), and the image is the view's stores (`ImgD`): the view's `dur` is
  `im`'s, which `respFreshImg` describes;
* **the commit reasons** of the commit `c` read (`cidxProv`): `0`; a follower commit (FC1's `cidxFol` names `done …
  γc`): of this flight (`γc` the cell's), covered by the request, or of an earlier one, whose closed entry's record
  (D3, with FC2's bound `aeLow m ≤ c'`) gives `Tok.cidx c'` (`ant_repRec`); a leader commit (mx's `matchJ_acks`,
  `ledCommit_get`; rb's `lateCommit_or_covered` with the wire's `aePrev`); a boot's is refuted;
* **the report** (`antV_reportLF`: `antV_reportL` with the view's flight pin lent, which gives `v.flight` for
  `accOk_replyAppendOk`), then the flight's end (`ant_endRep`, D3's record).

Left open (§12.6 rows R7, R9, R11): an append's success reply to a heartbeat-shaped request (`AeHbAckH`), an append's
failure reply with a leader commit not yet reported (`sim_replyAppendFailMoved.law`), the pre-vote replies (`pvRepH`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.RxLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerApply
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Proto.LateCommit

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open Iris Iris.BI HraftCheck HraftSim HraftCollect HraftTrace
open github_com.hashicorp.raft github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.gprot (GNames Img)

/-! ## Pure: commit tokens, acceptance with stronger tokens -/

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- A node's commit token at `0` holds in every related checker state (`commitOk`: a commit index is a natural). -/
theorem tok_cidx0 {cfg : HraftCheck.Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    {i : SID} (hi : i ∈ σ.srvs) : TokOk S (.cidx (nameOf i) ((0 : Nat) : Int)) := by
  obtain ⟨k, hk, -, -, hpos⟩ := hS.node hi
  show S.commitIndex[posN S (nameOf i)]! ≥ ((0 : Nat) : Int)
  rw [hpos]
  obtain ⟨c, hc, -⟩ := hS.com.commitOk i hi k hk.1
  rw [List.getElem!_eq_getElem?_getD, hc]
  simp

/-- A commit token is one of every lower commit. -/
theorem tok_cidx_mono {S : State} {n : Str} {c c' : Int} (h : c ≤ c') (ht : TokOk S (.cidx n c')) :
    TokOk S (.cidx n c) := by
  have : S.commitIndex[posN S n]! ≥ c' := ht
  show S.commitIndex[posN S n]! ≥ c
  omega

/-- **A report's acceptance from stronger tokens**: tokens `toks'` that give `toks` in every related state. -/
theorem AccOk.toks_imp {cfg : HraftCheck.Config} {i : SID} {v : NodeV} {ev : Event} {v' : NodeV} {toks toks' nt : List Tok}
    {A : PState → Prop} (h : AccOk cfg i v ev v' toks nt A)
    (himp : ∀ S σ V, Sim cfg S σ V → i ∈ σ.srvs → (∀ t ∈ toks', TokOk S t) → ∀ t ∈ toks, TokOk S t) :
    AccOk cfg i v ev v' toks' nt A :=
  fun S σ V hS hP hR hi hV ht hA => h S σ V hS hP hR hi hV (himp S σ V hS hi ht) hA

/-- (helper hh) The follower's log agrees with the leader log of the request's term `T` up to its last index, the
request valid at `T` and its previous entry and entries matched in the follower's log (`ae_agree`, at any term). -/
theorem ae_agreeT (σ : PState) (hP : PInv σ) (i : SID) (hi : i ∈ σ.srvs) (T prev pt : Nat) (ents : RLog) (lci : Nat)
    (hae : AEok σ T prev pt ents lci) (hpm : prevMatch (σ.log i) prev pt)
    (hm : matchedUpTo (σ.log i) prev ents ents.length) :
    agree (σ.log i) (σ.llog T) (prev + ents.length) := by
  have hLo := hP.2.2.1
  have hlen : prev + ents.length ≤ (σ.log i).length := by
    rcases Nat.eq_zero_or_pos ents.length with h0 | h0
    · rcases hpm with hp | ⟨hp, _⟩ <;> omega
    · have := (hm.2 (ents.length - 1) (by omega)).1
      omega
  by_cases hz : prev + ents.length = 0
  · rw [hz]; exact agree_zero _ _
  have hnT : prev + ents.length ≤ (σ.llog T).length := hae.2.1
  apply LMok_agree (hLo.1 i hi).1 (hLo.2.1 _) (by omega) hlen hnT
  rcases Nat.eq_zero_or_pos ents.length with h0 | h0
  · rw [h0]
    rcases hpm with hp | ⟨_, hp⟩
    · omega
    · simp only [Nat.add_zero]
      rw [hp, hae.2.2.2.1 (by omega)]
  · obtain ⟨j', hj'⟩ : ∃ j', ents.length = j' + 1 := ⟨ents.length - 1, by omega⟩
    obtain ⟨_, ht⟩ := hm.2 j' (by omega)
    have e : prev + 1 + j' = prev + (j' + 1) := by omega
    rw [e] at ht
    rw [hj', ht, ae_slice_term hae (by omega) (by omega)]

end pure

/-! ## The frozen image and the closed entries' records -/

section frozen
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

instance repB_persistent (γ : AntNames) (i : SID) (x : RepV) : Persistent (repB (GF := GF) γ i x) := by
  rcases x with ⟨c, _ | T⟩ <;> (unfold repB; infer_instance)

theorem repB_cidx (γ : AntNames) (i : SID) (c T : Nat) :
    repB (GF := GF) γ i (c, some T) ⊢ tokF γ (.cidx (nameOf i) (c : Int)) := by
  unfold repB
  iintro ⟨H, -⟩
  iexact H

/-- (helper hh, rows I1/I2) **The view at the reply's report, frozen**: holding the cell at the open entry `γi` and its
answer's record `y`, the view's stores are the record's image's fields (`SlotOk.frz` and `ImgD`). -/
theorem ant_viewImg (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (v : NodeV) (γi : SpscNames) (y : NetMsg × Bool × Nat × Img) :
    antInv ac ∗ viewH ac.γ i v ∗ cellH ac.γ i (some γi) ∗ γi ↪[ac.γ.fd i]□ y ⊢
    |={⊤}=> viewH ac.γ i v ∗ cellH ac.γ i (some γi) ∗ ⌜v.dur.term = y.2.2.2.ub ∧ v.dur.log = y.2.2.2.log ∧
      v.dur.vterm = y.2.2.2.vterm ∧ v.dur.vcand = y.2.2.2.sc⌝ := by
  iintro ⟨#Hinv, Hv, Hcs, #Hy⟩
  unfold antInv
  imod inv_acc_timeless (show (↑antN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hinv with ⟨HX, Hclose⟩
  unfold antBody
  icases HX with ⟨%X, HX⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, #Hlb, Hl, Hnodes⟩ := (antAt_lk ac γa hlk X).1 $$ HX
  unfold lkC
  icases Hl with ⟨%M, HM, %hM, Harm⟩
  have hi : i ∈ ac.ids := List.mem_of_getElem? hik
  ihave ⟨Hk, Hrest⟩ := BigSepL.bigSepL_lookup_acc_impl (Φ := nodeAt (GF := GF) ac X) hik $$ Hnodes
  ihave ⟨%x, %hx, Hk⟩ := nodeAt_open ac X k i $$ Hk
  iunfold nodeInv at Hk
  icases Hk with ⟨%n, %r, %w, %Rm, Hs, Ht, Hr, Hvi, %hn, Hcs'⟩
  unfold viewH
  ihave %hvv := ghostVar_agree _ _ _ _ _ $$ Hvi Hv
  ihave ⟨Hsi, Hscl⟩ := sids_acc ac.ids hp.2.2.2.1 i hi (fun j => srvSlot (GF := GF) ac.γ γa j (M j)) $$ Harm
  iunfold srvSlot at Hsi
  icases Hsi with ⟨%a, %Md, %kc, %F, %FD, %EE, %o, Ha, Hdep, HMd, Hmd, HF, HFD, Hc, Hfrt, HE, Hx, %hok⟩
  ihave ⟨%ho, Hc, Hcs⟩ := cellH_agree ac.γ i o (some γi) $$ [Hc Hcs]
  · iframe Hc Hcs
  subst ho
  icombine Hy HFD gives %hy
  have hfz := (hok.frz γi y rfl hy).1
  ihave Hsi : srvSlot ac.γ γa i (M i) $$ [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hx]
  · unfold srvSlot
    iexists a, Md, kc, F, FD, EE, some γi
    iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hx
    ipureintro; exact hok
  ihave Harm := Hscl $$ %(fun j => srvSlot (GF := GF) ac.γ γa j (M j)) %(fun _ _ => rfl) Hsi
  ihave Hk : nodeAt ac X k i $$ [Hs Ht Hr Hvi Hcs']
  · unfold nodeAt nodeInv viewH
    iexists x
    isplitr; · ipureintro; exact hx
    iexists n, r, w, Rm
    iframe Hs Ht Hr Hvi Hcs'
    ipureintro; exact hn
  ihave #Hf := nodes_frame (GF := GF) ac X X k i hik hp.2.2.2.1 (fun _ _ => rfl) (fun _ _ => rfl) rfl
  ihave Hnodes := Hrest $$ %(nodeAt (GF := GF) ac X) Hf Hk
  imod Hclose $$ [Hcoll Htok Hcp Hall Hlb HM Harm Hnodes] with -
  · iexists X
    iapply (antAt_lk ac γa hlk X).2
    iframe Hcoll Htok Hcp Hall Hlb Hnodes
    isplitr; · ipureintro; exact hp
    unfold lkC
    iexists M
    iframe HM Harm
    ipureintro; exact hM
  imodintro
  iframe Hv Hcs
  ipureintro
  have hd := (hM i hi).2
  unfold ImgD durs at hd
  rw [hvv] at hd
  obtain ⟨d1, d2, d3, d4⟩ := hd
  obtain ⟨f1, f2, f3, f4⟩ := hfz
  exact ⟨by rw [← d2, f1], by rw [← d1, f2], by rw [← d3, f3], by rw [← d4, f4]⟩

/-- (helper hh, §12.2 F-4, F-10) **A follower commit's record** at a reply's report (the cell at its open entry `γi`):
the answer named by FC1's `done` (an append's success, record `(m0, true, T0, im0)` on `γc`) is this flight's, or its
entry is closed, with D3's record: the commit `c'` that reply reported, at least FC2's bound `aeLow m0`, its token. -/
theorem ant_repRec (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (i : SID)
    (hi : i ∈ ac.ids) (γi γc : SpscNames) (m0 : NetMsg) (T0 : Nat) (im0 : Img) (ha : aeOk (m0, true, T0, im0)) :
    antInv ac ∗ cellH ac.γ i (some γi) ∗ γc ↪[ac.γ.fd i]□ ((m0, true, T0, im0) : NetMsg × Bool × Nat × Img) ⊢
      |={⊤}=> cellH ac.γ i (some γi) ∗
        (⌜γc = γi⌝ ∨ ∃ c' : Nat, ⌜aeLow m0 ≤ c'⌝ ∗ tokF ac.γ (.cidx (nameOf i) (c' : Int))) := by
  iintro ⟨#Hinv, Hcs, #Hy⟩
  imod ant_slotAcc ac γa hlk ⊤ (by simp) i hi $$ Hinv with ⟨%m, Hq, Hsl, Hcl⟩
  iunfold srvSlot at Hsl
  icases Hsl with ⟨%a, %Md, %kc, %F, %FD, %EE, %o, Ha, Hdep, HMd, Hmd, HF, HFD, Hc, Hfrt, HE, Hx, %hok⟩
  ihave ⟨%ho, Hc, Hcs⟩ := cellH_agree ac.γ i o (some γi) $$ [Hc Hcs]
  · iframe Hc Hcs
  subst ho
  icombine Hy HFD gives %hy
  obtain ⟨e, he, -, hp⟩ := hok.fdm γc _ hy
  iunfold slotX at Hx
  icases Hx with ⟨%f, %RP, Hf, Hfb, Hrp, Hrpm, Hvp, %hx⟩
  cases hcl : e.cl
  · -- open: the cell's entry
    have hγ : γc = γi := by
      have h0 := (hok.opn γc e he).1 hcl
      cases h0; rfl
    imod Hcl $$ Hq [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hf Hfb Hrp Hrpm Hvp] with -
    · unfold srvSlot
      iexists a, Md, kc, F, FD, EE, some γi
      iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE
      isplitl [Hf Hfb Hrp Hrpm Hvp]
      · unfold slotX
        iexists f, RP
        iframe Hf Hfb Hrp Hrpm Hvp
        ipureintro; exact hx
      ipureintro; exact hok
    imodintro
    iframe Hcs
    ileft; ipureintro; exact hγ
  · -- closed: its report's record
    obtain ⟨x, hxl⟩ : ∃ x, RP.lookup γc = some x := Option.ne_none_iff_exists'.mp (hx.2.2 γc e he hcl hp)
    obtain ⟨e', y', -, -, hy', hrec⟩ := hx.2.1 γc x hxl
    rw [hy] at hy'
    cases hy'
    obtain ⟨hx2, hlow⟩ := hrec ha
    ihave ⟨#Hb, Hbk⟩ := (BigSepM.bigSepM_lookup_acc (Φ := fun (_ : SpscNames) x => repB (GF := GF) ac.γ i x)
      ((gmap_get?_eq RP γc).trans hxl)).1 $$ Hrpm
    ihave Hrpm := Hbk $$ Hb
    rcases x with ⟨x1, x2⟩
    simp only at hx2 hlow
    subst hx2
    ihave #Htk := repB_cidx ac.γ i x1 T0 $$ Hb
    imod Hcl $$ Hq [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hf Hfb Hrp Hrpm Hvp] with -
    · unfold srvSlot
      iexists a, Md, kc, F, FD, EE, some γi
      iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE
      isplitl [Hf Hfb Hrp Hrpm Hvp]
      · unfold slotX
        iexists f, RP
        iframe Hf Hfb Hrp Hrpm Hvp
        ipureintro; exact hx
      ipureintro; exact hok
    imodintro
    iframe Hcs
    iright
    iexists x1
    iframe Htk
    ipureintro; exact hlow

end frozen

/-! ## Raft's facts at a reply, in one state of the protocol -/

section facts
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- (helper hh) **An append's reply's facts, in a lower bound of raft's state**: the request valid (`AEok`), its
sender the leader of its term (the wire's `leaderIs`), the replier's ack (for a success not heartbeat-shaped), the
commit read within the replier's durable prefix (`durLb`, or `0`) and below `2^62` (the receipts). -/
theorem ae_reply_facts (γ : GNames) (i snd : SID) (hi : i ∈ γ.srvs) (T prev pt : Nat) (ents : RLog)
    (lci kk c : Nat) (hack : Bool) :
    gprot.Inv (GF := GF) γ ∗ gprot.aeValid γ T prev pt ents lci ∗ gprot.leaderIs γ T snd ∗
      (⌜hack = false⌝ ∨ gprot.ackIs γ i T kk) ∗ (⌜c = 0⌝ ∨ gprot.durLb γ i c) ⊢
    |={⊤}=> ∃ σ : PState, ⌜gprot.GInv γ σ ∧ AEok σ T prev pt ents lci ∧ σ.leader T = some snd ∧
      (hack = true → σ.acked i T kk) ∧ c ≤ (σ.srv i).dur.1 ∧ c < 2 ^ 62 ∧ i ∈ σ.srvs⌝ ∗ gprot.psLb γ σ := by
  apply gprot.Inv_read γ ⊤ CoPset.subseteq_top
  intro σ
  iintro ⟨Hb, #Hv, #Hl, #Ha, #Hd⟩
  ihave ⟨Hb, #Hlb⟩ := gprot.InvBody_psLb γ σ $$ Hb
  unfold gprot.InvBody
  icases Hb with ⟨%hg, Hh, Hs, Hr, Hcc⟩
  ihave ⟨Hh, %hae⟩ := gprot.H_AEok γ σ T prev pt ents lci $$ [Hh Hv]
  · iframe Hh Hv
  ihave ⟨Hh, %hl⟩ := gprot.H_leader_lookup γ σ T snd $$ [Hh Hl]
  · iframe Hh Hl
  ihave Hh2 : (gprot.HistG γ σ ∗ ⌜hack = true → σ.acked i T kk⌝) $$ [Hh]
  · icases Ha with (%h | #Ha)
    · iframe Hh; ipureintro; intro h'; rw [h] at h'; cases h'
    · ihave ⟨Hh, %ha⟩ := gprot.H_ack_lookup γ σ i T kk $$ [Hh Ha]
      · iframe Hh Ha
      iframe Hh; ipureintro; exact fun _ => ha
  icases Hh2 with ⟨Hh, %ha⟩
  ihave ⟨Hi, Hcl⟩ := gprot.srvs_peek γ σ i hi $$ Hs
  ihave Hd2 : (gprot.srvG γ i (σ.srv i) ∗ ⌜c ≤ (σ.srv i).dur.1⌝) $$ [Hi]
  · icases Hd with (%h | #Hd)
    · iframe Hi; ipureintro; omega
    · iapply gprot.srvG_dur_lb γ i (σ.srv i) c
      iframe Hi Hd
  icases Hd2 with ⟨Hi, %hd⟩
  ihave Hs := Hcl $$ Hi
  ihave ⟨Hr, %hb⟩ := gprot.receipt_bound _ $$ Hr
  isplitl [Hh Hs Hr Hcc]
  · iframe; ipureintro; exact hg
  iexists σ
  iframe Hlb
  ipureintro
  have hv : i ∈ σ.srvs := by rw [hg.2.1]; exact hi
  have h1 := proto.dur_le_log σ i hg.1 hv
  have h2 := proto.log_le_maxI σ i hg.1 hv
  exact ⟨hg, hae, hl, ha, hd, by omega, hv⟩

end facts

end HraftAnt
end EtcdGrove
end Perennial
