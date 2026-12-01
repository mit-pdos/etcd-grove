/-
Lean-first (no Rocq counterpart).

# #68 H2b: the deployment's `applyLaw` (helper fa, 2026-11-30)

`applyLaw tc (appH ac.γ i)` (`tracer/TxDefs.lean`: the `fsm.apply` report of a command raft applies) for the
deployment's sink over the tracer's per-node invariant (`antSCV`, `antRV`), with the FSM position ghost `appH`
(`AntNames.app`): its report state's half is at the view's `applied`, the traced FSM's state carries the other
(`server.lean`'s `rcOf`), so the report finds the view's last command applied, `k0`, and moves both halves to the
applied index.

* **the report** (`antV_apply`): `antV_report`'s steps, with the FSM position moved and the view lent to the
  acceptance (`RepAccA`);
* **the command's facts** (`apply_facts`): in one state of raft's protocol, the commit index `c` within the node's
  durable prefix, the entry `e` at `k` and no command between `k0` and `k` in the committed log, `c` and `e`'s term
  below `2^62`;
* **the view's log** (`ant_viewNow`): the tracer's view's log is raft's at a state later than given ones (the σ
  link's image quarter, `gprot.psLb_img`), so (`dur_C`) the view's log has `e` at `k` and no command between;
* **the commit's reason** (`ant_applyWhy`, `ApWhy`): from `c`'s provenance (`cidxWhy`): a leader commit (the
  quorum's acks, helper mx's `matchJ_acks` and `gprot.ledCommit_get`, its term at most the view's by `leaderIs`), a
  follower commit (the hypothesis `AppFolH`: the request in flight, or the commit already reported), a commit
  restored at boot (refuted: the tracer's `boot` hook is `False`); `c = 0` is refuted (`k ≥ 1`);
* **the acceptance** (`accOk_applyW`): `sim_fsmApply.law` by the case.

What is left is one hypothesis, `AppFolH` (the follower case: helper fm's flight design).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerAe

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open Iris Iris.BI HraftCheck HraftSim HraftCollect HraftTrace
open github_com.hashicorp.raft github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.gprot (GNames Img imgQ srvOwn gprotN)

/-! ## The acceptance by the commit's reason -/

section pure
variable [GooseExts]

/-- Why an applied command's commit `c` is acceptable (`sim_fsmApply.law`'s three arms): the node's commit index
already reported at `c' ≥ c` (`seen`), a leader commit of `T` with the quorum's acks `Q` (`led`), a follower commit
within the request in flight (`fol`). -/
inductive ApWhy where
  | seen (c' : Nat)
  | led (T : Nat) (Q : List (SID × Nat))
  | fol (src : SID) (prev pt : Nat) (ents : RLog) (lci : Nat)

/-- The tokens of a case: the reported commit index, the quorum's acks, none. -/
def ApWhy.toks (i : SID) : ApWhy → List Tok
  | .seen c' => [.cidx (nameOf i) c']
  | .led T Q => Q.map (fun jm => .fact (ackFactOf jm.1 i T jm.2))
  | .fol .. => []

/-- The view's facts of a case (at the view `v` the report finds). -/
def ApWhy.V (i : SID) (v : NodeV) (c : Nat) : ApWhy → Prop
  | .seen c' => c ≤ c'
  | .led T _ => T ≤ v.cur.term
  | .fol src prev pt ents lci =>
    v.flight = some (aeFact src i v.cur.term prev pt ents lci) ∧ c ≤ lci ∧ c ≤ prev + ents.length

/-- The protocol premise of a case. -/
def ApWhy.A (i : SID) (v : NodeV) (c : Nat) : ApWhy → PState → Prop
  | .seen _ => fun _ => True
  | .led T Q => fun σ => Q ≠ [] ∧ LedA i T c Q σ
  | .fol src prev pt ents lci => fun σ =>
    σ.leader v.cur.term = some src ∧ σ.acked i v.cur.term (prev + ents.length) ∧
      AEok σ v.cur.term prev pt ents lci ∧ agree v.cur.log (σ.llog v.cur.term) (prev + ents.length)

theorem ApWhy.A_growsH {i : SID} {v : NodeV} {c : Nat} {σ σ' : PState} (w : ApWhy) (h : w.A i v c σ)
    (hg : GrowsH σ σ') : w.A i v c σ' := by
  cases w with
  | seen _ => trivial
  | led T Q => exact ⟨h.1, LedA.growsH h.2 hg⟩
  | fol src prev pt ents lci =>
    have hg' := hg
    obtain ⟨_, _, hlg, hll, _, _, hackg, _, _, _, _, _⟩ := hg
    obtain ⟨g1, g2, g3, g4⟩ := h
    exact ⟨hlg _ _ g1, hackg _ _ _ g2, AEok_growsH hg' g3, agree_prefix_right g4 (hll _).1⟩

/-- The protocol premise of an apply, by its case. -/
def ApplyAW (i : SID) (v : NodeV) (c : Nat) (w : ApWhy) (σ : PState) : Prop :=
  i ∈ σ.srvs ∧ c ≤ (σ.srv i).dur.1 ∧ w.A i v c σ

theorem aStable_applyW (i : SID) (v : NodeV) (c : Nat) (w : ApWhy) : AStableT i v (ApplyAW i v c w) := by
  intro σ σ' h hg _ _
  obtain ⟨hi, hcd, hwA⟩ := h
  have hg' := hg
  obtain ⟨hs, _, _, _, _, _, _, _, _, _, hdur, _⟩ := hg
  exact ⟨by rw [hs]; exact hi, Nat.le_trans hcd (hdur i hi), w.A_growsH hwA hg'⟩

/-- **fsm.apply, by the commit's case** (`sim_fsmApply.law`): the entry `idx` the next command after the view's
`applied`, within the commit `c` read; the node's `Tok.cidx` minted. -/
theorem accOk_applyW (cfg : HraftCheck.Config) (i : SID) (v : NodeV) (idx c : Nat) (e : PEntry) (w : ApWhy)
    (hap : v.applied < idx) (hic : idx ≤ c) (hent : ent v.cur.log idx = some e) (hcmd : e.kind = kCommand)
    (hnc : ∀ q, v.applied < q → q < idx → ∀ e', ent v.cur.log q = some e' → e'.kind ≠ kCommand)
    (hV : w.V i v c) :
    AccOk cfg i v (atNode (nameOf i) (evApply idx e c)) { v with applied := idx }
      (.ready (nameOf i) :: w.toks i) [.cidx (nameOf i) c] (ApplyAW i v c w) := by
  intro S σ V hS hP hR hi hVi htok hA
  obtain ⟨k, hk⟩ := hS.nodes i hi
  subst hVi
  obtain ⟨-, hcd, hwA⟩ := hA
  have hwt : ∀ t ∈ w.toks i, TokOk S t := fun t ht => htok t (List.mem_cons_of_mem _ ht)
  have hwhy : (c : Int) ≤ S.commitIndex[k]! ∨ (∃ T', T' ≤ (V i).cur.term ∧ LedOk S σ i T' c) ∨
      (∃ src prev pt ents lci,
        (V i).flight = some (aeFact src i (V i).cur.term prev pt ents lci) ∧ c ≤ lci ∧ c ≤ prev + ents.length ∧
        σ.leader (V i).cur.term = some src ∧ σ.acked i (V i).cur.term (prev + ents.length) ∧
        AEok σ (V i).cur.term prev pt ents lci ∧
        agree (V i).cur.log (σ.llog (V i).cur.term) (prev + ents.length)) := by
    cases w with
    | seen c' =>
      have h1 := cidx_of_tok (c := c') hS hi hk.1 (hwt _ List.mem_cons_self)
      have h2 : (c : Int) ≤ (c' : Int) := by exact_mod_cast hV
      exact Or.inl (Int.le_trans h2 h1)
    | led T Q =>
      exact Or.inr (Or.inl ⟨T, hV, ledOk_acks (fun jm hjm => hwt _ (List.mem_map.mpr ⟨jm, hjm, rfl⟩))
        hwA.1 hwA.2⟩)
    | fol src prev pt ents lci =>
      exact Or.inr (Or.inr ⟨src, prev, pt, ents, lci, hV.1, hV.2.1, hV.2.2, hwA.1, hwA.2.1, hwA.2.2.1,
        hwA.2.2.2⟩)
  obtain ⟨S', hT, hS', ht⟩ := simLaws.fsmApply cfg S σ V i idx c k e hS hP hR hi
    (htok _ List.mem_cons_self) hk.1 hap hic hent hcmd hnc hcd hwhy
  refine ⟨S', hT, hS', ?_⟩
  intro t ht'
  rw [List.mem_singleton] at ht'
  subst ht'
  exact ht

end pure

/-! ## Raft's facts -/

section facts
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

theorem noCmd_lookup (γ : GNames) (σ : PState) :
    ∀ L : List Nat, gprot.HistG (GF := GF) γ σ ∗
        ([∗list] x ∈ L, ∃ e' : proto.Entry, gprot.CIdx γ x e' ∗ ⌜e'.kind ≠ kCommand⌝) ⊢
      gprot.HistG γ σ ∗ ⌜∀ x ∈ L, ∃ e', ent σ.C x = some e' ∧ e'.kind ≠ kCommand⌝
  | [] => by
    iintro ⟨H, -⟩
    iframe
    ipureintro; intro x h; simp at h
  | x :: L => by
    iintro ⟨H, Hl⟩
    ihave ⟨⟨%e', #Hc, %hk⟩, Hl⟩ := BigSepL.bigSepL_cons.1 $$ Hl
    ihave ⟨H, %h0⟩ := gprot.H_C_lookup γ σ x e' $$ [H]
    · isplitl [H]; iexact H; iexact Hc
    ihave ⟨H, %hs⟩ := noCmd_lookup γ σ L $$ [H Hl]
    · iframe
    iframe
    ipureintro
    intro y hy
    rcases List.mem_cons.mp hy with h | h
    · subst h; exact ⟨e', h0, hk⟩
    · exact hs y h

/-- **An applied command's facts, in one state of raft's protocol** (a lower bound `σ`): the commit index `c`
within `i`'s durable prefix, the committed log's entry at `k` is `e` and none between `k0` and `k` is a command;
`c` and `e`'s term below `2^62` (the receipts). -/
theorem apply_facts (γ : GNames) (i : SID) (hi : i ∈ γ.srvs) (k0 k c : Nat) (e : proto.Entry) :
    gprot.Inv (GF := GF) γ ∗ gprot.CIdx γ k e ∗ gprot.durLb γ i c ∗ noCmdBetween γ k0 k ⊢
      |={⊤}=> ∃ σ : PState, ⌜gprot.GInv γ σ ∧ c ≤ (σ.srv i).dur.1 ∧ c < 2 ^ 62 ∧ e.term < 2 ^ 62 ∧
        ent σ.C k = some e ∧ ∀ q, k0 < q → q < k → ∃ e', ent σ.C q = some e' ∧ e'.kind ≠ kCommand⌝ ∗
        gprot.psLb γ σ := by
  apply gprot.Inv_read γ ⊤ CoPset.subseteq_top
  intro σ
  iintro ⟨Hb, #Hc, #Hd, #Hn⟩
  ihave ⟨Hb, #Hlb⟩ := gprot.InvBody_psLb γ σ $$ Hb
  unfold gprot.InvBody
  icases Hb with ⟨%hg, Hh, Hs, Hr⟩
  ihave ⟨Hh, %he⟩ := gprot.H_C_lookup γ σ k e $$ [Hh]
  · isplitl [Hh]; iexact Hh; iexact Hc
  iunfold noCmdBetween at Hn
  ihave ⟨Hh, %hn⟩ := noCmd_lookup γ σ (List.range' (k0 + 1) (k - (k0 + 1))) $$ [Hh]
  · iframe Hh Hn
  ihave ⟨Hi, Hcl⟩ := gprot.srvs_peek γ σ i hi $$ Hs
  ihave ⟨Hi, %hx⟩ := gprot.srvG_dur_lb γ i (σ.srv i) c $$ [Hi]
  · isplitl [Hi]; iexact Hi; iexact Hd
  ihave Hs := Hcl $$ Hi
  ihave ⟨Hr, Hcc⟩ := Hr
  ihave ⟨Hr, %hb⟩ := gprot.receipt_bound _ $$ Hr
  isplitl [Hh Hs Hr Hcc]
  · iframe; ipureintro; exact hg
  iexists σ
  iframe Hlb
  ipureintro
  have hv : i ∈ σ.srvs := by rw [hg.2.1]; exact hi
  have h1 := proto.dur_le_log σ i hg.1 hv
  have h2 := proto.log_le_maxI σ i hg.1 hv
  refine ⟨hg, hx, by omega, ?_, he, fun q hq1 hq2 => hn q (by rw [List.mem_range'_1]; omega)⟩
  have hl := proto.C_llog σ k e hg.1 he
  by_cases h1t : e.term = 1
  · rw [h1t]; decide
  · have hne := proto.llog_leader hg.1.2.1 h1t (by have := proto.ent_le_length hl; omega)
    have := proto.leader_le_maxT σ e.term hg.1 hne
    omega

end facts

/-! ## The view's log, against raft's -/

section view
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The tracer's view against raft's state now** (the σ link's image quarter, `gprot.psLb_img`): the tracer's
half of its view `v` (idle: the invariant's view is `v`, whose stores the image holds, `ImgD`); a state `σ` of raft's
protocol later than `σ0` and `σ1` whose log of `i` is `v`'s and whose term of `i` is at most `v`'s. -/
theorem ant_viewNow (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (hids : ac.γg.srvs = ac.ids) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (v : NodeV) (σ0 σ1 : PState) :
    antInv ac ∗ gprot.Inv ac.γg ∗ viewH ac.γ i v ∗ gprot.psLb ac.γg σ0 ∗ gprot.psLb ac.γg σ1 ⊢
    |={⊤}=> viewH ac.γ i v ∗ ∃ σ : PState, ⌜gprot.GInv ac.γg σ ∧ GrowsH σ0 σ ∧ GrowsH σ1 σ ∧
      v.dur.log = σ.log i ∧ σ.term i ≤ v.dur.term⌝ ∗ gprot.psLb ac.γg σ := by
  iintro ⟨#Hinv, #Hg, Hv, #H0, #H1⟩
  unfold antInv
  imod inv_acc_timeless (show (↑antN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hinv with ⟨HX, Hclose⟩
  unfold antBody
  icases HX with ⟨%X, HX⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, #Hlb, Hl, Hnodes⟩ := (antAt_lk ac γa hlk X).1 $$ HX
  unfold lkC
  icases Hl with ⟨%M, HM, %hM, Harm⟩
  have hi : i ∈ ac.ids := List.mem_of_getElem? hik
  ihave ⟨Hq, Hqcl⟩ := sids_acc ac.ids hp.2.2.2.1 i hi (fun j => imgQ (GF := GF) ac.γg j (M j)) $$ HM
  -- the tracer's view is the invariant's
  ihave ⟨Hk, Hrest⟩ := BigSepL.bigSepL_lookup_acc_impl (Φ := nodeAt (GF := GF) ac X) hik $$ Hnodes
  ihave ⟨%x, %hx, Hk⟩ := nodeAt_open ac X k i $$ Hk
  iunfold nodeInv at Hk
  icases Hk with ⟨%n, %r, %w, %Rm, Hs, Ht, Hr, Hvi, Hep, %hn, Hcs⟩
  unfold viewH
  ihave %hvv := ghostVar_agree _ _ _ _ _ $$ Hvi Hv
  have hgi : (↑gprotN : CoPset) ⊆ (⊤ : CoPset) \ ↑antN := by unfold gprotN antN; solve_ndisj
  imod gprot.psLb_img (⊤ \ ↑antN) hgi ac.γg σ0 σ1 [i]
    (fun j hj => by rw [List.mem_singleton.mp hj, hids]; exact hi) M $$ [Hq] with ⟨%σ, %hσ, #Hlb2, Hq⟩
  · iframe Hg H0 H1
    iapply BigSepL.bigSepL_cons.2
    iframe Hq
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
  ihave ⟨Hq, -⟩ := BigSepL.bigSepL_cons.1 $$ Hq
  ihave HM := Hqcl $$ %(fun j => imgQ (GF := GF) ac.γg j (M j)) %(fun _ _ => rfl) Hq
  ihave Hk : nodeAt ac X k i $$ [Hs Ht Hr Hvi Hep Hcs]
  · unfold nodeAt nodeInv viewH
    iexists x
    isplitr; · ipureintro; exact hx
    iexists n, r, w, Rm
    iframe Hs Ht Hr Hvi Hep Hcs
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
  iframe Hv
  iexists σ
  iframe Hlb2
  ipureintro
  have hd := (hM i hi).2
  unfold ImgD durs at hd
  rw [hvv] at hd
  obtain ⟨d1, d2, -, -⟩ := hd
  obtain ⟨hgσ, hg0, hg1, himg⟩ := hσ
  obtain ⟨m1, -, -, -, m5⟩ := himg i List.mem_cons_self
  exact ⟨hgσ, hg0, hg1, d1.symm.trans m1, by rw [← d2]; exact m5⟩

end view

/-! ## The report -/

section report
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- The two halves of a node's FSM position agree, and move together. -/
theorem appH_update (γ : AntNames) (i : SID) (a b c : Nat) (E : CoPset) :
    appH (GF := GF) γ i a ∗ appH γ i b ⊢ |={E}=> ⌜a = b⌝ ∗ appH γ i c ∗ appH γ i c := by
  unfold appH
  iintro ⟨Ha, Hb⟩
  ihave %h := ghostVar_agree _ _ _ _ _ $$ Ha Hb
  subst h
  imod ghostVar_update_halves c (γ.app i) a a $$ Ha Hb with ⟨Ha, Hb⟩
  imodintro
  iframe Ha Hb
  ipureintro; rfl

/-- **An apply report's acceptance from the caller** (`antV_apply`'s premise): at the view `v` it finds, whose
last command applied is `k0` (the FSM position's), with no write announced, its term's bounds and the tracer's half
of the view (given back), and the caller's `P`, the report of `ev` accepted to the view `v` with `idx` applied: its
`AccOk`, its token premises and a lower bound `σ1` of raft's state with the protocol premise; (helper hj) the report
state's half of the view's flight pin lent too. -/
def RepAccA (ac : AntCtx GF) (i : SID) (ev : Event) (idx k0 : Nat) (P : IProp GF) : Prop :=
  ∀ v : NodeV, v.applied = k0 →
    iprop(⌜v.ann = none⌝ ∗ ⌜1 ≤ v.dur.term ∧ v.dur.term < 2 ^ 63⌝ ∗ viewH ac.γ i v ∗ vfH ac.γ i v.flight ∗ P) ⊢
    |={⊤}=> ∃ (toks nt : List Tok) (A : PState → Prop) (σ1 : PState),
      ⌜AccOk ac.cfg i v (atNode (nameOf i) ev) { v with applied := idx } toks nt A ∧ AStableT i v A ∧ A σ1⌝ ∗
      tokSet ac.γ toks ∗ gprot.psLb ac.γg σ1 ∗ viewH ac.γ i v ∗ vfH ac.γ i v.flight

/-- **An apply report** over the report state `antRV`: the FSM position's half at `k0` finds the view's `applied`;
both halves move to `idx`; the caller's acceptance `hC` at the view, registered on a synced state
(`ant_register_syncC`), acknowledged and claimed (`antV_ack`); the report state back at the view with `idx`
applied, and the FSM position's half at `idx`. -/
theorem antV_apply (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (ev : Event) (hboot : ev.e ≠ go!"boot") (hcp : CpOk (atNode (nameOf i) ev) cpNone) (idx k0 : Nat)
    (P : IProp GF) (hC : RepAccA ac i ev idx k0 P)
    (r : Nat) (hfit : repFits (repOf (antSCV ac γa γr k i) (r + 1) ev)) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ appH ac.γ i k0 ∗ P ⊢
    emitStep (antSCV ac γa γr k i) ev r (fun r' => iprop(antRV ac γa γr i r' ∗ appH ac.γ i idx)) := by
  iintro ⟨#Hinv, #Hg, #Hrdy, Hap0, HP⟩
  iunfold emitStep
  rw [show (antSCV ac γa γr k i).R r = antRV ac γa γr i r from rfl]
  iintro HR Hrc
  iunfold antRV at HR
  icases HR with ⟨%v, Hidle, Hrs, Harm, Hrole, %hann, %ht1, #Hvt, Happ, Hvf, Hxv⟩
  imod appH_update ac.γ i v.applied k0 idx ⊤ $$ [Happ Hap0] with ⟨%hva, Happ, Hap0⟩
  · iframe Happ Hap0
  ihave ⟨%hb, Hrs⟩ := receipt_add_one_lt r $$ [Hrc Hrs]
  · iframe Hrc Hrs
  have hle := ReceiptBoundLe.le (GF := GF) (2 ^ 62)
  have hr : r + 1 < 2 ^ 64 := by omega
  iunfold idleTok at Hidle
  icases Hidle with ⟨Hsl, Hview⟩
  imod hC v hva $$ [HP Hview Hvf] with ⟨%toks, %nt, %A, %σ1, %hacc, #Hts, #Hlb, Hview, Hvf⟩
  · iframe HP Hview Hvf
    isplitr; · ipureintro; exact hann
    ipureintro; exact ht1
  obtain ⟨hacc, hst, hA1⟩ := hacc
  ihave Hidle : idleTok ac i r v $$ [Hsl Hview]
  · unfold idleTok; iframe Hsl Hview
  ihave Hcin : cpTkO ac.γ cpNone.1 $$ []
  · simp only [cpNone, cpTkO]; itrivial
  imod ant_register_syncC ac hs hL ⊤ CoPset.subseteq_top hE' k i r v (atNode (nameOf i) ev)
    { v with applied := idx } toks nt A cpNone σ1 hik hr (hacc.c _) hst hboot rfl hcp rfl hA1
    $$ [Hinv Hidle Hts Hcin Hg Hlb Hrdy] with ⟨Hw, Hsent⟩
  · iframe Hinv Hidle Hts Hcin Hg Hlb Hrdy
  imodintro
  isplitr
  · ipureintro; exact ⟨hr, hfit⟩
  isplitl [Hsent]
  · simp only [antSCV, antProto]
    have hn : uint.nat (W64 ((k + 1 : Nat) : Int)) = k + 1 := by word
    rw [hn, w64_succ]
    iexact Hsent
  iintro #Hok
  iunfold waitTokC at Hw
  icases Hw with ⟨Hsl, #Hreg, %hr'⟩
  imod antV_ack ac γa γr k i hik hk r ev { v with applied := idx } nt cpNone $$ [Hinv Hsl Hreg Hok]
    with ⟨Hidle, -, -⟩
  · iframe Hinv Hok
    unfold waitTokC
    iframe Hsl Hreg
    ipureintro; exact hr'
  imodintro
  dsimp only
  iframe Hap0
  iunfold antRV
  iexists { v with applied := idx }
  iframe Hidle Hrs Harm Hrole Happ Hvf Hxv
  isplitr
  · ipureintro; exact hann
  isplitr
  · ipureintro; exact ht1
  iapply (show tokSet (GF := GF) ac.γ (viewToks i v) ⊢ tokSet ac.γ (viewToks i { v with applied := idx }) from .rfl)
  iexact Hvt

end report

/-! ## The law -/

section law
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- **(hypothesis) A follower commit `c` of node `i` at its apply** (`cidxFol`: `i` set it answering an
AppendEntries it acknowledged): at the view `v` the apply report finds, either the node's commit index is already
reported at least `c` (the request's reply was reported: `Tok.cidx`), or the request is the one in flight in the
view (`v.flight`, set by its `rpc.recv` report) and covers `c`, with its facts at a lower bound of raft's state
(`sim_fsmApply.law`'s third arm). (Helper hj) Lent the report state's half of the view's flight pin; proved by
`ant_appFol` (`FolRec.lean`). -/
def AppFolH (ac : AntCtx GF) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop(□ ∀ (v : NodeV) (c : Nat), viewH ac.γ i v -∗ vfH ac.γ i v.flight -∗ ⌜v.ann = none⌝ -∗ gprot.durLb ac.γg i c -∗
    cidxFol ac.γg rc i c -∗ |={⊤}=> viewH ac.γ i v ∗ vfH ac.γ i v.flight ∗
      ((∃ c' : Nat, ⌜c ≤ c'⌝ ∗ tokF ac.γ (.cidx (nameOf i) (c' : Int))) ∨
       ∃ (src : SID) (prev pt : Nat) (ents : RLog) (lci : Nat) (σ : PState),
         ⌜v.flight = some (aeFact src i v.cur.term prev pt ents lci) ∧ c ≤ lci ∧ c ≤ prev + ents.length ∧
           σ.leader v.cur.term = some src ∧ σ.acked i v.cur.term (prev + ents.length) ∧
           AEok σ v.cur.term prev pt ents lci ∧ agree v.cur.log (σ.llog v.cur.term) (prev + ents.length)⌝ ∗
         gprot.psLb ac.γg σ))

instance AppFolH_persistent ac rc i : Persistent (AppFolH (GF := GF) ac rc i) := by
  unfold AppFolH; infer_instance

/-- **The case of an applied commit, from its reason** (`cidxWhy`, given `c`'s durable bound), at the view `v` the
report finds: a leader commit of `T` (`led`: the quorum's acks, `matchJ_acks`, at a state later than `σ0`,
`gprot.ledCommit_get`; `T` at most the view's term: the leader's term at a state whose log is the view's); a
follower commit (`AppFolH`); a commit restored at boot is refuted (the tracer's `boot` hook). With the view's log
raft's at a state later than `σ0` (`ant_viewNow`). -/
theorem ant_applyWhy (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (hids : ac.γg.srvs = ac.ids) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (rc : RCtx GF)
    (hresp : ∀ j m ok rt, rc.hk.net.resp j m ok rt = respTok ac.γ j m ok) (hns : rc.hk.noSnap = true)
    (hboot : ∀ c, rc.hk.commit.boot c ⊢ iprop(False)) (hn : 2 ≤ ac.γg.srvs.length)
    (v : NodeV) (hann : v.ann = none) (c : Nat) (σ0 : PState) :
    antInv ac ∗ gprot.Inv ac.γg ∗ AppFolH ac rc i ∗ gprot.psLb ac.γg σ0 ∗ gprot.durLb ac.γg i c ∗
      cidxWhy ac.γg rc i c ∗ viewH ac.γ i v ∗ vfH ac.γ i v.flight ⊢
    |={⊤}=> viewH ac.γ i v ∗ vfH ac.γ i v.flight ∗ ∃ (w : ApWhy) (σ : PState), ⌜w.V i v c ∧ w.A i v c σ ∧ gprot.GInv ac.γg σ ∧
      GrowsH σ0 σ ∧ v.dur.log = σ.log i⌝ ∗ tokSet ac.γ (w.toks i) ∗ gprot.psLb ac.γg σ := by
  iintro ⟨#Hinv, #Hg, #Hfol, #H0, #Hd, #Hw, Hv, Hvf⟩
  have hcur : v.cur = v.dur := by unfold NodeV.cur; rw [hann]; rfl
  iunfold cidxWhy at Hw
  icases Hw with (⟨%T, #Hld⟩ | #Hf | #Hb)
  · -- a leader commit of `T`
    iunfold cidxLead at Hld
    icases Hld with ⟨%n0, #HlT, #Hn0, %hn0, ⟨%kk, %p, %hkk, #Hcm⟩, #HlC, -⟩
    iunfold ledCommit at HlC
    icases HlC with ⟨%p', %ec, %Q, #Hll, %hQ, #HQ⟩
    ihave ⟨%Q', %hQ', #Hts⟩ := matchJ_acks ac.γ ac.γg rc i T c hresp hns Q $$ HQ
    imod gprot.ledCommit_get ac.γg ⊤ CoPset.subseteq_top σ0 i T c n0 kk p p' ec Q hn0 hQ.1 hQ.2 ac.fixed
      $$ [Hg H0 HlT Hn0 Hcm Hll] with ⟨%σ2, %hσ, #H2⟩
    · iframe Hg H0 HlT Hn0 Hcm Hll
    obtain ⟨hg2, hgr, hl, hlen0, hcm, hQsrv, hQlen⟩ := hσ
    have hnd : Q.Nodup := hQ.2.1
    have hsrvs : σ2.srvs = ac.γg.srvs := hg2.2.1
    have hle := length_le_filter_ne Q i hnd
    have hlen' : (Q'.map Prod.fst).length = (Q.filter (fun x => x ≠ i)).length := by rw [hQ'.1]
    rw [List.length_map] at hlen'
    have hQne : Q' ≠ [] := by
      intro e; rw [e, List.length_nil] at hlen'
      rw [hsrvs] at hQlen; omega
    have hA : LedA i T c Q' σ2 := by
      refine ⟨hl, hlen0, ⟨kk, p, hkk, hcm⟩, ?_, fun jm hjm => ?_, by omega⟩
      · rw [hQ'.1]; exact hnd.filter _
      · have hm : jm.1 ∈ Q.filter (fun x => x ≠ i) := by
          rw [← hQ'.1]; exact List.mem_map_of_mem hjm
        rw [List.mem_filter] at hm
        exact ⟨hQsrv _ hm.1, by simpa using hm.2, hQ'.2 jm hjm⟩
    imod ant_viewNow ac γa hlk hids k i hik v σ0 σ2 $$ [Hv] with ⟨Hv, %σ, %hσ', #Hlb⟩
    · iframe Hinv Hg Hv H0 H2
    obtain ⟨hgσ, hg0σ, hg2σ, hlog, hterm⟩ := hσ'
    have hlσ : σ.leader T = some i := hg2σ.2.2.1 T i hl
    have hT : T ≤ σ.term i := leader_le_term hgσ.1 hlσ
    imodintro
    iframe Hv Hvf
    iexists ApWhy.led T Q', σ
    iframe Hlb
    isplitr
    · ipureintro
      refine ⟨?_, ⟨hQne, LedA.growsH hA hg2σ⟩, hgσ, hg0σ, hlog⟩
      show T ≤ v.cur.term
      rw [hcur]; omega
    iapply (show tokSet (GF := GF) ac.γ (Q'.map (fun jm => Tok.fact (ackFactOf jm.1 i T jm.2))) ⊢
      tokSet ac.γ ((ApWhy.led T Q').toks i) from .rfl)
    iexact Hts
  · -- a follower commit: `AppFolH`
    ihave #Hf' : cidxFol ac.γg rc i c $$ [Hf]
    · iunfold cidxFol; iexact Hf
    iunfold AppFolH at Hfol
    imod Hfol $$ %v %c Hv Hvf %hann Hd Hf' with ⟨Hv, Hvf, Hc⟩
    icases Hc with (⟨%c', %hc', #Ht⟩ | ⟨%src, %prev, %pt, %ents, %lci, %σf, %hf, #Hlbf⟩)
    · imod ant_viewNow ac γa hlk hids k i hik v σ0 σ0 $$ [Hv] with ⟨Hv, %σ, %hσ', #Hlb⟩
      · iframe Hinv Hg Hv H0
      obtain ⟨hgσ, hg0σ, -, hlog, -⟩ := hσ'
      imodintro
      iframe Hv Hvf
      iexists ApWhy.seen c', σ
      iframe Hlb
      isplitr
      · ipureintro; exact ⟨hc', trivial, hgσ, hg0σ, hlog⟩
      iapply (show tokSet (GF := GF) ac.γ [Tok.cidx (nameOf i) (c' : Int)] ⊢
        tokSet ac.γ ((ApWhy.seen c').toks i) from .rfl)
      iapply tokSet_one
      iexact Ht
    · imod ant_viewNow ac γa hlk hids k i hik v σ0 σf $$ [Hv] with ⟨Hv, %σ, %hσ', #Hlb⟩
      · iframe Hinv Hg Hv H0 Hlbf
      obtain ⟨hgσ, hg0σ, hgfσ, hlog, -⟩ := hσ'
      obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hf
      have hA : (ApWhy.fol src prev pt ents lci).A i v c σf := ⟨f4, f5, f6, f7⟩
      imodintro
      iframe Hv Hvf
      iexists ApWhy.fol src prev pt ents lci, σ
      iframe Hlb
      isplitr
      · ipureintro; exact ⟨⟨f1, f2, f3⟩, ApWhy.A_growsH _ hA hgfσ, hgσ, hg0σ, hlog⟩
      iapply (show tokSet (GF := GF) ac.γ [] ⊢ tokSet ac.γ ((ApWhy.fol src prev pt ents lci).toks i) from .rfl)
      iapply tokSet_nil
  · -- restored at boot: none
    iexfalso
    iapply hboot c $$ Hb

/-- **The deployment's `applyLaw`** at server `i` (its sink `antSCV`), over the hypothesis `AppFolH`: the
command's facts (`apply_facts`; `c = 0` refuted, `k ≥ 1`), its data within the frame (the deployment's commands);
the report (`antV_apply`) accepted by the commit's case (`ant_applyWhy`, `accOk_applyW`), the view's log raft's
(`ant_viewNow`, `dur_C`). -/
theorem ant_applyLaw (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (hids : ac.γg.srvs = ac.ids)
    (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64) (hsz : AntSizes ac)
    (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i) (hγ : tc.γ = ac.γg) (hi : tc.i = i)
    (hresp : ∀ j m ok rt, tc.rc.hk.net.resp j m ok rt = respTok ac.γ j m ok)
    (hns : tc.rc.hk.noSnap = true) (hboot : ∀ c, tc.rc.hk.commit.boot c ⊢ iprop(False))
    (hn : 2 ≤ ac.γg.srvs.length) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ AppFolH ac tc.rc i ⊢
      applyLaw tc (appH ac.γ i) := by
  iintro #⟨Hinv, Hg, Hrd, HF⟩
  unfold applyLaw
  rw [hsc, hγ, hi, antSCV_R]
  iintro !> %k0 %idx %e %c %r Hap0 %hke #Hc #Hd #Hnc #Hcp %hkc
  obtain ⟨hk0, hcmd⟩ := hke
  have hi' : i ∈ ac.γg.srvs := by rw [hids]; exact List.mem_of_getElem? hik
  iunfold cidxProv at Hcp
  icases Hcp with (%h0 | ⟨#Hdc, #Hwhy⟩)
  · exfalso; omega
  iapply emitStep_preI _ _ _ _ iprop(∃ σ0 : PState, ⌜(gprot.GInv ac.γg σ0 ∧ uint.nat c ≤ (σ0.srv i).dur.1 ∧
      uint.nat c < 2 ^ 62 ∧ e.term < 2 ^ 62 ∧ ent σ0.C idx = some e ∧
      ∀ q, k0 < q → q < idx → ∃ e', ent σ0.C q = some e' ∧ e'.kind ≠ kCommand) ∧ e.data.length ≤ 1000⌝ ∗
    gprot.psLb ac.γg σ0)
  isplitr
  · imod apply_facts ac.γg i hi' k0 idx (uint.nat c) e $$ [Hg Hc Hdc Hnc] with ⟨%σ0, %hF, #Hlb0⟩
    · iframe Hg Hc Hdc Hnc
    imod gprot.CIdx_llog ac.γg ⊤ CoPset.subseteq_top idx e $$ [Hg Hc] with #Hll
    · iframe Hg Hc
    imod gprot.llogIdx_list_cp ac.γg ⊤ CoPset.subseteq_top e.term [e] (fun _ => idx) $$ [Hg Hll] with %hcp
    · iframe Hg
      iapply BigSepL.bigSepL_cons.2
      isplitl []
      · iexact Hll
      iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
    imodintro
    iexists σ0
    iframe Hlb0
    ipureintro
    exact ⟨hF, hsz.2.2 _ (hcp e List.mem_cons_self hcmd)⟩
  iintro ⟨%σ0, %hF, #Hlb0⟩
  obtain ⟨⟨hg0, hcd0, hc62, he62, he0, hn0⟩, hdl⟩ := hF
  have hfit0 : repFits (repOf (antSCV ac γa γr k i) (r + 1) (evApplyV (W64 (idx : Int)) (HraftTrace.entOf e) c)) := by
    apply repFits_name _ _ _ rfl
    have h1 := entN_entOf e (fun _ => hdl)
    have h2 := antSCV_name ac hsz γa γr k i hik
    have he : (go!"fsm.apply" : List w8).length ≤ 16 := by decide
    simp only [evBoundN, evApplyV, List.length_nil, logN, List.map_nil, List.sum_nil]
    omega
  have hev : evApplyV (W64 (idx : Int)) (HraftTrace.entOf e) c = evApply idx e (uint.nat c) := by
    unfold evApplyV evApply
    rw [entOf_eqT e (by omega)]
    have h1 : sint.Z (W64 (idx : Int)) = (idx : Int) := by
      have : uint.nat (W64 (idx : Int)) = idx := by word
      rw [sint_nat (W64 (idx : Int)) (by omega), this]
    rw [h1, sint_nat c (by omega)]
  rw [hev] at hfit0 ⊢
  have hC : RepAccA ac i (evApply idx e (uint.nat c)) idx k0
      iprop(antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ AppFolH ac tc.rc i ∗
        gprot.psLb ac.γg σ0 ∗ gprot.durLb ac.γg i (uint.nat c) ∗ cidxWhy ac.γg tc.rc i (uint.nat c)) := by
    intro v hva
    iintro ⟨%hann, -, Hv, Hvf, #Hinv, #Hg, #Hrd, #HF, #H0, #Hd, #Hw⟩
    imod ant_applyWhy ac γa hlk hids k i hik tc.rc hresp hns hboot hn v hann (uint.nat c) σ0 $$ [Hv Hvf]
      with ⟨Hv, Hvf, %w, %σ, %hw, #Hts, #Hlb⟩
    · iframe Hinv Hg HF H0 Hd Hw Hv Hvf
    obtain ⟨hwV, hwA, hgσ, hgr, hlog⟩ := hw
    have hcur : v.cur = v.dur := by unfold NodeV.cur; rw [hann]; rfl
    have hiσ : i ∈ σ.srvs := by rw [hgσ.2.1]; exact hi'
    have hi0 : i ∈ σ0.srvs := by rw [hg0.2.1]; exact hi'
    obtain ⟨-, -, -, -, -, -, -, -, hC0, -, hdur0, -⟩ := hgr
    have hcd : uint.nat c ≤ (σ.srv i).dur.1 := Nat.le_trans hcd0 (hdur0 i hi0)
    have hCent : ∀ (q : Nat) (e' : proto.Entry), ent σ0.C q = some e' → 1 ≤ q → q ≤ uint.nat c →
        ent v.cur.log q = some e' := by
      intro q e' h hq1 hq2
      have h1 := gprot.ent_prefix hC0 h
      have h2 := (proto.dur_C σ i q hgσ.1 hiσ hq1 (Nat.le_trans hq2 hcd)).2
      rw [hcur, hlog, ← h2]; exact h1
    imodintro
    iexists (.ready (nameOf i) :: w.toks i), [.cidx (nameOf i) (uint.nat c)], ApplyAW i v (uint.nat c) w, σ
    iframe Hlb Hv Hvf
    isplitr
    · ipureintro
      refine ⟨accOk_applyW ac.cfg i v idx (uint.nat c) e w (by omega) hkc
        (hCent idx e he0 (by omega) hkc) hcmd ?_ hwV, aStable_applyW i v (uint.nat c) w, ⟨hiσ, hcd, hwA⟩⟩
      intro q hq1 hq2 e' he'
      obtain ⟨e'', h1, h2⟩ := hn0 q (by omega) hq2
      have := hCent q e'' h1 (by omega) (by omega)
      rw [this] at he'
      cases he'
      exact h2
    iapply tokSet_cons
    iframe Hrd Hts
  have hkd : (atNode (nameOf i) (evApply idx e (uint.nat c))).kind = [] := rfl
  have hed : (atNode (nameOf i) (evApply idx e (uint.nat c))).e = go!"fsm.apply" := rfl
  iapply antV_apply ac simLaws.sync hL hE' γa γr k i hik hk _ (by show go!"fsm.apply" ≠ go!"boot"; decide)
    (cpOk_none (by rw [hkd]; decide) (by rw [hed]; decide) (by rw [hed]; decide)) idx k0 _ hC r hfit0
  iframe Hap0
  iframe #

end law

end HraftAnt
end EtcdGrove
end Perennial
