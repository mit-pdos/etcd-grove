/-
Lean-first (no Rocq counterpart).

# #68 H2b: the store laws (helper sl, 2026-11-30)

The deployment's caller laws of the traced stores (`stWriteLaw`, `logWriteLaw`), at raft's windows (`stWin`,
`logWin`), over the report state `antRV` (helper tv), the role protocol (helper rp, rl: `ant_syncWin`,
`ant_winWithdraw`) and the view against raft's crash state (helper rw: `ant_winView`):

* `antV_writeV`: **a write's report** (tv's `antV_write`, generalized): the acceptance is lent the tracer's half of
  its view (`viewH`, so that it can compare the view with raft's window, `ant_winView`) and may change the view's
  `xfer` (an adoption's, an election's); registered, armed, and from the made token back to the report state;
* `winRes_view`, `srvVq_view`, `stVq_view`: **the window against the view** (`ant_winView` at the window's
  quarters): the view's log, vote term and term are the window's state's, its candidate the window's stable
  store's;
* the acceptances not in `Proto/`: `accOk_stableSetAdoptN` (the adopted term's token of any name: the token's
  position is a server's, `posN_lt`, and not the node's, whose term is below), `accOk_stableSetSame`;
* `ant_stWriteLaw`: **the stable store's law** at every window (helper hw: a leadership transfer's election over one
  hypothesis, `XferH`: at its report the view's `xfer` is set, which the client's TimeoutNow token gives, notes §12.8.d):
  the vote's two writes (its token from the window, `pendAnn`; helper ev: the server's own vote too, raft carrying
  its election's token), an adoption (`accOk_stableSetAdoptN`, the role reported follower from the deposit), an
  election (helper ev, `ant_stElect`: pre-vote off, or a pre-election won, `ant_electQ`, or (helper hw) a transfer,
  `XferH`; the vote fact and the term
  token minted, given back to raft in the window, `stWinB`'s `winPost`), the term written back
  (`sim_stableSetSame`: a window's, or `NewRaft`'s, `stWin`'s third disjunct); a write not waiting for `Attach`
  (`pre`) is `CurrentTerm` set to the boot's term `1`, never an adoption or an election (the view's term is at
  least `1`);
* `ant_logWriteLaw`: **the log store's append law**: a leader's append (`accOk_logStoreLeader`, the role reported
  leader from the deposit, the leadership from the window's `leaderIs`); (helper hi) a follower's (`ant_logFol`, the
  request in flight read from the open entry's pin, helper hj's `vfP`); a configuration entry is never appended
  (`cfgFixed`);
* (helper hi) `ant_logDelLaw`: **the log store's delete law**: a follower's truncation (`ant_logTrunc`); the discards
  and the compaction refuted by raft's `noSnap = false` in their windows.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerTx
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerLead
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.StoreDefs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Flight
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Rx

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

/-! ## Pure: acceptances, views' tokens, events -/

section pure
variable [GooseExts]

/-- A name's position is a server's (a name that is no server's is at `0`). -/
theorem posN_lt {S : State} (n : Str) (h : S.cfg.server ≠ []) : posN S n < S.cfg.server.length := by
  unfold posN State.pos
  cases hk : S.cfg.server.idxOf? n with
  | none => simpa using Nat.pos_of_ne_zero (fun h0 => h (List.eq_nil_of_length_eq_zero h0))
  | some k =>
    obtain ⟨hlt, -⟩ := List.idxOf?_eq_some_iff.mp hk
    simpa using hlt

/-- **stable.set CurrentTerm, adopting `t`, from a term token of any name** (`sim_stableSetAdopt.law`): the
token's position is a server's `j` (`posN_lt`), not the node's (whose term, the view's, is below `t`). -/
theorem accOk_stableSetAdoptN (h : sim_stableSetAdopt.law) (cfg : HraftCheck.Config) (i : SID) (v : NodeV) (n : Str)
    (t : Nat) (hann : v.ann = none) (ht : v.dur.term < t) (hrole : v.role = follower) :
    AccOk cfg i v (atNode (nameOf i) (evStableSetU go!"CurrentTerm" t))
      { v with ann := some (.term t), xfer := false } [.ready (nameOf i), .term n t] [] (fun _ => True) := by
  intro S σ V hS hP hR hi hV htok _
  subst hV
  have hn : TokOk S (.term n t) := htok _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
  simp only [TokOk] at hn
  have hne : S.cfg.server ≠ [] := List.ne_nil_of_mem (hS.mem_server hi)
  have hlt := posN_lt (S := S) n hne
  obtain ⟨j, hj, hjn⟩ := hS.server_name (List.getElem_mem hlt)
  have hpj : posN S (nameOf j) = posN S n := by
    rw [← hjn]; exact posN_of hS.nodup (List.getElem?_eq_getElem hlt)
  have htj : TokOk S (.term (nameOf j) t) := by simp only [TokOk]; rw [hpj]; exact hn
  have hji : j ≠ i := by
    intro e
    rw [e] at hpj
    obtain ⟨k, hN, -, -, hposi⟩ := hS.node hi
    rw [hposi] at hpj
    rw [← hpj, get!_of hN.2.2.1, NodeV.cur_none hann] at hn
    omega
  exact accOk_stableSetAdopt h cfg i j (V i) t hann ht hji hrole S σ V hS hP hR hi rfl
    (fun tk htk => by
      rcases List.mem_cons.1 htk with rfl | h2
      · exact htok _ List.mem_cons_self
      · rw [List.mem_singleton] at h2; subst h2; exact htj) hj

/-- **stable.set CurrentTerm, unchanged** (`sim_stableSetSame.law`). -/
theorem accOk_stableSetSame (h : sim_stableSetSame.law) (cfg : HraftCheck.Config) (i : SID) (v : NodeV)
    (hann : v.ann = none) :
    AccOk cfg i v (atNode (nameOf i) (evStableSetU go!"CurrentTerm" v.dur.term))
      { v with ann := some (.term v.dur.term) } [.ready (nameOf i)] [] (fun _ => True) := by
  intro S σ V hS hP hR hi hV htok _
  subst hV
  obtain ⟨S', hT, hS'⟩ := h cfg S σ V i hS hP hi (htok _ List.mem_cons_self) hann
  exact ⟨S', hT, hS', by simp⟩

/-- A view whose role, term, vote term and candidate are another's has its tokens. -/
theorem viewToks_congr (i : SID) (v v' : NodeV) (hr : v'.role = v.role) (ht : v'.dur.term = v.dur.term)
    (hvt : v'.dur.vterm = v.dur.vterm) (hc : v'.dur.vcand = v.dur.vcand) : viewToks i v' = viewToks i v := by
  unfold viewToks; rw [hr, ht, hvt, hc]

/-- A view of the same role and term that has not voted in its term is entitled to no more. -/
theorem viewToks_sub_noVote (i : SID) (v v' : NodeV) (hr : v'.role = v.role) (ht : v'.dur.term = v.dur.term)
    (hv : v'.dur.vterm ≠ v'.dur.term) : ∀ t ∈ viewToks i v', t ∈ viewToks i v := by
  intro t h
  have hc : ¬(v'.dur.vterm = v'.dur.term ∧ 0 < v'.dur.term ∧ v'.dur.vcand ≠ []) := fun h' => hv h'.1
  unfold viewToks at h ⊢
  simp only [hc, ↓reduceIte, List.append_nil] at h
  rw [hr, ht] at h
  exact List.mem_append_left _ h

/-- A view of no leader that has not voted in its term is entitled to nothing. -/
theorem viewToks_nil (i : SID) (v : NodeV) (hr : v.role ≠ leader) (hv : v.dur.vterm ≠ v.dur.term) :
    viewToks i v = [] := by
  have hc : ¬(v.dur.vterm = v.dur.term ∧ 0 < v.dur.term ∧ v.dur.vcand ≠ []) := fun h' => hv h'.1
  unfold viewToks
  simp only [hr, hc, ↓reduceIte, List.append_nil]

/-- A view that has voted for `c` in its term, its role and term another's: the other's tokens and the vote. -/
theorem viewToks_sub_vote (i c : SID) (v v' : NodeV) (hr : v'.role = v.role) (ht : v'.dur.term = v.dur.term)
    (hc : v'.dur.vcand = c) : ∀ t ∈ viewToks i v', t ∈ viewToks i v ∨ t = .vote (nameOf i) v.dur.term (nameOf c) := by
  intro t h
  unfold viewToks at h ⊢
  rw [hr, ht, hc] at h
  rcases List.mem_append.1 h with h1 | h1
  · exact Or.inl (List.mem_append_left _ h1)
  · split at h1
    · exact Or.inr (List.mem_singleton.1 h1)
    · cases h1

/-- `entryOf` of a log raft holds (terms below `2^63`) is the checker's. -/
theorem entsOf_logOf (es : RLog) (h : ∀ e ∈ es, e.term < 2 ^ 63) : HraftTrace.entsOf es = logOf es := by
  unfold HraftTrace.entsOf logOf
  apply List.map_congr_left
  intro e he
  have h1 : uint.nat (W64 (e.term : Int)) = e.term := by have := h e he; word
  unfold HraftTrace.entOf HraftSim.entOf
  rw [sint_nat _ (by rw [h1]; exact h e he), h1]
  simp only [typeNameV, kindName]
  rfl

theorem nameV_nameOf (c : SID) : nameV c = nameOf c := by unfold nameV nameOf; rfl


/-- (helper ev) **stable.set CurrentTerm, an election** (`accOk_stableSetElect`), also minting the node's term
token of the new term (`TokOk`'s `currentTerm ≥ T`: the checker's term is the view's announced one). -/
theorem accOk_stableSetElectT (h : sim_stableSetElect.law) (cfg : HraftCheck.Config) (i : SID) (v : NodeV)
    (Q : List SID) (hann : v.ann = none) (hrole : v.role = candidate) (hQ : Q.Nodup) (hQi : ∀ j ∈ Q, j ≠ i) :
    AccOk cfg i v (atNode (nameOf i) (evStableSetU go!"CurrentTerm" (v.dur.term + 1)))
      { v with ann := some (.term (v.dur.term + 1)), xfer := false }
      (.ready (nameOf i) :: Q.map (fun j => .fact (preGrantFactOf j i (v.dur.term + 1))))
      [.fact (voteFactOf i (v.dur.term + 1) v.dur.log.length (github_com.hashicorp.raft.proto.lastTerm v.dur.log)),
        .term (nameOf i) ((v.dur.term + 1 : Nat) : Int)]
      (fun σ => cfg.preVote = false ∨ v.xfer = true ∨
        ((∀ j ∈ Q, j ∈ σ.srvs) ∧ σ.srvs.length < 2 * (Q.length + 1))) := by
  intro S σ V hS hP hR hi hV htok hA
  obtain ⟨S', hT, hS', ht⟩ := accOk_stableSetElect h cfg i v Q hann hrole hQ hQi S σ V hS hP hR hi hV htok hA
  refine ⟨S', hT, hS', ?_⟩
  intro t ht'
  rcases List.mem_cons.1 ht' with rfl | ht'
  · exact ht _ List.mem_cons_self
  · rw [List.mem_singleton] at ht'
    subst ht'
    obtain ⟨k, hk⟩ := hS'.nodes i hi
    rw [HraftSim.upd_self] at hk
    show S'.currentTerm[posN S' (nameOf i)]! ≥ _
    rw [posN_of hS'.nodup hk.1, get!_of hk.2.2.1]
    simp [NodeV.cur, Dur.after, Write.apply]

/-- (helper ev) A list without `i` loses at most one element. -/
theorem filter_ne_len (G : List SID) (i : SID) (h : G.Nodup) :
    G.length ≤ (G.filter (fun j => decide (j ≠ i))).length + 1 := by
  induction G with
  | nil => simp
  | cons x xs ih =>
    have hx := List.nodup_cons.1 h
    rw [List.filter_cons]
    by_cases hxi : x = i
    · subst hxi
      have e : xs.filter (fun j => decide (j ≠ x)) = xs :=
        List.filter_eq_self.2 (fun a ha => by
          simp only [ne_eq, decide_eq_true_eq]
          intro e; subst e; exact hx.1 ha)
      rw [if_neg (by simp), e]
      simp
    · have := ih hx.2
      rw [if_pos (by simpa using hxi), List.length_cons, List.length_cons]
      omega

end pure

/-! ## A write's report, the view lent -/

section write
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- **A write's acceptance, the view lent** (`RepAcc` for a write, no ticket): at the view `v` it finds (no write
announced, its term at least `1` and below `2^63`, the role reported, the view's tokens, and the tracer's half of
the view, given back), with the caller's `P`, the report of `ev` accepted to the view `f v`: its `AccOk`, its
token premises, a lower bound `σ1` of raft's state with the protocol premise, and what it keeps once the minted
tokens are in (`Post v`). -/
def RepAccV (ac : AntCtx GF) (γr : SID → GName) (i : SID) (ev : Event) (f : NodeV → NodeV) (P : IProp GF)
    (Post : NodeV → IProp GF) : Prop :=
  ∀ v : NodeV, iprop(⌜v.ann = none⌝ ∗ ⌜1 ≤ v.dur.term ∧ v.dur.term < 2 ^ 63⌝ ∗ roleG γr i v.role ∗
      tokSet ac.γ (viewToks i v) ∗ viewH ac.γ i v ∗ P) ⊢
    |={⊤}=> ∃ (toks nt : List Tok) (A : PState → Prop) (σ1 : PState),
      ⌜AccOk ac.cfg i v (atNode (nameOf i) ev) (f v) toks nt A ∧ AStableT i v A ∧ A σ1⌝ ∗
      tokSet ac.γ toks ∗ gprot.psLb ac.γg σ1 ∗ viewH ac.γ i v ∗ (tokSet ac.γ nt -∗ Post v)

/-- (helper hi, §12.1.A) **A write's acceptance, the view and the report state's half of the flight pin lent**
(`RepAccV` with `vfH` at the view's `flight`, given back): a follower's write reads the view's flight from it. -/
def RepAccVF (ac : AntCtx GF) (γr : SID → GName) (i : SID) (ev : Event) (f : NodeV → NodeV) (dep : Option GName)
    (P : IProp GF) (Post : NodeV → IProp GF) : Prop :=
  ∀ v : NodeV, iprop(⌜v.ann = none⌝ ∗ ⌜1 ≤ v.dur.term ∧ v.dur.term < 2 ^ 63⌝ ∗ roleG γr i v.role ∗
      tokSet ac.γ (viewToks i v) ∗ viewH ac.γ i v ∗ vfH ac.γ i v.flight ∗ xvH ac.γ i (v.xfer, v.tnIn) ∗
      armR ac.γ i dep ∗ P) ⊢
    |={⊤}=> ∃ (toks nt : List Tok) (A : PState → Prop) (σ1 : PState),
      ⌜AccOk ac.cfg i v (atNode (nameOf i) ev) (f v) toks nt A ∧ AStableT i v A ∧ A σ1⌝ ∗
      tokSet ac.γ toks ∗ gprot.psLb ac.γg σ1 ∗ viewH ac.γ i v ∗ vfH ac.γ i v.flight ∗
      xvH ac.γ i ((f v).xfer, (f v).tnIn) ∗ armR ac.γ i dep ∗ (tokSet ac.γ nt -∗ Post v)

/-- (#68 H2b, helper ib: §12.8.f M-7, M-8) **A write's acceptance, the view, the report state's half of the mirror and
the writer's deposit receipt lent** (`RepAccV` with `xvH` at the view's `(xfer, tnIn)`, given back at `f v`'s, and
`armR`): the adoption and the election's term write clear `xfer` (the election reads it first, `XferH`, with the
receipt: no TimeoutNow answer is open while a deposit is in, `SlotOk.frz`). -/
def RepAccVX (ac : AntCtx GF) (γr : SID → GName) (i : SID) (ev : Event) (f : NodeV → NodeV) (dep : Option GName)
    (P : IProp GF) (Post : NodeV → IProp GF) : Prop :=
  ∀ v : NodeV, iprop(⌜v.ann = none⌝ ∗ ⌜1 ≤ v.dur.term ∧ v.dur.term < 2 ^ 63⌝ ∗ roleG γr i v.role ∗
      tokSet ac.γ (viewToks i v) ∗ viewH ac.γ i v ∗ xvH ac.γ i (v.xfer, v.tnIn) ∗ armR ac.γ i dep ∗ P) ⊢
    |={⊤}=> ∃ (toks nt : List Tok) (A : PState → Prop) (σ1 : PState),
      ⌜AccOk ac.cfg i v (atNode (nameOf i) ev) (f v) toks nt A ∧ AStableT i v A ∧ A σ1⌝ ∗
      tokSet ac.γ toks ∗ gprot.psLb ac.γg σ1 ∗ viewH ac.γ i v ∗ xvH ac.γ i ((f v).xfer, (f v).tnIn) ∗
      armR ac.γ i dep ∗ (tokSet ac.γ nt -∗ Post v)

theorem repAccVF_ofX (ac : AntCtx GF) (γr : SID → GName) (i : SID) (ev : Event) (f : NodeV → NodeV)
    (dep : Option GName) (P : IProp GF)
    (Post : NodeV → IProp GF) (h : RepAccVX ac γr i ev f dep P Post) : RepAccVF ac γr i ev f dep P Post := by
  intro v
  iintro ⟨%hann, %ht, Hrole, #Hvt, Hv, Hvf, Hxv, HaR, HP⟩
  imod h v $$ [Hrole Hv Hxv HaR HP] with ⟨%toks, %nt, %A, %σ1, %hacc, #Hts, #Hlb, Hv, Hxv, HaR, HPost⟩
  · iframe Hrole Hvt Hv Hxv HaR HP
    isplitr; · ipureintro; exact hann
    ipureintro; exact ht
  imodintro
  iexists toks, nt, A, σ1
  iframe Hts Hlb Hv Hvf Hxv HaR HPost
  ipureintro; exact hacc

theorem repAccVF_of (ac : AntCtx GF) (γr : SID → GName) (i : SID) (ev : Event) (f : NodeV → NodeV)
    (dep : Option GName) (P : IProp GF)
    (Post : NodeV → IProp GF) (h : RepAccV ac γr i ev f P Post)
    (hxt : ∀ v, ((f v).xfer, (f v).tnIn) = (v.xfer, v.tnIn) := by intro v; rfl) :
    RepAccVF ac γr i ev f dep P Post := by
  intro v
  iintro ⟨%hann, %ht, Hrole, #Hvt, Hv, Hvf, Hxv, HaR, HP⟩
  imod h v $$ [Hrole Hv HP] with ⟨%toks, %nt, %A, %σ1, %hacc, #Hts, #Hlb, Hv, HPost⟩
  · iframe Hrole Hvt Hv HP
    isplitr; · ipureintro; exact hann
    ipureintro; exact ht
  imodintro
  iexists toks, nt, A, σ1
  iframe Hts Hlb Hv Hvf HaR HPost
  rw [hxt v]
  iframe Hxv
  ipureintro; exact hacc

/-- **A write's report** (the store laws' shape): the caller's acceptance at the view it finds, the view lent
(`hC`, to the view `f v`: the write `w` announced, the stores and the role kept; it gives back the role reported,
the tokens of the view after the write, `madeOf (f v)`, its term's bounds, and keeps `W`); the report is
registered, the write armed (`ant_arm`: the store's evidence `antAr`), and from the made token (`antCl`)
disarmed (`ant_disarm`), back to the report state. -/
theorem antV_writeV (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (k : Nat) (i : SID)
    (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64) (ev : Event) (w : Write) (f : NodeV → NodeV)
    (hboot : ev.e ≠ go!"boot") (hcp : CpOk (atNode (nameOf i) ev) cpNone)
    (hf : ∀ v, (f v).dur = v.dur ∧ (f v).ann = some w ∧ (f v).role = v.role) (dep : Option GName) (P W : IProp GF)
    (hC : RepAccVF ac γr i ev f dep P
      (fun v => iprop(roleG γr i v.role ∗ tokSet ac.γ (viewToks i (madeOf (f v))) ∗
        ⌜1 ≤ (madeOf (f v)).dur.term ∧ (madeOf (f v)).dur.term < 2 ^ 63⌝ ∗ ⌜dep = none → w = .term v.dur.term⌝ ∗ W)))
    (r : Nat) (hfit : repFits (repOf (antSCV ac γa γr k i) (r + 1) ev))
    (hfa : ∀ v, (f v).applied = v.applied) (hff : ∀ v, (f v).flight = v.flight) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ P ∗ armR ac.γ i dep ⊢
    emitStep (antSCV ac γa γr k i) ev r
      (fun r' => iprop(W ∗ armR ac.γ i dep ∗ antAr γa i (wop w) ∗
        (antCl γa i (wop w) ={⊤}=∗ antRV ac γa γr i r'))) := by
  iintro ⟨#Hinv, #Hg, #Hrdy, HP, HaR⟩
  iunfold emitStep
  rw [show (antSCV ac γa γr k i).R r = antRV ac γa γr i r from rfl]
  iintro HR Hrc
  iunfold antRV at HR
  icases HR with ⟨%v, Hidle, Hrs, Harm, Hrole, %hann, %ht1, #Hvt, Happ, Hvf, Hxv⟩
  ihave ⟨%hb, Hrs⟩ := receipt_add_one_lt r $$ [Hrc Hrs]
  · iframe Hrc Hrs
  have hle := ReceiptBoundLe.le (GF := GF) (2 ^ 62)
  have hr : r + 1 < 2 ^ 64 := by omega
  iunfold idleTok at Hidle
  icases Hidle with ⟨Hsl, Hview⟩
  imod hC v $$ [Hrole HP Hview Hvf Hxv HaR] with
    ⟨%toks, %nt, %A, %σ1, %hacc, #Hts, #Hlb, Hview, Hvf, Hxv, HaR, HPost⟩
  · iframe Hrole Hvt HP Hview Hvf Hxv HaR
    isplitr; · ipureintro; exact hann
    ipureintro; exact ht1
  obtain ⟨hacc, hst, hA1⟩ := hacc
  ihave Hidle : idleTok ac i r v $$ [Hsl Hview]
  · unfold idleTok; iframe Hsl Hview
  ihave Hcin : cpTkO ac.γ cpNone.1 $$ []
  · simp only [cpNone, cpTkO]; itrivial
  imod ant_register_syncC ac hs hL ⊤ CoPset.subseteq_top hE' k i r v (atNode (nameOf i) ev) (f v) toks nt A cpNone
    σ1 hik hr (hacc.c _) hst hboot (hf v).1 hcp rfl hA1 $$ [Hinv Hidle Hts Hcin Hg Hlb Hrdy] with ⟨Hw, Hsent⟩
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
  imod antV_ack ac γa γr k i hik hk r ev (f v) nt cpNone $$ [Hinv Hsl Hreg Hok] with ⟨Hidle, #Hnt, -⟩
  · iframe Hinv Hok
    unfold waitTokC
    iframe Hsl Hreg
    ipureintro; exact hr'
  ihave ⟨Hrole, #Hvt', %ht2, %hno, HW⟩ := HPost $$ Hnt
  iunfold idleTok at Hidle
  icases Hidle with ⟨Hsl, Hview⟩
  ihave ⟨Hq1, Hq2⟩ := (slotH_split ac.γ i (r + 1)).1 $$ Hsl
  ihave Hev : armEv ac.γ i w (f v) dep $$ [HaR]
  · rcases dep with _ | g
    · simp only [armEv]; ipureintro; rw [(hf v).1]; exact hno rfl
    · simp only [armEv, armR]; iexact HaR
  imod ant_arm ac γa hlk ⊤ CoPset.subseteq_top k i hik (r + 1) (f v) w (hf v).2.1 dep
    $$ [Hinv Hq1 Hview Harm Hreg Hev] with ⟨Harm, Hev⟩
  · iframe Hinv Hq1 Hview Harm Hev
    unfold armRec
    iexists ((atNode (nameOf i) ev, f v, nt, cpNone) : RegV)
    iframe Hreg
    ipureintro; rfl
  imodintro
  dsimp only
  iframe HW
  isplitl [Hev]
  · rcases dep with _ | g
    · simp only [armR]; itrivial
    · simp only [armEv, armR]; iexact Hev
  isplitl [Harm]
  · unfold antAr
    iexists w, r + 1, f v
    iframe Harm
    ipureintro; rfl
  iintro Hcl
  unfold antCl
  icases Hcl with ⟨%w2, %r2, %v2, %hw2, Hcl⟩
  imod ant_disarm ac γa hlk ⊤ CoPset.subseteq_top k i hik r2 v2 w2 $$ [Hinv Hcl]
    with ⟨Harm, Hq, Hview, #Hrec2, %hann2⟩
  · iframe Hinv Hcl
  iunfold armRec at Hrec2
  icases Hrec2 with ⟨%x2, #Hreg2, %hx2⟩
  unfold slotQ
  ihave %hsl := ghostVar_agree _ _ _ _ _ $$ Hq Hq2
  simp only [Prod.mk.injEq, and_true] at hsl
  subst hsl
  unfold regF
  ihave %hxx := ghostMapElem_agree _ _ _ _ _ _ $$ Hreg Hreg2
  subst hxx
  have hv2 : v2 = f v := hx2.symm
  subst hv2
  imodintro
  iunfold antRV
  iexists madeOf (f v)
  rw [show (madeOf (f v)).applied = v.applied from hfa v, show (madeOf (f v)).flight = v.flight from hff v,
    show (madeOf (f v)).xfer = (f v).xfer from rfl, show (madeOf (f v)).tnIn = (f v).tnIn from rfl]
  iframe Hrs Harm Hvt' Happ Hvf Hxv
  isplitl [Hq Hq2 Hview]
  · unfold idleTok
    iframe Hview
    iapply (slotH_split ac.γ i (r + 1)).2
    unfold slotQ
    iframe Hq Hq2
  isplitl [Hrole]
  · rw [show (madeOf (f v)).role = v.role from (hf v).2.2]
    iexact Hrole
  isplitr
  · ipureintro; rfl
  ipureintro; exact ht2

end write

/-! ## The window against the view -/

section view
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

theorem ant_masks : (↑antN : CoPset) ⊆ ⊤ ∧ (↑antCrN : CoPset) ⊆ ⊤ \ ↑antN ∧
    (↑durN : CoPset) ⊆ (⊤ \ ↑antN) \ ↑antCrN ∧ (↑gprotN : CoPset) ⊆ ((⊤ \ ↑antN) \ ↑antCrN) \ ↑durN := by
  unfold antN antCrN durN raftN gprotN
  refine ⟨CoPset.subseteq_top, ?_, ?_, ?_⟩ <;> solve_ndisj

/-- **A write window's state against the view** (`ant_winView` at the window's quarters): the view's log, vote
term and term are the window's state's (no term step pending in a window), its candidate the window's stable
store's, with the state's bounds. -/
theorem winRes_viewX (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (k : Nat) (i : SID)
    (hik : ac.ids[k]? = some i) (rc : RCtx GF) (v : NodeV) (s : SState) (p : Pend) (X : IProp GF) {E : IProp GF} :
    antInv ac ∗ inv antCrN (srvCrashTok rc) ∗ srvDurInvRaw ac.γg rc i ∗ gprot.Inv ac.γg ∗ viewH ac.γ i v ∗
      winResXE ac.γg rc i s p X E ⊢
    |={⊤}=> viewH ac.γ i v ∗ winResXE ac.γg rc i s p X E ∗
      ⌜v.dur.log = s.log ∧ v.dur.vterm = s.vterm ∧ v.dur.term = s.term ∧ s.term < 2 ^ 62 ∧
        s.log.length < 2 ^ 62 ∧ s.vterm ≤ s.term ∧ ∃ D g, winPure s D g p ∧ v.dur.vcand = candD D⌝ := by
  obtain ⟨m0, m1, m2, m3⟩ := ant_masks
  iintro ⟨#Hinv, #Hc, #Hd, #Hg, Hv, HW⟩
  unfold winResXE
  icases HW with ⟨Hpw, Hq, ⟨%D, %g, Hst, %hw⟩, Hrest⟩
  imod ant_winView ac γa hlk ⊤ m0 m1 m2 m3 k i hik rc v iprop(srvVPq rc s none (pendDp p) ∗ stVq rc D g)
    (fun X => X.s = s ∧ X.tp = none ∧ X.D = D)
    (fun X => by
      iintro ⟨⟨Hq, Hst⟩, Hsv, Hsd⟩
      unfold srvVPq stVq
      icombine Hq Hsv gives %e1
      icombine Hst Hsd gives %e2
      have e1' := e1.2
      have e2' := e2.2
      simp only [Prod.mk.injEq] at e1' e2'
      isplitr
      · ipureintro; exact ⟨e1'.1.symm, e1'.2.1.symm, e2'.1.symm⟩
      iframe)
    $$ [Hinv Hc Hd Hg Hv Hq Hst] with ⟨Hv, ⟨Hq, Hst⟩, %X, %hX⟩
  · iframe Hinv Hc Hd Hg Hv Hq Hst
  obtain ⟨⟨hs, htp, hD⟩, h1, h2, h3, h4, h5, -, h7, h8, h9⟩ := hX
  rw [hs] at h1 h2 h7 h8 h9
  rw [hs, htp, hD] at h5
  rw [hD] at h3 h4
  imodintro
  iframe Hv
  isplitl [Hpw Hq Hst Hrest]
  · iframe Hpw Hq Hrest
    iexists D, g
    iframe Hst
    ipureintro; exact hw
  ipureintro
  exact ⟨h1, h2, h3.trans (termDurOk_none' h5), h7, h8, h9, D, g, hw, h4⟩

theorem winRes_view (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (k : Nat) (i : SID)
    (hik : ac.ids[k]? = some i) (rc : RCtx GF) (v : NodeV) (s : SState) (p : Pend) :
    antInv ac ∗ inv antCrN (srvCrashTok rc) ∗ srvDurInvRaw ac.γg rc i ∗ gprot.Inv ac.γg ∗ viewH ac.γ i v ∗
      winRes ac.γg rc i s p ⊢
    |={⊤}=> viewH ac.γ i v ∗ winRes ac.γg rc i s p ∗
      ⌜v.dur.log = s.log ∧ v.dur.vterm = s.vterm ∧ v.dur.term = s.term ∧ s.term < 2 ^ 62 ∧
        s.log.length < 2 ^ 62 ∧ s.vterm ≤ s.term ∧ ∃ D g, winPure s D g p ∧ v.dur.vcand = candD D⌝ := by
  rw [winRes_X]; exact winRes_viewX ac γa hlk k i hik rc v s p _

/-- **The vote-candidate write's state against the view** (its window's quarter `srvVq`, no stable store's). -/
theorem srvVq_view (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (k : Nat) (i : SID)
    (hik : ac.ids[k]? = some i) (rc : RCtx GF) (v : NodeV) (s : SState) :
    antInv ac ∗ inv antCrN (srvCrashTok rc) ∗ srvDurInvRaw ac.γg rc i ∗ gprot.Inv ac.γg ∗ viewH ac.γ i v ∗
      srvVq rc s ⊢
    |={⊤}=> viewH ac.γ i v ∗ srvVq rc s ∗
      ⌜v.dur.log = s.log ∧ v.dur.vterm = s.vterm ∧ v.dur.term = s.term ∧ s.term < 2 ^ 62⌝ := by
  obtain ⟨m0, m1, m2, m3⟩ := ant_masks
  iintro ⟨#Hinv, #Hc, #Hd, #Hg, Hv, Hq⟩
  imod ant_winView ac γa hlk ⊤ m0 m1 m2 m3 k i hik rc v (srvVq rc s)
    (fun X => X.s = s ∧ X.tp = none)
    (fun X => by
      iintro ⟨Hq, Hsv, Hsd⟩
      unfold srvVq
      icombine Hq Hsv gives %e1
      have e1' := e1.2
      simp only [Prod.mk.injEq] at e1'
      isplitr
      · ipureintro; exact ⟨e1'.1.symm, e1'.2.1.symm⟩
      iframe)
    $$ [Hinv Hc Hd Hg Hv Hq] with ⟨Hv, Hq, %X, %hX⟩
  · iframe Hinv Hc Hd Hg Hv Hq
  obtain ⟨⟨hs, htp⟩, h1, h2, h3, -, h5, -, h7, -, -⟩ := hX
  rw [hs] at h1 h2 h7
  rw [hs, htp] at h5
  imodintro
  iframe Hv Hq
  ipureintro
  exact ⟨h1, h2, h3.trans (termDurOk_none' h5), h7⟩

/-- **A stable store's quarter against the view** (`stWin`'s third disjunct): the view's term is the store's. -/
theorem stVq_view (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (k : Nat) (i : SID)
    (hik : ac.ids[k]? = some i) (rc : RCtx GF) (v : NodeV) (D : StableAbs) (g : w64) :
    antInv ac ∗ inv antCrN (srvCrashTok rc) ∗ srvDurInvRaw ac.γg rc i ∗ gprot.Inv ac.γg ∗ viewH ac.γ i v ∗
      stVq rc D g ⊢
    |={⊤}=> viewH ac.γ i v ∗ stVq rc D g ∗ ⌜v.dur.term = curTermD D⌝ := by
  obtain ⟨m0, m1, m2, m3⟩ := ant_masks
  iintro ⟨#Hinv, #Hc, #Hd, #Hg, Hv, Hq⟩
  imod ant_winView ac γa hlk ⊤ m0 m1 m2 m3 k i hik rc v (stVq rc D g) (fun X => X.D = D)
    (fun X => by
      iintro ⟨Hq, Hsv, Hsd⟩
      unfold stVq
      icombine Hq Hsd gives %e1
      have e1' := e1.2
      simp only [Prod.mk.injEq] at e1'
      isplitr
      · ipureintro; exact e1'.1.symm
      iframe)
    $$ [Hinv Hc Hd Hg Hv Hq] with ⟨Hv, Hq, %X, %hX⟩
  · iframe Hinv Hc Hd Hg Hv Hq
  obtain ⟨hD, -, -, h3, -⟩ := hX
  rw [hD] at h3
  imodintro
  iframe Hv Hq
  ipureintro; exact h3

/-- (helper hi, §12.1.A) **Raft's state now, at a server's own state, with a request valid**: a lower bound `σ` at
which `i`'s protocol state is `s` (its `srvOwn`) and the request is valid. -/
theorem srvOwn_aeNow (γ : GNames) (E : CoPset) (hE : ↑gprotN ⊆ E) (i : SID) (s : SState) (T prev pt : Nat)
    (ents : RLog) (lci : Nat) :
    gprot.Inv (GF := GF) γ ∗ (srvOwn γ i s ∗ gprot.aeValid γ T prev pt ents lci) ⊢
      |={E}=> srvOwn γ i s ∗ ∃ σ : PState, ⌜gprot.GInv γ σ ∧ AEok σ T prev pt ents lci ∧ σ.srv i = s ∧
        i ∈ σ.srvs⌝ ∗ gprot.psLb γ σ := by
  apply gprot.Inv_read γ E hE
  intro σ
  iintro ⟨Hb, Ho, #Hv⟩
  ihave ⟨Hb, #Hlb⟩ := gprot.InvBody_psLb γ σ $$ Hb
  unfold gprot.InvBody
  icases Hb with ⟨%hg, Hh, Hs, Hr, Hcc⟩
  ihave ⟨Hh, %hae⟩ := gprot.H_AEok γ σ T prev pt ents lci $$ [Hh Hv]
  · iframe Hh Hv
  ihave ⟨Hh, Hi, Hcl, Ho, %hh⟩ := gprot.srvOwn_peek γ σ hg i s $$ [Hh Hs Ho]
  · iframe Hh Hs Ho
  ihave Hs := Hcl $$ Hi
  iframe Ho
  isplitl [Hh Hs Hr Hcc]
  · iframe Hh Hs Hr Hcc; ipureintro; exact hg
  iexists σ
  iframe Hlb
  ipureintro
  exact ⟨hg, hae, hh.2, by rw [hg.2.1]; exact hh.1⟩

/-- (helper hi, §12.1.A) **A follower write's window, against raft's state now**: with raft's crash token in the
deployment's invariant, the window's quarter of raft's state `s` and the request's validity give a lower bound `σ` at
which `i`'s state is `s` (so its term is the view's) and the request is valid. -/
theorem ant_winNow (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (tp : Option TermPend)
    (dp : Option DiscPend) (T prev pt : Nat) (ents : RLog) (lci : Nat) :
    inv antCrN (srvCrashTok rc) ∗ srvDurInvRaw γ rc i ∗ gprot.Inv γ ∗ srvVPq rc s tp dp ∗
      gprot.aeValid γ T prev pt ents lci ⊢
    |={⊤}=> srvVPq rc s tp dp ∗ ∃ σ : PState, ⌜gprot.GInv γ σ ∧ AEok σ T prev pt ents lci ∧ σ.srv i = s ∧
        i ∈ σ.srvs⌝ ∗ gprot.psLb γ σ := by
  obtain ⟨hE1, hE2, hE3⟩ := srvV_masks
  iintro ⟨#Hc, #Hd, #Hg, Hv, #Hae⟩
  imod inv_acc_timeless hE1 $$ Hc with ⟨Htok, Hccl⟩
  unfold srvDurInvRaw
  imod inv_acc hE2 $$ Hd with ⟨HB, Hdcl⟩
  icases later_or.1 $$ HB with (HX | HC)
  rotate_left
  · icases HC with ⟨-, >Htok2⟩
    unfold srvCrashTok
    icombine Htok Htok2 gives %h
    exact absurd h.1 (Qp_one_add_not_le _)
  imod later_exists_except0 $$ HX with ⟨%X, HX⟩
  ihave HX := later_mono (durBody_peek γ rc i X) $$ HX
  icases HX with ⟨⟨>Ho, >Hsv, >Hst, >Him, >%hX⟩, Hk⟩
  ihave %hx : ⌜X.s = s⌝ $$ [Hsv Hv]
  · unfold srvVPq
    icombine Hsv Hv gives %h
    have h := h.2
    simp only [Prod.mk.injEq] at h
    ipureintro; exact h.1
  subst hx
  imod srvOwn_aeNow γ _ hE3 i X.s T prev pt ents lci $$ [Hg Ho Hae] with ⟨Ho, %σ, %hσ, #Hlb⟩
  · iframe Hg Ho Hae
  imod Hdcl $$ [Ho Hsv Hst Him Hk] with -
  · inext
    ileft
    iexists X
    iapply Hk $$ Ho Hsv Hst Him
  imod Hccl $$ Htok with -
  imodintro
  iframe Hv
  iexists σ
  iframe Hlb
  ipureintro; exact hσ

/-- (helper hi, §12.1.A L1', L2') **A follower write's window reads the view's flight**: with raft's flight token at
an append (the window's, `winFlight`) and the report state's half of the pin, the open pending entry is the append's,
whose `vfP` (helper hj) holds a quarter of the pin at its fact. -/
theorem ant_vfWin (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (i : SID)
    (hi : i ∈ ac.ids) (snd : SID) (T prev pt : Nat) (ents : RLog) (lci : Nat) (fv : Option Fact) :
    antInv ac ∗ ftH ac.γ i (some (.ae snd T prev pt ents lci)) ∗ vfH ac.γ i fv ⊢
      |={⊤}=> ftH ac.γ i (some (.ae snd T prev pt ents lci)) ∗ vfH ac.γ i fv ∗
        ⌜fv = some (aeFact snd i T prev pt ents lci)⌝ := by
  iintro ⟨#Hinv, Hft, Hv⟩
  imod ant_slotAcc ac γa hlk ⊤ (by simp) i hi $$ Hinv with ⟨%m0, Hq0, Hsl, Hcl⟩
  iunfold srvSlot at Hsl
  icases Hsl with ⟨%a, %Md, %kc, %F, %FD, %EE, %o, Ha, Hdep, HMd, Hmd, HF, HFD, Hc, Hfrt, HE, Hx, %hok⟩
  iunfold slotX at Hx
  icases Hx with ⟨%f, %RP, Hf, Hfb, Hrp, Hrpm, Hvo, Hta, %hx⟩
  unfold ftH
  ihave %hf := ghostVar_agree _ _ _ _ _ $$ Hf Hft
  subst hf
  obtain ⟨k, e, ho, he, -, hem⟩ := hx.1 _ rfl
  subst ho
  irevert Hvo
  rw [openMsg_open he, hem]
  simp only [vfO, vfP]
  iintro ⟨Hq, #Hlt, %hne⟩
  unfold vfQ vfH
  ihave %hfv := ghostVar_agree _ _ _ _ _ $$ Hq Hv
  ihave Hvo : vfO ac.γ i (openMsg EE (some k)) $$ [Hq]
  · rw [openMsg_open he, hem]
    simp only [vfO, vfP, vfQ]
    iframe Hq Hlt
    ipureintro; exact hne
  imod Hcl $$ Hq0 [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hf Hfb Hrp Hrpm Hvo Hta] with -
  · unfold srvSlot
    iexists a, Md, kc, F, FD, EE, some k
    iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE
    isplitl [Hf Hfb Hrp Hrpm Hvo Hta]
    · unfold slotX
      iexists some (.ae snd T prev pt ents lci), RP
      unfold ftH
      iframe Hf Hfb Hrp Hrpm Hvo Hta
      ipureintro; exact hx
    ipureintro; exact hok
  imodintro
  iframe Hft Hv
  ipureintro; exact hfv.symm

end view

/-! ## Pure: the events and the leader's acceptance -/

section pure2
variable [GooseExts]

theorem evStableSetUV_eq (kb : List w8) (x : w64) (h : uint.nat x < 2 ^ 63) :
    evStableSetUV kb x = evStableSetU kb (uint.nat x) := by
  unfold evStableSetUV evStableSetU; rw [sint_nat _ h]

theorem evLogStoreV_eq (first : Nat) (es : RLog) (h1 : first < 2 ^ 63) (h2 : ∀ e ∈ es, e.term < 2 ^ 63) :
    evLogStoreV (W64 (first : Int)) (HraftTrace.entsOf es) = evLogStore first es := by
  have h0 : uint.nat (W64 (first : Int)) = first := by word
  unfold evLogStoreV evLogStore
  rw [sint_nat _ (by rw [h0]; exact h1), h0, entsOf_logOf es h2]

/-- **log.store, a leader's append**, its premise stable as a lower bound of the term (`Sim`'s `term` bounds it
above by the view's). -/
theorem accOk_logStoreLeader' (h : sim_logStoreLeader.law) (cfg : HraftCheck.Config) (i : SID) (v : NodeV)
    (es : RLog) (hann : v.ann = none) (hrole : v.role = leader) (hes : es ≠ [])
    (hterm : ∀ e ∈ es, e.term = v.dur.term) :
    AccOk cfg i v (atNode (nameOf i) (evLogStore (v.dur.log.length + 1) es))
      { v with ann := some (.store (v.dur.log.length + 1) es) } [.ready (nameOf i)] []
      (fun σ => σ.leader v.dur.term = some i ∧ v.dur.term ≤ σ.term i ∧ i ∈ σ.srvs) := by
  intro S σ V hS hP hR hi hV htok hA
  have hle := (hS.term i hi).1
  rw [hV] at hle
  exact accOk_logStoreLeader h cfg i v es hann hrole hes hterm S σ V hS hP hR hi hV htok
    ⟨hA.1, by omega, hA.2.2⟩

theorem aStableT_leader' (i : SID) (v : NodeV) :
    AStableT i v (fun σ => σ.leader v.dur.term = some i ∧ v.dur.term ≤ σ.term i ∧ i ∈ σ.srvs) := by
  intro σ σ' h hg _ _
  obtain ⟨hs, _, hl, _, _, _, _, _, _, ht, _⟩ := hg
  refine ⟨hl _ _ h.1, ?_, ?_⟩
  · have h1 := ht i h.2.2; omega
  · rw [hs]; exact h.2.2

/-- (helper hi, §12.1.A) **The follower's writes' protocol premise**: the request in flight is valid in the view's
term, which is the node's term (`Sim` bounds it above), a server. -/
def FolA (i : SID) (v : NodeV) (prev pt : Nat) (ents : RLog) (lci : Nat) (σ : PState) : Prop :=
  AEok σ v.dur.term prev pt ents lci ∧ v.dur.term ≤ σ.term i ∧ i ∈ σ.srvs

theorem aStable_fol (i : SID) (v : NodeV) (prev pt : Nat) (ents : RLog) (lci : Nat) :
    AStableT i v (FolA i v prev pt ents lci) := by
  intro σ σ' h hg _ _
  have hg' := hg
  obtain ⟨hs, _, _, _, _, _, _, _, _, ht, _⟩ := hg
  refine ⟨AEok_growsH hg' h.1, ?_, ?_⟩
  · have := ht i h.2.2; have := h.2.1; omega
  · rw [hs]; exact h.2.2

/-- (helper hi, §12.1.A L1') **log.store, a follower's append** (`sim_logStoreFollower.law`): the request in flight
(the view's), its previous entry matched, its first `j` entries in the log, which ends at `prev + j`. -/
theorem accOk_logStoreFollower (h : sim_logStoreFollower.law) (cfg : HraftCheck.Config) (i src : SID) (v : NodeV)
    (prev pt : Nat) (ents : RLog) (lci j : Nat) (hann : v.ann = none) (hrole : v.role ≠ leader)
    (hfl : v.flight = some (aeFact src i v.dur.term prev pt ents lci)) (hpm : prevMatch v.dur.log prev pt)
    (hmu : matchedUpTo v.dur.log prev ents j) (hj : j < ents.length) (hlen : v.dur.log.length = prev + j) :
    AccOk cfg i v (atNode (nameOf i) (evLogStore (prev + j + 1) (ents.drop j)))
      { v with ann := some (.store (prev + j + 1) (ents.drop j)) } [.ready (nameOf i)] []
      (FolA i v prev pt ents lci) := by
  intro S σ V hS hP hR hi hV htok hA
  have hle := (hS.term i hi).1
  rw [hV] at hle
  subst hV
  obtain ⟨S', hT, hS'⟩ := h cfg S σ V i src prev pt ents lci j hS hP hi (htok _ List.mem_cons_self) hann hrole
    (by have := hA.2.1; omega) hfl hA.1 hpm hmu hj hlen
  exact ⟨S', hT, hS', by simp⟩

/-- (helper hi, §12.1.A L2') **log.delete, a follower's truncation**, as the tracer reports it (`delEvV`: the store's
`FirstIndex()` read `first` and a commit `c`, both free: the binding's `LogDelete` reads neither), from
`sim_logDelete`'s core (`sim_logDelete.law` fixes `first = 1`; its proof does not read it). -/
theorem accOk_logDeleteV (cfg : HraftCheck.Config) (i src : SID) (v : NodeV) (prev pt : Nat) (ents : RLog)
    (lci j : Nat) (mn mx first : w64) (c : Option w64) (a b : Nat) (hann : v.ann = none)
    (hfl : v.flight = some (aeFact src i v.dur.term prev pt ents lci)) (hpm : prevMatch v.dur.log prev pt)
    (hmu : matchedUpTo v.dur.log prev ents j) (hj : j < ents.length) (ha : a = prev + 1 + j)
    (hb : b = v.dur.log.length) (hle : a ≤ b)
    (hconf : github_com.hashicorp.raft.proto.termAt v.dur.log a ≠ github_com.hashicorp.raft.proto.termAt ents (j + 1))
    (hmn : sint.Z mn = (a : Int)) (hmx : sint.Z mx = (b : Int)) :
    AccOk cfg i v (atNode (nameOf i) (delEvV mn mx first c)) { v with ann := some (.del a b) } [.ready (nameOf i)] []
      (FolA i v prev pt ents lci) := by
  subst ha hb
  intro S σ V hS hP hR hi hV htok hA
  have hle' := (hS.term i hi).1
  rw [hV] at hle'
  subst hV
  have hterm : σ.term i = (V i).dur.term := by have := hA.2.1; omega
  have hmem : aeFact src i (V i).dur.term prev pt ents lci ∈ S.msgs :=
    hS.flight_msgs hi hfl (by rw [NodeV.cur_none hann]; exact Int.le_refl _)
  cases c with
  | none =>
    have hh : (atNode (nameOf i) (delEvV mn mx first none)).has = fE ||| fFrom ||| fTo ||| fFirst ||| fNode := rfl
    obtain ⟨S', hT, hS'⟩ := sim_logDelete_core (atNode (nameOf i) (delEvV mn mx first none))
      (e_ok (by rw [hh]; decide) rfl) (node_ok (by rw [hh]; decide) rfl)
      (by rw [from_ok (by rw [hh]; decide) rfl]; exact congrArg _ hmn)
      (by rw [to_ok (by rw [hh]; decide) rfl]; exact congrArg _ hmx)
      hS hP hi (htok _ List.mem_cons_self) hann hterm hfl hmem hA.1 hpm hmu hj hle hconf
    exact ⟨S', hT, hS', by simp⟩
  | some c0 =>
    have hh : (atNode (nameOf i) (delEvV mn mx first (some c0))).has =
        fE ||| fFrom ||| fTo ||| fFirst ||| fCommit ||| fNode := rfl
    obtain ⟨S', hT, hS'⟩ := sim_logDelete_core (atNode (nameOf i) (delEvV mn mx first (some c0)))
      (e_ok (by rw [hh]; decide) rfl) (node_ok (by rw [hh]; decide) rfl)
      (by rw [from_ok (by rw [hh]; decide) rfl]; exact congrArg _ hmn)
      (by rw [to_ok (by rw [hh]; decide) rfl]; exact congrArg _ hmx)
      hS hP hi (htok _ List.mem_cons_self) hann hterm hfl hmem hA.1 hpm hmu hj hle hconf
    exact ⟨S', hT, hS', by simp⟩

end pure2

/-! ## The store laws -/

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- **The store laws' hypotheses** on the tracer of node `i` (its sink the deployment's, `roleMu`'s ghost
`antRoleR`, raft's hooks the tracer's: the role mirror, the vote and term tokens, the image hooks `antAr`/`antCl`)
and the report protocol's context. -/
structure SlHyp (ac : AntCtx GF) (γa γr : SID → GName) (γo : GName) (γd : RoleD) (k : Nat) (i : SID) (LF : SID → IProp GF)
    (tc : TracerCtx GF) : Prop where
  hs : sim_sync.law
  hL : LinkSync ac
  hE' : ac.linkMask ⊆ ⊤ \ ↑antN
  hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa
  hik : ac.ids[k]? = some i
  hk : k + 1 < 2 ^ 64
  hsc : tc.sc = antSCV ac γa γr k i
  hrR : tc.roleR = antRoleR ac.γ ac.γg γr γo i
  /-- (helper lcd) raft's election hooks are the deployment's at `i`'s names -/
  hel : ElAt tc.rc i ac.γ ac.γg γd
  /-- (helper lcd) the run's configuration is fixed -/
  hfx : ac.γg.cfgFixed = true
  hi : tc.i = i
  hγ : tc.γ = ac.γg
  hsz : AntSizes ac
  hvote : tc.rc.hk.net.vote = fun c T li lt => tokF ac.γ (.fact (voteFactOf c T li lt))
  hterm : tc.rc.hk.net.term = fun j (t : Nat) => tokF ac.γ (.term (nameOf j) (t : Int))
  har : tc.rc.hk.img.ar = antAr γa
  hcl : tc.rc.hk.img.cl = antCl γa
  /-- (helper ev) the responses' annotations are the tracer's (`pgAnn`'s pre-grant tokens) -/
  hresp : tc.rc.hk.net.resp = fun j m ok _ => respTok ac.γ j m ok
  /-- (helper ev) raft's pre-vote flag is the checker's (helper la's per-context premise) -/
  hpvd : tc.rc.pvd = !ac.cfg.preVote
  /-- (helper ha) the tracer's cell is the σ link's (`cellH`), the windows' receipts the deposit slot's (`antWb`) -/
  hcell : tc.cellR = cellH ac.γ i
  hwb : tc.rc.hk.img.wb = antWb ac.γ
  /-- (helper hi) raft's flight token is the σ link's (`ftH`), and raft takes no snapshot (`noSnap`) -/
  hfl : tc.rc.hk.net.flight = fun j m => ftH ac.γ j (some m)
  hns : tc.rc.hk.noSnap = true

/-- The store laws' persistent context: the report protocol's invariant, raft's, the node's readiness, its role
invariant, raft's crash token's invariant and raft's crash invariant. -/
def slCtx (ac : AntCtx GF) (γr : SID → GName) (γo : GName) (γd : RoleD) (tc : TracerCtx GF) (i : SID) : IProp GF :=
  iprop(antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI ac.γ ac.γg γr γo γd tc.rc i) ∗
    inv antCrN (srvCrashTok tc.rc) ∗ srvDurInvRaw ac.γg tc.rc i)

instance slCtx_persistent ac γr γo γd tc i : Persistent (slCtx (GF := GF) ac γr γo γd tc i) := by
  unfold slCtx; infer_instance

/-- A report's step, its continuation weakened (`RxDefs`' `emitStep_wand`, here). -/
theorem emitStep_wand' (sc : SinkCtx GF) (ev : Event) (r : Nat) (Q Q' : Nat → IProp GF) :
    emitStep sc ev r Q ⊢ (∀ r', Q r' -∗ Q' r') -∗ emitStep sc ev r Q' := by
  iintro Hs Hw
  iunfold emitStep at Hs
  iunfold emitStep
  iintro HR Hrc
  imod Hs $$ HR Hrc with ⟨%Hfit, Hsent, Hk⟩
  imodintro
  iframe Hsent
  isplitr
  · ipureintro; exact Hfit
  iintro #Hok
  imod Hk $$ Hok with HQ
  imodintro
  iapply Hw $$ %(r + 1) HQ

/-- A write's step in the store laws' shape (`stWriteLaw`'s body after the sync). -/
def wrStep (tc : TracerCtx GF) (ev : Event) (Wop Arop Clop : IProp GF) : IProp GF :=
  iprop(∀ r : Nat, emitStep tc.sc ev r (fun r' => iprop(Wop ∗ Arop ∗ (Clop ={⊤}=∗ tc.sc.R r'))))

/-- **A write's step from `antV_writeV`**, at the store's evidence `Ar op = antAr (wop w)` (helper hi: the acceptance
lent the flight pin too). -/
theorem ant_wrStepF (ac : AntCtx GF) (γa γr : SID → GName) (γo : GName) (γd : RoleD) (k : Nat) (i : SID)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (H : SlHyp ac γa γr γo γd k i LF tc) (ev : Event) (w : Write)
    (f : NodeV → NodeV) (hboot : ev.e ≠ go!"boot") (hcp : CpOk (atNode (nameOf i) ev) cpNone)
    (hf : ∀ v, (f v).dur = v.dur ∧ (f v).ann = some w ∧ (f v).role = v.role) (dep : Option GName) (P Wop : IProp GF)
    (op : WOp) (hw : wop w = op)
    (hC : RepAccVF ac γr i ev f dep P
      (fun v => iprop(roleG γr i v.role ∗ tokSet ac.γ (viewToks i (madeOf (f v))) ∗
        ⌜1 ≤ (madeOf (f v)).dur.term ∧ (madeOf (f v)).dur.term < 2 ^ 63⌝ ∗ ⌜dep = none → w = .term v.dur.term⌝ ∗
        (armR ac.γ i dep -∗ Wop))))
    (hfit : ∀ r, repFits (repOf (antSCV ac γa γr k i) (r + 1) ev))
    (hfa : ∀ v, (f v).applied = v.applied := by intro v; rfl)
    (hff : ∀ v, (f v).flight = v.flight := by intro v; rfl) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ P ∗ armR ac.γ i dep ⊢
      wrStep tc ev Wop (tc.rc.hk.img.ar i op) (tc.rc.hk.img.cl i op) := by
  unfold wrStep
  rw [H.hsc, H.har, H.hcl, antSCV_R, ← hw]
  iintro ⟨#Hinv, #Hg, #Hrd, HP, HaR⟩ %r
  ihave Hs := antV_writeV ac H.hs H.hL H.hE' γa γr H.hlk k i H.hik H.hk ev w f hboot hcp hf dep P
    iprop(armR ac.γ i dep -∗ Wop) hC r (hfit r) hfa hff $$ [HP HaR]
  · iframe Hinv Hg Hrd HP HaR
  iapply emitStep_wand' $$ Hs
  iintro %r' ⟨HW, HaR, Har, Hcl⟩
  iframe Har Hcl
  iapply HW $$ HaR

/-- **A write's step from `antV_writeV`**, at the store's evidence `Ar op = antAr (wop w)`. -/
theorem ant_wrStep (ac : AntCtx GF) (γa γr : SID → GName) (γo : GName) (γd : RoleD) (k : Nat) (i : SID)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (H : SlHyp ac γa γr γo γd k i LF tc) (ev : Event) (w : Write)
    (f : NodeV → NodeV) (hboot : ev.e ≠ go!"boot") (hcp : CpOk (atNode (nameOf i) ev) cpNone)
    (hf : ∀ v, (f v).dur = v.dur ∧ (f v).ann = some w ∧ (f v).role = v.role) (dep : Option GName) (P Wop : IProp GF)
    (op : WOp) (hw : wop w = op)
    (hC : RepAccV ac γr i ev f P
      (fun v => iprop(roleG γr i v.role ∗ tokSet ac.γ (viewToks i (madeOf (f v))) ∗
        ⌜1 ≤ (madeOf (f v)).dur.term ∧ (madeOf (f v)).dur.term < 2 ^ 63⌝ ∗ ⌜dep = none → w = .term v.dur.term⌝ ∗
        (armR ac.γ i dep -∗ Wop))))
    (hfit : ∀ r, repFits (repOf (antSCV ac γa γr k i) (r + 1) ev))
    (hfa : ∀ v, (f v).applied = v.applied := by intro v; rfl)
    (hff : ∀ v, (f v).flight = v.flight := by intro v; rfl)
    (hxt : ∀ v, ((f v).xfer, (f v).tnIn) = (v.xfer, v.tnIn) := by intro v; rfl) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ P ∗ armR ac.γ i dep ⊢
      wrStep tc ev Wop (tc.rc.hk.img.ar i op) (tc.rc.hk.img.cl i op) :=
  ant_wrStepF ac γa γr γo γd k i LF tc H ev w f hboot hcp hf dep P Wop op hw (repAccVF_of _ _ _ _ _ _ _ _ hC hxt) hfit hfa
    hff

/-- (#68 H2b, helper ib) `ant_wrStep` with the mirror lent to the acceptance (`RepAccVX`: the adoption, the election). -/
theorem ant_wrStepX (ac : AntCtx GF) (γa γr : SID → GName) (γo : GName) (γd : RoleD) (k : Nat) (i : SID)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (H : SlHyp ac γa γr γo γd k i LF tc) (ev : Event) (w : Write)
    (f : NodeV → NodeV) (hboot : ev.e ≠ go!"boot") (hcp : CpOk (atNode (nameOf i) ev) cpNone)
    (hf : ∀ v, (f v).dur = v.dur ∧ (f v).ann = some w ∧ (f v).role = v.role) (dep : Option GName) (P Wop : IProp GF)
    (op : WOp) (hw : wop w = op)
    (hC : RepAccVX ac γr i ev f dep P
      (fun v => iprop(roleG γr i v.role ∗ tokSet ac.γ (viewToks i (madeOf (f v))) ∗
        ⌜1 ≤ (madeOf (f v)).dur.term ∧ (madeOf (f v)).dur.term < 2 ^ 63⌝ ∗ ⌜dep = none → w = .term v.dur.term⌝ ∗
        (armR ac.γ i dep -∗ Wop))))
    (hfit : ∀ r, repFits (repOf (antSCV ac γa γr k i) (r + 1) ev))
    (hfa : ∀ v, (f v).applied = v.applied := by intro v; rfl)
    (hff : ∀ v, (f v).flight = v.flight := by intro v; rfl) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ P ∗ armR ac.γ i dep ⊢
      wrStep tc ev Wop (tc.rc.hk.img.ar i op) (tc.rc.hk.img.cl i op) :=
  ant_wrStepF ac γa γr γo γd k i LF tc H ev w f hboot hcp hf dep P Wop op hw (repAccVF_ofX _ _ _ _ _ _ _ _ hC) hfit hfa
    hff

/-- **A plain sync** (`beforeWrite`'s, for a write whose window holds no role quarter): nothing deposited. -/
theorem ant_syncPlain (ac : AntCtx GF) (γa γr : SID → GName) (γo : GName) (γd : RoleD) (k : Nat) (i : SID)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (H : SlHyp ac γa γr γo γd k i LF tc) (pre : Bool) (W : IProp GF) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI ac.γ ac.γg γr γo γd tc.rc i) ∗
      inv antCrN (srvCrashTok tc.rc) ∗ srvDurInvRaw ac.γg tc.rc i ∗ W ⊢
      syncArgPre tc pre W := by
  have HS : antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI ac.γ ac.γg γr γo γd tc.rc i) ∗
      inv antCrN (srvCrashTok tc.rc) ∗ srvDurInvRaw ac.γg tc.rc i ∗ W ⊢
      syncStep tc W :=
    ant_syncGen ac H.hs H.hL H.hE' γa γr H.hlk H.hfx γo γd k i H.hik H.hk tc H.hsc H.hrR H.hcell H.hel H.hi H.hresp H.hsz W W
      (fun _ => W) (fun st => by iintro ⟨HW, Hc⟩; iframe HW Hc)
      (fun st opn pin lt role _ _ => by
        iintro ⟨-, -, HW, Hq, Hx⟩
        imodintro
        iframe Hq HW
        iexists _, _; iexact Hx)
  cases pre
  · exact HS
  · unfold syncArgPre
    iintro ⟨#Hinv, #Hg, #Hrd, #Hsi, #Hcr, #Hdi, HW⟩
    isplit
    · iexact HW
    · iapply HS; iframe Hinv Hg Hrd Hsi Hcr Hdi HW

/-- What a writer's sync leaves (`ant_syncWin` at `W := True`): the deposit's token, or (no sync: `pre`) the
role quarter, with the rest of the window. -/
def synced (γd : RoleD) (rc : RCtx GF) (st : w32) (pre : Bool) (Wr : IProp GF) : IProp GF :=
  iprop((depTok γd st ∗ ((roleW rc st -∗ Wr) ∗ iprop(True))) ∨
    (roleW rc st ∗ ((roleW rc st -∗ Wr) ∗ iprop(True)) ∗ ⌜pre = true⌝))

/-- **The window back after the sync's deposit** (`ant_winWithdraw`), or (no sync: `pre`) from the quarter kept. -/
theorem ant_winBackX (γr : SID → GName) (γo : GName) (γd : RoleD) (γn : AntNames) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState)
    (p : Pend) (X : IProp GF) {E : IProp GF} (st : w32) (hst : winRoleOk s p st) (pre : Bool) (a : Str) :
    inv roleRN (roleSI γn γ γr γo γd rc i) ∗ synced γd rc st pre (winResXE γ rc i s p X E) ∗ roleG γr i a ⊢
      |={⊤}=> winResXE γ rc i s p X E ∗ roleG γr i a ∗ ((⌜roleOkV s p a⌝ ∗ synW γd) ∨ ⌜pre = true⌝) := by
  unfold synced
  iintro ⟨#Hsi, (⟨Hd, Hcl, -⟩ | ⟨Hw, ⟨Hcl, -⟩, %hp⟩), Hg⟩
  · imod ant_winWithdrawX γr γo γd γn γ rc i s p X st hst a $$ [Hsi Hd Hcl Hg] with ⟨HW, Hg, %h, #Hsw⟩
    · iframe Hsi Hd Hcl Hg
    imodintro
    iframe HW Hg
    ileft; iframe Hsw; ipureintro; exact h
  · imodintro
    iframe Hg
    isplitl [Hcl Hw]
    · iapply Hcl $$ Hw
    iright; ipureintro; exact hp

theorem ant_winBack (γr : SID → GName) (γo : GName) (γd : RoleD) (γn : AntNames) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState)
    (p : Pend) (st : w32) (hst : winRoleOk s p st) (pre : Bool) (a : Str) :
    inv roleRN (roleSI γn γ γr γo γd rc i) ∗ synced γd rc st pre (winRes γ rc i s p) ∗ roleG γr i a ⊢
      |={⊤}=> winRes γ rc i s p ∗ roleG γr i a ∗ ((⌜roleOkV s p a⌝ ∗ synW γd) ∨ ⌜pre = true⌝) := by
  rw [winRes_X]; exact ant_winBackX γr γo γd γn γ rc i s p _ st hst pre a

/-- (helper ha) A quarter of raft's pending-write record at the step `p`. -/
abbrev pwQ (rc : RCtx GF) (p : Pend) : IProp GF := ghostVar rc.dur.pw (1 : Qp).half.half (some p)

/-- (helper ha, design (b)) **A window's second quarter apart** (a write's, not a discard's). -/
theorem winRes_take (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (p : Pend) (hp : ∀ d, p ≠ .discard d) :
    winRes γ rc i s p ⊢ winResX γ rc i s p (pwQ rc p) ∗ (pwQ rc p ∨ rc.hk.img.wb i rc.dur.pw) := by
  have e : pwWin rc i p = pwW rc.hk i rc.dur.pw (some p) := by
    rcases p with _ | _ | _ | _ | d | _ | _
    · rfl
    · rfl
    · rfl
    · rfl
    · exact absurd rfl (hp d)
    · rfl
    · rfl
  rw [winRes_X, e]
  try unfold winResX
  unfold winResXE pwW pwQ
  iintro ⟨⟨H1, H2⟩, H⟩
  iframe H1 H2 H

/-- (helper ha) The window whole again, the receipt in its second quarter's place. -/
theorem winRes_fill (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (p : Pend) (hp : ∀ d, p ≠ .discard d)
    (aγ : AntNames) (hwb : rc.hk.img.wb = antWb aγ) :
    winResX γ rc i s p (pwQ rc p) ∗ armR aγ i (some rc.dur.pw) ⊢ winRes γ rc i s p := by
  have e : pwWin rc i p = pwW rc.hk i rc.dur.pw (some p) := by
    rcases p with _ | _ | _ | _ | d | _ | _
    · rfl
    · rfl
    · rfl
    · rfl
    · exact absurd rfl (hp d)
    · rfl
    · rfl
  rw [winRes_X, e]
  try unfold winResX
  unfold winResXE pwW pwQ
  simp only [armR]
  rw [hwb]
  iintro ⟨⟨H1, H⟩, Hw⟩
  iframe H1 H
  iright; iexact Hw

/-- (helper ha) A role sync's step, its continuation weakened. -/
theorem syncStep_mono (tc : TracerCtx GF) (P Q : IProp GF) : syncStep tc P ∗ (P -∗ Q) ⊢ syncStep tc Q := by
  unfold syncStep
  iintro ⟨Hs, Hw⟩ %old Hro Hr Hreg %st Hst
  imod Hs $$ %old Hro Hr Hreg %st Hst with ⟨H1, H2, %P', Hf, H3⟩
  imodintro
  iframe H1 H2
  iexists P'
  iframe Hf
  iintro HP
  ihave H3 := H3 $$ HP
  unfold roleStep1
  isplit
  · iintro %h
    icases H3 with ⟨H3, -⟩
    imod H3 $$ %h with ⟨Hro, HP⟩
    imodintro
    iframe Hro
    iapply Hw $$ HP
  · iintro %h %r
    icases H3 with ⟨-, H3⟩
    ihave H := H3 $$ %h %r
    iapply emitStep_wand' $$ H
    iintro %r' ⟨HR, Hro, HP⟩
    iframe HR Hro
    iapply Hw $$ HP

theorem syncArgPre_mono (tc : TracerCtx GF) (pre : Bool) (P Q : IProp GF) :
    syncArgPre tc pre P ∗ (P -∗ Q) ⊢ syncArgPre tc pre Q := by
  cases pre
  · exact syncStep_mono tc P Q
  · unfold syncArgPre
    iintro ⟨H, Hw⟩
    isplit
    · icases H with ⟨HP, -⟩
      iapply Hw $$ HP
    · icases H with ⟨-, HS⟩
      iapply syncStep_mono tc P Q
      iframe HS Hw

/-- (helper ha, design (b)) **A writer's flush** of its window's second quarter: deposited (`ant_flushDep`), its receipt
after the flush; or, a window given with a receipt already, nothing to deposit. -/
theorem ant_flushSlot (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (tc : TracerCtx GF)
    (i : SID) (hi : i ∈ ac.ids) (hcell : tc.cellR = cellH ac.γ i) (hwb : tc.rc.hk.img.wb = antWb ac.γ) (p : Pend) :
    antInv ac ∗ tieF ac.γ i tc.rc.dur.pw ∗
      (ghostVar tc.rc.dur.pw (1 : Qp).half.half (some p) ∨ tc.rc.hk.img.wb i tc.rc.dur.pw) ⊢
      ∃ P' : IProp GF, flushArg tc P' ∗ (P' -∗ armR ac.γ i (some tc.rc.dur.pw)) := by
  simp only [armR]
  rw [hwb]
  iintro ⟨#Hinv, #Ht, (Hq | Hw)⟩
  · iexists antWb ac.γ i tc.rc.dur.pw
    isplitl [Hq]
    · iapply ant_flushDep ac γa hlk tc i hi hcell tc.rc.dur.pw p
      iframe Hinv Ht Hq
    iintro H; iexact H
  · iexists iprop(True)
    isplitr
    · iapply flushArg_true
    iintro -; iexact Hw

/-- (helper lcd) `ant_winBack`'s role fact, pure. -/
theorem winBack_pure (A B : Prop) (γd : RoleD) : ((⌜A⌝ ∗ synW (GF := GF) γd) ∨ ⌜B⌝) ⊢ ⌜A ∨ B⌝ := by
  iintro (⟨%h, -⟩ | %h)
  · ipureintro; exact Or.inl h
  · ipureintro; exact Or.inr h

/-- A lower bound of raft's state with the leader `ℓ` of `T`. -/
theorem psLb_leaderIs (γ : GNames) (T : Nat) (ℓ : SID) :
    gprot.Inv (GF := GF) γ ∗ gprot.leaderIs γ T ℓ ⊢
      |={⊤}=> ∃ σ : PState, ⌜gprot.GInv γ σ ∧ σ.leader T = some ℓ⌝ ∗ gprot.psLb γ σ := by
  apply gprot.Inv_read γ ⊤ CoPset.subseteq_top
  intro σ
  iintro ⟨Hb, #Hl⟩
  ihave ⟨Hb, #Hlb⟩ := gprot.InvBody_psLb γ σ $$ Hb
  unfold gprot.InvBody
  icases Hb with ⟨%hg, Hh, Hs, Hr⟩
  ihave ⟨Hh, %hl⟩ := gprot.H_leader_lookup γ σ T ℓ $$ [Hh]
  · isplitl [Hh]; iexact Hh; iexact Hl
  isplitl [Hh Hs Hr]
  · iframe; ipureintro; exact hg
  iexists σ
  iframe Hlb
  ipureintro; exact ⟨hg, hl⟩

/-- Tokens of a list each in one of two held lists. -/
theorem tokSet_union (γ : AntNames) (l1 l2 l3 : List Tok) (h : ∀ t ∈ l3, t ∈ l1 ∨ t ∈ l2) :
    tokSet (GF := GF) γ l1 ∗ tokSet γ l2 ⊢ tokSet γ l3 := by
  unfold tokSet
  iintro ⟨#H1, #H2⟩ !> %t %ht
  rcases h t ht with h1 | h2
  · iapply H1; ipureintro; exact h1
  · iapply H2; ipureintro; exact h2

theorem repFits_stU (sc : SinkCtx GF) (r : Nat) (kb : List w8) (x : w64) (hn : sc.name.length ≤ 68)
    (hk : kb.length ≤ 16) : repFits (repOf sc r (evStableSetUV kb x)) := by
  apply repFits_name sc r _ rfl
  have he : (go!"stable.set" : List w8).length ≤ 16 := by decide
  simp only [evBoundN, evStableSetUV, List.length_nil, logN, entN, List.map_nil, List.sum_nil]
  omega

theorem repFits_stS (sc : SinkCtx GF) (r : Nat) (kb vs : List w8) (hn : sc.name.length ≤ 68)
    (hk : kb.length ≤ 16) (hv : vs.length ≤ 68) : repFits (repOf sc r (evStableSetSV kb vs)) := by
  apply repFits_name sc r _ rfl
  have he : (go!"stable.set" : List w8).length ≤ 16 := by decide
  simp only [evBoundN, evStableSetSV, List.length_nil, logN, entN, List.map_nil, List.sum_nil]
  omega

theorem repFits_logStore (sc : SinkCtx GF) (r : Nat) (first : w64) (es : RLog) (hn : sc.name.length ≤ 68)
    (hes : logN (HraftTrace.entsOf es) ≤ 9 + 1072 * 65) : repFits (repOf sc r (evLogStoreV first (HraftTrace.entsOf es))) := by
  apply repFits_name sc r _ rfl
  have he : (go!"log.store" : List w8).length ≤ 16 := by decide
  simp only [evBoundN, evLogStoreV, List.length_nil, logN, entN, List.map_nil, List.sum_nil] at hes ⊢
  omega

theorem repFits_del (sc : SinkCtx GF) (r : Nat) (mn mx first : w64) (c : Option w64) (hn : sc.name.length ≤ 68) :
    repFits (repOf sc r (delEvV mn mx first c)) := by
  apply repFits_name sc r _ (by cases c <;> rfl)
  have he : (go!"log.delete" : List w8).length ≤ 16 := by decide
  cases c <;> simp only [evBoundN, delEvV, evLogDeleteV, List.length_nil, logN, entN, List.map_nil,
    List.sum_nil] <;> omega

theorem cpOk_del (i : SID) (mn mx first : w64) (c : Option w64) :
    CpOk (atNode (nameOf i) (delEvV mn mx first c)) cpNone := by
  cases c <;>
    exact cpOk_none (by show ([] : Str) ≠ go!"snapshot"; decide)
      (by show (go!"log.delete" : Str) ≠ go!"rpc.send"; decide)
      (by show (go!"log.delete" : Str) ≠ go!"rpc.reply"; decide)

theorem cpOk_stSet (i : SID) (op : StableOp) : CpOk (atNode (nameOf i) (stEvV op)) cpNone := by
  cases op <;>
    exact cpOk_none (by show ([] : Str) ≠ go!"snapshot"; decide)
      (by show (go!"stable.set" : Str) ≠ go!"rpc.send"; decide)
      (by show (go!"stable.set" : Str) ≠ go!"rpc.reply"; decide)

theorem stEvV_boot (op : StableOp) : (stEvV op).e ≠ go!"boot" := by
  cases op <;> (show (go!"stable.set" : Str) ≠ go!"boot"; decide)

/-- The window's persistent parts, kept while the window is lent (its step's hypotheses `pendHyps` when they are
persistent, its tokens `pendAnn`, its pure premises `pendPre`). -/
theorem winRes_pers (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (p : Pend)
    [hP : Persistent (pendHyps (GF := GF) γ i s p)] :
    winRes γ rc i s p ⊢ winRes γ rc i s p ∗ pendHyps γ i s p ∗ pendAnn rc.hk i s p ∗ ⌜pendPre γ i s p⌝ := by
  iintro HW
  iunfold winRes at HW
  icases HW with ⟨Hpw, Hq, Hst, #Hh, #Han, %hpp, Hro, Hel, Hfl⟩
  iframe Hh Han
  isplitl
  · iunfold winRes
    iframe Hpw Hq Hst Hh Han Hro Hel Hfl
    ipureintro; exact hpp
  ipureintro; exact hpp

theorem winRes_persX (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (p : Pend) (X : IProp GF)
    [hP : Persistent (pendHyps (GF := GF) γ i s p)] :
    winResX γ rc i s p X ⊢ winResX γ rc i s p X ∗ pendHyps γ i s p ∗ pendAnn rc.hk i s p ∗ ⌜pendPre γ i s p⌝ := by
  iintro HW
  try iunfold winResX at HW
  iunfold winResXE at HW
  icases HW with ⟨Hpw, Hq, Hst, #Hh, #Han, %hpp, Hro, Hel, Hfl⟩
  iframe Hh Han
  isplitl
  · try iunfold winResX
    iunfold winResXE
    iframe Hpw Hq Hst Hh Han Hro Hel Hfl
    ipureintro; exact hpp
  ipureintro; exact hpp

instance pendHyps_vote_pers (γ : GNames) (i : SID) (s : SState) (c : SID) (li lt : Nat) :
    Persistent (pendHyps (GF := GF) γ i s (.vote c li lt)) := by
  unfold pendHyps; infer_instance

instance pendHyps_set_pers (γ : GNames) (i : SID) (s : SState) (t : Nat) :
    Persistent (pendHyps (GF := GF) γ i s (.term (.set t))) := by
  unfold pendHyps tpRes; infer_instance

/-- **The vote's second write** (`LastVoteTerm`, `accOk_stableSetVoteTerm`): the vote fact of
`c`'s election from the window's token (`pendAnn`), `c` the stored candidate (`winPure`), the vote not yet made
in the term (`pendPre`); the view's vote token minted. -/
theorem ant_stVoteTerm (ac : AntCtx GF) (γa γr : SID → GName) (γo : GName) (γd : RoleD) (k : Nat) (i : SID)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (H : SlHyp ac γa γr γo γd k i LF tc) (s : SState) (c : SID)
    (li lt : Nat) (pre : Bool) :
    slCtx ac γr γo γd tc i ∗ winResX ac.γg tc.rc i s (.vote c li lt) (pwQ tc.rc (.vote c li lt)) ∗
      armR ac.γ i (some tc.rc.dur.pw) ⊢
      ∃ P : IProp GF, syncArgPre tc pre P ∗ (P -∗ wrStep tc (stEvV (.setU (go!"LastVoteTerm" : List w8) (W64 s.term)))
        (stWinB ac.γg tc.rc i (.setU (go!"LastVoteTerm" : List w8) (W64 s.term)))
        (tc.rc.hk.img.ar i (StableOp.setU (go!"LastVoteTerm" : List w8) (W64 s.term)).w)
        (tc.rc.hk.img.cl i (StableOp.setU (go!"LastVoteTerm" : List w8) (W64 s.term)).w)) := by
  iintro ⟨#Hctx, HW, HaR⟩
  unfold slCtx
  icases Hctx with ⟨Hinv, Hg, Hrd, Hsi, Hc, Hd⟩
  ihave ⟨HW, #Hh, #Han, %hpp⟩ := winRes_persX ac.γg tc.rc i s (.vote c li lt) _ $$ HW
  have ehh : pendHyps (GF := GF) ac.γg i s (.vote c li lt) = gprot.candIs ac.γg c s.term li lt := rfl
  irevert Hh
  rw [ehh]
  iintro #Hcand
  have hann : pendAnn tc.rc.hk i s (.vote c li lt) = tokF ac.γ (.fact (voteFactOf c s.term li lt)) := by
    simp only [pendAnn, H.hvote]
  irevert Han
  rw [hann]
  iintro #Htok
  ihave ⟨%st, %hst, Hsy⟩ := ant_syncWinX ac H.hs H.hL H.hE' γa γr H.hlk H.hfx γo γd k i H.hik H.hk tc H.hsc H.hrR H.hcell H.hel
    H.hi H.hresp H.hsz pre ac.γg s (.vote c li lt) (pwQ tc.rc (.vote c li lt)) (fun d => by simp) iprop(True) $$ [Hinv Hg Hrd Hsi Hc Hd HW]
  · iframe Hinv Hg Hrd Hsi Hc Hd HW
  iexists _
  iframe Hsy
  iintro HP
  have hC : RepAccV ac γr i (stEvV (.setU (go!"LastVoteTerm" : List w8) (W64 s.term)))
      (fun v => { v with ann := some (.vterm (uint.nat (W64 (s.term : Int)))) })
      iprop(slCtx ac γr γo γd tc i ∗ gprot.candIs ac.γg c s.term li lt ∗
        tokF ac.γ (.fact (voteFactOf c s.term li lt)) ∗ synced γd tc.rc st pre (winResX ac.γg tc.rc i s (.vote c li lt) (pwQ tc.rc (.vote c li lt))))
      (fun v => iprop(roleG γr i v.role ∗
        tokSet ac.γ (viewToks i (madeOf { v with ann := some (.vterm (uint.nat (W64 (s.term : Int)))) })) ∗
        ⌜1 ≤ (madeOf { v with ann := some (.vterm (uint.nat (W64 (s.term : Int)))) }).dur.term ∧
          (madeOf { v with ann := some (.vterm (uint.nat (W64 (s.term : Int)))) }).dur.term < 2 ^ 63⌝ ∗
        ⌜some tc.rc.dur.pw = none → (.vterm (uint.nat (W64 (s.term : Int))) : Write) = .term v.dur.term⌝ ∗
        (armR ac.γ i (some tc.rc.dur.pw) -∗ stWinB ac.γg tc.rc i (.setU (go!"LastVoteTerm" : List w8) (W64 s.term))))) := by
    intro v
    iintro ⟨%hann0, %hbd, Hrole, #Hvt, Hview, #Hctx, #Hcand, #Htok, HP⟩
    unfold slCtx
    icases Hctx with ⟨Hinv, Hg, Hrd, Hsi, Hc, Hd⟩
    imod ant_winBackX γr γo γd ac.γ ac.γg tc.rc i s (.vote c li lt) (pwQ tc.rc (.vote c li lt)) st hst pre v.role $$ [Hsi HP Hrole]
      with ⟨HW, Hrole, -⟩
    · iframe Hsi HP Hrole
    imod winRes_viewX ac γa H.hlk k i H.hik tc.rc v s (.vote c li lt) (pwQ tc.rc (.vote c li lt)) $$ [Hinv Hc Hd Hg Hview HW]
      with ⟨Hview, HW, %hv⟩
    · iframe Hinv Hc Hd Hg Hview HW
    obtain ⟨hlog, hvt, hterm, hT62, -, -, D, g, hwp, hvc⟩ := hv
    imod gprot.candIs_srv ac.γg ⊤ CoPset.subseteq_top c s.term li lt $$ [Hg Hcand] with %hcs
    · iframe Hg Hcand
    imod gprot.psLb_get ⊤ CoPset.subseteq_top ac.γg $$ Hg with ⟨%σ1, %hg1, #Hlb⟩
    have hc0 : c ≠ [] := hg1.2.2.2.2.2.1 c hcs
    have h0 : uint.nat (W64 (s.term : Int)) = s.term := by have := hT62; word
    have hcd : candD D = c := by unfold candD; simp only [winPure] at hwp; rw [hwp]; rfl
    have hpp' : s.vterm < s.term ∧ upToDate li lt s.log := hpp
    imodintro
    iexists [.ready (nameOf i), .fact (voteFactOf c v.dur.term li lt)], [.vote (nameOf i) v.dur.term (nameOf c)],
      (fun _ => True), σ1
    isplitr
    · ipureintro
      refine ⟨?_, aStableT_true i v, trivial⟩
      have hacc := accOk_stableSetVoteTerm simLaws.stableSetVoteTerm ac.cfg i c v li lt hann0 (by omega)
        (by rw [hvc, hcd]) hc0 (by rw [hlog]; exact hpp'.2) (by omega)
      have hev : stEvV (.setU (go!"LastVoteTerm" : List w8) (W64 s.term)) =
          evStableSetU go!"LastVoteTerm" v.dur.term := by
        show evStableSetUV _ _ = _
        rw [evStableSetUV_eq _ _ (by rw [h0]; omega), h0, hterm]
      rw [hev, h0, ← hterm]
      exact hacc
    isplitr
    · iapply tokSet_cons; iframe Hrd; iapply tokSet_one; rw [hterm]; iexact Htok
    iframe Hlb Hview
    iintro #Hnt
    dsimp only
    iframe Hrole
    have hsub := viewToks_sub_vote i c v (madeOf { v with ann := some (.vterm (uint.nat (W64 (s.term : Int)))) })
      rfl rfl (by show v.dur.vcand = c; rw [hvc, hcd])
    isplitr
    · iapply tokSet_union ac.γ (viewToks i v) [.vote (nameOf i) v.dur.term (nameOf c)] _
        (fun t ht => (hsub t ht).imp id (fun e => List.mem_singleton.2 e))
      iframe Hvt Hnt
    isplitr
    · ipureintro; exact hbd
    isplitr
    · ipureintro; intro h; cases h
    iintro HaR'
    ihave HW := winRes_fill ac.γg tc.rc i s (.vote c li lt) (fun d => by simp) ac.γ H.hwb $$ [HW HaR']
    · iframe HW HaR'
    ihave HW := winRes_winResB _ _ _ _ _ $$ HW
    iunfold stWinB
    ileft
    iexists s, .vote c li lt
    iframe HW
    isplitr
    · ipureintro; rfl
    unfold winPost; itrivial
  iapply ant_wrStep ac γa γr γo γd k i LF tc H (stEvV (.setU (go!"LastVoteTerm" : List w8) (W64 s.term)))
    (.vterm (uint.nat (W64 (s.term : Int)))) (fun v => { v with ann := some (.vterm (uint.nat (W64 (s.term : Int)))) })
    (stEvV_boot _) (cpOk_stSet i _) (fun v => ⟨rfl, rfl, rfl⟩) (some tc.rc.dur.pw) _ _
    (StableOp.setU (go!"LastVoteTerm" : List w8) (W64 s.term)).w rfl hC
    (fun r => repFits_stU _ _ _ _ (antSCV_name ac H.hsz γa γr k i H.hik) (by decide))
  iframe Hinv Hg Hrd
  unfold slCtx
  iframe Hinv Hg Hrd Hsi Hc Hd Hcand Htok HaR
  unfold synced
  iexact HP

/-- **A term write of a window** (`.term (.set t)`, `t` at least the state's term): unchanged (`t = s.term`,
`sim_stableSetSame`), or an adoption (`accOk_stableSetAdoptN`: the token of `t` from the window's `pendAnn`, the
role reported follower from the deposit, `winRoleOk`; a write not waiting for `Attach` is the boot term's, `1`,
never above the view's term). -/
theorem ant_stTermSet (ac : AntCtx GF) (γa γr : SID → GName) (γo : GName) (γd : RoleD) (k : Nat) (i : SID)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (H : SlHyp ac γa γr γo γd k i LF tc) (s : SState) (t : Nat)
    (pre : Bool) (hpre : pre = true →
      StableOp.setU (go!"CurrentTerm" : List w8) (W64 (t : Int)) = .setU (go!"CurrentTerm" : List w8) (W64 1)) :
    slCtx ac γr γo γd tc i ∗ winResX ac.γg tc.rc i s (.term (.set t)) (pwQ tc.rc (.term (.set t))) ∗
      armR ac.γ i (some tc.rc.dur.pw) ⊢
      ∃ P : IProp GF, syncArgPre tc pre P ∗ (P -∗ wrStep tc (stEvV (.setU (go!"CurrentTerm" : List w8) (W64 (t : Int))))
        (stWinB ac.γg tc.rc i (.setU (go!"CurrentTerm" : List w8) (W64 (t : Int))))
        (tc.rc.hk.img.ar i (StableOp.setU (go!"CurrentTerm" : List w8) (W64 (t : Int))).w)
        (tc.rc.hk.img.cl i (StableOp.setU (go!"CurrentTerm" : List w8) (W64 (t : Int))).w)) := by
  iintro ⟨#Hctx, HW, HaR⟩
  unfold slCtx
  icases Hctx with ⟨Hinv, Hg, Hrd, Hsi, Hc, Hd⟩
  ihave ⟨HW, #Hh, #Han, %hpp⟩ := winRes_persX ac.γg tc.rc i s (.term (.set t)) _ $$ HW
  have ehh : pendHyps (GF := GF) ac.γg i s (.term (.set t)) = gprot.termOk ac.γg t := rfl
  irevert Hh
  rw [ehh]
  iintro #Hto
  have hann : pendAnn tc.rc.hk i s (.term (.set t)) =
      iprop(⌜t = s.term⌝ ∨ ∃ j : SID, tokF ac.γ (.term (nameOf j) (t : Int))) := by
    simp only [pendAnn, H.hterm]
  irevert Han
  rw [hann]
  iintro #Han
  have hle : s.term ≤ t := hpp
  ihave ⟨%st, %hst, Hsy⟩ := ant_syncWinX ac H.hs H.hL H.hE' γa γr H.hlk H.hfx γo γd k i H.hik H.hk tc H.hsc H.hrR H.hcell H.hel
    H.hi H.hresp H.hsz pre ac.γg s (.term (.set t)) (pwQ tc.rc (.term (.set t))) (fun d => by simp) iprop(True) $$ [Hinv Hg Hrd Hsi Hc Hd HW]
  · iframe Hinv Hg Hrd Hsi Hc Hd HW
  iexists _
  iframe Hsy
  iintro HP
  by_cases hts : t = s.term
  · -- unchanged
    have hC : RepAccV ac γr i (stEvV (.setU (go!"CurrentTerm" : List w8) (W64 (t : Int))))
        (fun v => { v with ann := some (.term (uint.nat (W64 (t : Int)))) })
        iprop(slCtx ac γr γo γd tc i ∗ gprot.termOk ac.γg t ∗
          synced γd tc.rc st pre (winResX ac.γg tc.rc i s (.term (.set t)) (pwQ tc.rc (.term (.set t)))))
        (fun v => iprop(roleG γr i v.role ∗
          tokSet ac.γ (viewToks i (madeOf { v with ann := some (.term (uint.nat (W64 (t : Int)))) })) ∗
          ⌜1 ≤ (madeOf { v with ann := some (.term (uint.nat (W64 (t : Int)))) }).dur.term ∧
            (madeOf { v with ann := some (.term (uint.nat (W64 (t : Int)))) }).dur.term < 2 ^ 63⌝ ∗
          ⌜some tc.rc.dur.pw = none → (.term (uint.nat (W64 (t : Int))) : Write) = .term v.dur.term⌝ ∗
          (armR ac.γ i (some tc.rc.dur.pw) -∗ stWinB ac.γg tc.rc i (.setU (go!"CurrentTerm" : List w8) (W64 (t : Int)))))) := by
      intro v
      iintro ⟨%hann0, %hbd, Hrole, #Hvt, Hview, #Hctx, #Hto, HP⟩
      unfold slCtx
      icases Hctx with ⟨Hinv, Hg, Hrd, Hsi, Hc, Hd⟩
      imod ant_winBackX γr γo γd ac.γ ac.γg tc.rc i s (.term (.set t)) (pwQ tc.rc (.term (.set t))) st hst pre v.role $$ [Hsi HP Hrole]
        with ⟨HW, Hrole, -⟩
      · iframe Hsi HP Hrole
      imod winRes_viewX ac γa H.hlk k i H.hik tc.rc v s (.term (.set t)) (pwQ tc.rc (.term (.set t))) $$ [Hinv Hc Hd Hg Hview HW]
        with ⟨Hview, HW, %hv⟩
      · iframe Hinv Hc Hd Hg Hview HW
      obtain ⟨-, -, hterm, hT62, -, -, -⟩ := hv
      imod gprot.psLb_get ⊤ CoPset.subseteq_top ac.γg $$ Hg with ⟨%σ1, -, #Hlb⟩
      have h0 : uint.nat (W64 (t : Int)) = t := by subst hts; have := hT62; word
      imodintro
      iexists [.ready (nameOf i)], [], (fun _ => True), σ1
      isplitr
      · ipureintro
        refine ⟨?_, aStableT_true i v, trivial⟩
        have hacc := accOk_stableSetSame simLaws.stableSetSame ac.cfg i v hann0
        have hev : stEvV (.setU (go!"CurrentTerm" : List w8) (W64 (t : Int))) =
            evStableSetU go!"CurrentTerm" v.dur.term := by
          show evStableSetUV _ _ = _
          rw [evStableSetUV_eq _ _ (by rw [h0]; omega), h0, hterm, hts]
        rw [hev, h0, hts, ← hterm]
        exact hacc
      isplitr
      · iapply tokSet_one; iexact Hrd
      iframe Hlb Hview
      iintro -
      dsimp only
      iframe Hrole
      isplitr
      · rw [viewToks_congr i v (madeOf { v with ann := some (.term (uint.nat (W64 (t : Int)))) }) rfl
          (by show uint.nat (W64 (t : Int)) = v.dur.term; rw [h0, hts, hterm]) rfl rfl]
        iexact Hvt
      isplitr
      · ipureintro
        show 1 ≤ uint.nat (W64 (t : Int)) ∧ uint.nat (W64 (t : Int)) < 2 ^ 63
        rw [h0, hts, ← hterm]; exact hbd
      isplitr
      · ipureintro; intro h; cases h
      iintro HaR'
      ihave HW := winRes_fill ac.γg tc.rc i s (.term (.set t)) (fun d => by simp) ac.γ H.hwb $$ [HW HaR']
      · iframe HW HaR'
      ihave HW := winRes_winResB _ _ _ _ _ $$ HW
      iunfold stWinB
      ileft
      iexists s, .term (.set t)
      iframe HW
      isplitr
      · ipureintro; rfl
      unfold winPost; itrivial
    iapply ant_wrStep ac γa γr γo γd k i LF tc H (stEvV (.setU (go!"CurrentTerm" : List w8) (W64 (t : Int))))
      (.term (uint.nat (W64 (t : Int)))) (fun v => { v with ann := some (.term (uint.nat (W64 (t : Int)))) })
      (stEvV_boot _) (cpOk_stSet i _) (fun v => ⟨rfl, rfl, rfl⟩) (some tc.rc.dur.pw) _ _
      (StableOp.setU (go!"CurrentTerm" : List w8) (W64 (t : Int))).w rfl hC
      (fun r => repFits_stU _ _ _ _ (antSCV_name ac H.hsz γa γr k i H.hik) (by decide))
    iframe Hinv Hg Hrd
    unfold slCtx synced
    iframe Hinv Hg Hrd Hsi Hc Hd Hto HaR
    iexact HP
  · -- an adoption
    have hlt : s.term < t := by omega
    icases Han with (%h | ⟨%j, #Htok⟩)
    · exact absurd h hts
    have hC : RepAccVX ac γr i (stEvV (.setU (go!"CurrentTerm" : List w8) (W64 (t : Int))))
        (fun v => { v with ann := some (.term (uint.nat (W64 (t : Int)))), xfer := false }) (some tc.rc.dur.pw)
        iprop(slCtx ac γr γo γd tc i ∗ gprot.termOk ac.γg t ∗ tokF ac.γ (.term (nameOf j) (t : Int)) ∗
          synced γd tc.rc st pre (winResX ac.γg tc.rc i s (.term (.set t)) (pwQ tc.rc (.term (.set t)))))
        (fun v => iprop(roleG γr i v.role ∗
          tokSet ac.γ (viewToks i (madeOf { v with ann := some (.term (uint.nat (W64 (t : Int)))), xfer := false })) ∗
          ⌜1 ≤ (madeOf { v with ann := some (.term (uint.nat (W64 (t : Int)))), xfer := false }).dur.term ∧
            (madeOf { v with ann := some (.term (uint.nat (W64 (t : Int)))), xfer := false }).dur.term < 2 ^ 63⌝ ∗
          ⌜some tc.rc.dur.pw = none → (.term (uint.nat (W64 (t : Int))) : Write) = .term v.dur.term⌝ ∗
          (armR ac.γ i (some tc.rc.dur.pw) -∗ stWinB ac.γg tc.rc i (.setU (go!"CurrentTerm" : List w8) (W64 (t : Int)))))) := by
      intro v
      iintro ⟨%hann0, %hbd, Hrole, #Hvt, Hview, Hxv, HaR0, #Hctx, #Hto, #Htok, HP⟩
      unfold slCtx
      icases Hctx with ⟨Hinv, Hg, Hrd, Hsi, Hc, Hd⟩
      imod ant_winBackX γr γo γd ac.γ ac.γg tc.rc i s (.term (.set t)) (pwQ tc.rc (.term (.set t))) st hst pre v.role $$ [Hsi HP Hrole]
        with ⟨HW, Hrole, Hro⟩
      · iframe Hsi HP Hrole
      ihave %hro := winBack_pure _ _ γd $$ Hro
      imod winRes_viewX ac γa H.hlk k i H.hik tc.rc v s (.term (.set t)) (pwQ tc.rc (.term (.set t))) $$ [Hinv Hc Hd Hg Hview HW]
        with ⟨Hview, HW, %hv⟩
      · iframe Hinv Hc Hd Hg Hview HW
      obtain ⟨-, hvt, hterm, -, -, hvle, -⟩ := hv
      imod gprot.termOk_lt ac.γg ⊤ CoPset.subseteq_top t $$ [Hg Hto] with %ht62
      · iframe Hg Hto
      imod gprot.psLb_get ⊤ CoPset.subseteq_top ac.γg $$ Hg with ⟨%σ1, -, #Hlb⟩
      have h0 : uint.nat (W64 (t : Int)) = t := by have := ht62; word
      have hrole : v.role = follower := by
        rcases hro with h | h
        · exact h hlt
        · exfalso
          have e := hpre h
          simp only [StableOp.setU.injEq, _root_.true_and] at e
          have e2 : uint.nat (W64 (t : Int)) = uint.nat (W64 1) := by rw [e]
          rw [h0] at e2
          have e3 : uint.nat (W64 1) = 1 := by word
          rw [e3] at e2
          omega
      -- (#68 H2b, helper ib: §12.8.f M-7) the adoption clears `xfer`: the role reported `follower`, the token `false`
      imod roleSI_xmClearR ac.γ ac.γg γr γo γd tc.rc i ⊤ (fun _ _ => CoPset.mem_full) v.xfer v.tnIn (1 : Qp).half
        v.role (by rw [hrole]; unfold follower candidate; decide) $$ [Hrole Hxv] with ⟨Hrole, Hxv⟩
      · unfold roleG; iframe Hsi Hrole Hxv
      ihave Hrole : roleG γr i v.role $$ [Hrole]
      · unfold roleG; iexact Hrole
      imodintro
      iexists [.ready (nameOf i), .term (nameOf j) t], [], (fun _ => True), σ1
      isplitr
      · ipureintro
        refine ⟨?_, aStableT_true i v, trivial⟩
        have hacc := accOk_stableSetAdoptN simLaws.stableSetAdopt ac.cfg i v (nameOf j) t hann0 (by omega) hrole
        have hev : stEvV (.setU (go!"CurrentTerm" : List w8) (W64 (t : Int))) = evStableSetU go!"CurrentTerm" t := by
          show evStableSetUV _ _ = _
          rw [evStableSetUV_eq _ _ (by rw [h0]; omega), h0]
        rw [hev, h0]
        exact hacc
      isplitr
      · iapply tokSet_cons; iframe Hrd; iapply tokSet_one; iexact Htok
      iframe Hlb Hview Hxv HaR0
      iintro -
      dsimp only
      iframe Hrole
      isplitr
      · rw [viewToks_nil i (madeOf { v with ann := some (.term (uint.nat (W64 (t : Int)))), xfer := false })
          (by show v.role ≠ leader; rw [hrole]; decide)
          (by show v.dur.vterm ≠ uint.nat (W64 (t : Int)); rw [h0]; omega)]
        iapply tokSet_nil
      isplitr
      · ipureintro
        show 1 ≤ uint.nat (W64 (t : Int)) ∧ uint.nat (W64 (t : Int)) < 2 ^ 63
        rw [h0]; omega
      isplitr
      · ipureintro; intro h; cases h
      iintro HaR'
      ihave HW := winRes_fill ac.γg tc.rc i s (.term (.set t)) (fun d => by simp) ac.γ H.hwb $$ [HW HaR']
      · iframe HW HaR'
      ihave HW := winRes_winResB _ _ _ _ _ $$ HW
      iunfold stWinB
      ileft
      iexists s, .term (.set t)
      iframe HW
      isplitr
      · ipureintro; rfl
      unfold winPost; itrivial
    iapply ant_wrStepX ac γa γr γo γd k i LF tc H (stEvV (.setU (go!"CurrentTerm" : List w8) (W64 (t : Int))))
      (.term (uint.nat (W64 (t : Int))))
      (fun v => { v with ann := some (.term (uint.nat (W64 (t : Int)))), xfer := false })
      (stEvV_boot _) (cpOk_stSet i _) (fun v => ⟨rfl, rfl, rfl⟩) (some tc.rc.dur.pw) _ _
      (StableOp.setU (go!"CurrentTerm" : List w8) (W64 (t : Int))).w rfl hC
      (fun r => repFits_stU _ _ _ _ (antSCV_name ac H.hsz γa γr k i H.hik) (by decide))
    iframe Hinv Hg Hrd
    unfold slCtx synced
    iframe Hinv Hg Hrd Hsi Hc Hd Hto Htok HaR
    iexact HP

/-- **The vote's first write** (`LastVoteCand`, `accOk_stableSetVoteCand`): its window's
quarter of the state (`srvVq`: not voted in the term, the candidate's election up to date), the vote fact from the
window's token; the role quarter deposited and withdrawn (no role premise). -/
theorem ant_stVoteCand (ac : AntCtx GF) (γa γr : SID → GName) (γo : GName) (γd : RoleD) (k : Nat) (i : SID)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (H : SlHyp ac γa γr γo γd k i LF tc) (vb : SID) (s : SState)
    (li lt : Nat) (st : w32) (hvt : s.vterm < s.term) (hup : upToDate li lt s.log) (pre : Bool)
    (hpre : pre = true →
      StableOp.set (go!"LastVoteCand" : List w8) vb = .setU (go!"CurrentTerm" : List w8) (W64 1)) :
    slCtx ac γr γo γd tc i ∗ srvVq tc.rc s ∗ gprot.candIs ac.γg vb s.term li lt ∗
      pendAnn tc.rc.hk i s (.vote vb li lt) ∗ pwQ tc.rc (.vote vb li lt) ∗ roleW tc.rc st ∗
      armR ac.γ i (some tc.rc.dur.pw) ⊢
      ∃ P : IProp GF, syncArgPre tc pre P ∗ (P -∗ wrStep tc (stEvV (.set (go!"LastVoteCand" : List w8) vb))
        (stWinB ac.γg tc.rc i (.set (go!"LastVoteCand" : List w8) vb))
        (tc.rc.hk.img.ar i (StableOp.set (go!"LastVoteCand" : List w8) vb).w)
        (tc.rc.hk.img.cl i (StableOp.set (go!"LastVoteCand" : List w8) vb).w)) := by
  have hpf : pre = false := by
    cases pre
    · rfl
    · exact absurd (hpre rfl) (by simp)
  subst hpf
  iintro ⟨#Hctx, Hq, #Hcand, #Han, HpwW, Hw, HaR⟩
  unfold slCtx
  icases Hctx with ⟨Hinv, Hg, Hrd, Hsi, Hc, Hd⟩
  have hann : pendAnn tc.rc.hk i s (.vote vb li lt) = tokF ac.γ (.fact (voteFactOf vb s.term li lt)) := by
    simp only [pendAnn, H.hvote]
  ihave #Htok : tokF ac.γ (.fact (voteFactOf vb s.term li lt)) $$ [Han]
  · rw [← hann]; iexact Han
  ihave Hsy := ant_syncDep ac H.hs H.hL H.hE' γa γr H.hlk H.hfx γo γd k i H.hik H.hk tc H.hsc H.hrR H.hcell H.hel
    H.hi H.hresp H.hsz false iprop(srvVq tc.rc s ∗ pwQ tc.rc (.vote vb li lt)) st $$ [Hinv Hg Hrd Hsi Hc Hd Hw Hq HpwW]
  · iframe Hinv Hg Hrd Hsi Hc Hd Hw Hq HpwW
  iexists _
  iframe Hsy
  iintro HP
  have hC : RepAccV ac γr i (stEvV (.set (go!"LastVoteCand" : List w8) vb))
      (fun v => { v with ann := some (.vcand vb) })
      iprop(slCtx ac γr γo γd tc i ∗ gprot.candIs ac.γg vb s.term li lt ∗ pendAnn tc.rc.hk i s (.vote vb li lt) ∗
        tokF ac.γ (.fact (voteFactOf vb s.term li lt)) ∗
        ((depTok γd st ∗ (srvVq tc.rc s ∗ pwQ tc.rc (.vote vb li lt))) ∨
          (roleW tc.rc st ∗ (srvVq tc.rc s ∗ pwQ tc.rc (.vote vb li lt)) ∗ ⌜false = true⌝)))
      (fun v => iprop(roleG γr i v.role ∗
        tokSet ac.γ (viewToks i (madeOf { v with ann := some (.vcand vb) })) ∗
        ⌜1 ≤ (madeOf { v with ann := some (.vcand vb) }).dur.term ∧
          (madeOf { v with ann := some (.vcand vb) }).dur.term < 2 ^ 63⌝ ∗
        ⌜some tc.rc.dur.pw = none → (.vcand vb : Write) = .term v.dur.term⌝ ∗
        (armR ac.γ i (some tc.rc.dur.pw) -∗ stWinB ac.γg tc.rc i (.set (go!"LastVoteCand" : List w8) vb)))) := by
    intro v
    iintro ⟨%hann0, %hbd, Hrole, #Hvt, Hview, #Hctx, #Hcand, #Han, #Htok, HP⟩
    unfold slCtx
    icases Hctx with ⟨Hinv, Hg, Hrd, Hsi, Hc, Hd⟩
    icases HP with (⟨Hdt, Hq, HpwW⟩ | ⟨-, -, %hf⟩)
    rotate_left
    · cases hf
    imod roleSI_withdraw ac.γ ac.γg γr γo γd tc.rc i v.role st $$ [Hsi Hdt Hrole] with ⟨Hw, Hrole, -, -⟩
    · iframe Hsi Hdt Hrole
    imod srvVq_view ac γa H.hlk k i H.hik tc.rc v s $$ [Hinv Hc Hd Hg Hview Hq] with ⟨Hview, Hq, %hv⟩
    · iframe Hinv Hc Hd Hg Hview Hq
    obtain ⟨hlog, hvt', hterm, -⟩ := hv
    imod gprot.psLb_get ⊤ CoPset.subseteq_top ac.γg $$ Hg with ⟨%σ1, -, #Hlb⟩
    imodintro
    iexists [.ready (nameOf i), .fact (voteFactOf vb v.dur.term li lt)], [], (fun _ => True), σ1
    isplitr
    · ipureintro
      refine ⟨?_, aStableT_true i v, trivial⟩
      have hacc := accOk_stableSetVoteCand simLaws.stableSetVoteCand ac.cfg i vb v li lt hann0 (by omega)
        (by rw [hlog]; exact hup)
      have hev : stEvV (.set (go!"LastVoteCand" : List w8) vb) =
          evStableSetS go!"LastVoteCand" (nameOf vb) := by
        show evStableSetSV _ (nameV vb) = _
        rw [nameV_nameOf]; rfl
      rw [hev]
      exact hacc
    isplitr
    · iapply tokSet_cons; iframe Hrd; iapply tokSet_one; rw [hterm]; iexact Htok
    iframe Hlb Hview
    iintro -
    dsimp only
    iframe Hrole
    isplitr
    · iapply tokSet_sub ac.γ (viewToks i v) _
        (viewToks_sub_noVote i v (madeOf { v with ann := some (.vcand vb) }) rfl rfl
          (by show v.dur.vterm ≠ v.dur.term; omega))
      iexact Hvt
    isplitr
    · ipureintro; exact hbd
    isplitr
    · ipureintro; intro h; cases h
    iintro HaR'
    ihave HpwW : pwW tc.rc.hk i tc.rc.dur.pw (some (.vote vb li lt)) $$ [HpwW HaR']
    · unfold pwW pwQ
      simp only [armR]
      rw [H.hwb]
      iframe HpwW
      iright; iexact HaR'
    iunfold stWinB
    iright; ileft
    iexists vb, s
    isplitr
    · ipureintro; exact ⟨rfl, hvt⟩
    iframe Hq
    isplitr [Hw]
    · iexists li, lt
      iframe Hcand Han HpwW
      ipureintro; exact hup
    iexists st; iexact Hw
  unfold wrStep
  iintro %r
  iapply emitStep_pre _ _ _ _ (vb.length ≤ 64)
  isplitr
  · imod gprot.candIs_srv ac.γg ⊤ CoPset.subseteq_top vb s.term li lt $$ [Hg Hcand] with %hcs
    · iframe Hg Hcand
    imodintro; ipureintro; exact H.hsz.1 vb hcs
  iintro %hvbl
  ihave Hst := ant_wrStep ac γa γr γo γd k i LF tc H (stEvV (.set (go!"LastVoteCand" : List w8) vb))
    (.vcand vb) (fun v => { v with ann := some (.vcand vb) })
    (stEvV_boot _) (cpOk_stSet i _) (fun v => ⟨rfl, rfl, rfl⟩) (some tc.rc.dur.pw) _ _
    (StableOp.set (go!"LastVoteCand" : List w8) vb).w rfl hC
    (fun r => repFits_stS _ _ _ _ (antSCV_name ac H.hsz γa γr k i H.hik) (by decide)
      (by have := nameV_len vb; omega)) $$ [HP HaR]
  · iframe Hinv Hg Hrd
    unfold slCtx
    iframe Hinv Hg Hrd Hsi Hc Hd Hcand Han Htok HaR
    iexact HP
  iunfold wrStep at Hst
  iapply Hst

/-- **`NewRaft`'s rewrite of the stored term** (`stWin`'s third disjunct, `sim_stableSetSame`): the view's term is
the stored one (`stVq_view`), below `2^63` (the report state's bound). -/
theorem ant_stSame (ac : AntCtx GF) (γa γr : SID → GName) (γo : GName) (γd : RoleD) (k : Nat) (i : SID)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (H : SlHyp ac γa γr γo γd k i LF tc) (D : StableAbs) (g v0 : w64)
    (hv0 : (D.ints.lookup (go!"CurrentTerm" : List w8)).getD (W64 0) = v0) (pre : Bool) :
    slCtx ac γr γo γd tc i ∗ stVq tc.rc D g ∗ ghostVar tc.rc.dur.pw (1 : Qp).half (none : Option Pend) ⊢
      ∃ P : IProp GF, syncArgPre tc pre P ∗ (P -∗ wrStep tc (stEvV (.setU (go!"CurrentTerm" : List w8) v0))
        (stWinB ac.γg tc.rc i (.setU (go!"CurrentTerm" : List w8) v0))
        (tc.rc.hk.img.ar i (StableOp.setU (go!"CurrentTerm" : List w8) v0).w)
        (tc.rc.hk.img.cl i (StableOp.setU (go!"CurrentTerm" : List w8) v0).w)) := by
  iintro ⟨#Hctx, Hq, Hpw⟩
  unfold slCtx
  icases Hctx with ⟨Hinv, Hg, Hrd, Hsi, Hc, Hd⟩
  ihave Hsy := ant_syncPlain ac γa γr γo γd k i LF tc H pre
    iprop(stVq tc.rc D g ∗ ghostVar tc.rc.dur.pw (1 : Qp).half (none : Option Pend)) $$ [Hinv Hg Hrd Hsi Hc Hd Hq Hpw]
  · iframe Hinv Hg Hrd Hsi Hc Hd Hq Hpw
  iexists _
  iframe Hsy
  iintro HP
  have hC : RepAccV ac γr i (stEvV (.setU (go!"CurrentTerm" : List w8) v0))
      (fun v => { v with ann := some (.term (uint.nat v0)) })
      iprop(slCtx ac γr γo γd tc i ∗ (stVq tc.rc D g ∗ ghostVar tc.rc.dur.pw (1 : Qp).half (none : Option Pend)))
      (fun v => iprop(roleG γr i v.role ∗
        tokSet ac.γ (viewToks i (madeOf { v with ann := some (.term (uint.nat v0)) })) ∗
        ⌜1 ≤ (madeOf { v with ann := some (.term (uint.nat v0)) }).dur.term ∧
          (madeOf { v with ann := some (.term (uint.nat v0)) }).dur.term < 2 ^ 63⌝ ∗
        ⌜(none : Option GName) = none → (.term (uint.nat v0) : Write) = .term v.dur.term⌝ ∗
        (armR ac.γ i none -∗ stWinB ac.γg tc.rc i (.setU (go!"CurrentTerm" : List w8) v0)))) := by
    intro v
    iintro ⟨%hann0, %hbd, Hrole, #Hvt, Hview, #Hctx, Hq, Hpw⟩
    unfold slCtx
    icases Hctx with ⟨Hinv, Hg, Hrd, Hsi, Hc, Hd⟩
    imod stVq_view ac γa H.hlk k i H.hik tc.rc v D g $$ [Hinv Hc Hd Hg Hview Hq] with ⟨Hview, Hq, %hterm⟩
    · iframe Hinv Hc Hd Hg Hview Hq
    have hv : v.dur.term = uint.nat v0 := by rw [hterm]; unfold curTermD; rw [hv0]
    imod gprot.psLb_get ⊤ CoPset.subseteq_top ac.γg $$ Hg with ⟨%σ1, -, #Hlb⟩
    imodintro
    iexists [.ready (nameOf i)], [], (fun _ => True), σ1
    isplitr
    · ipureintro
      refine ⟨?_, aStableT_true i v, trivial⟩
      have hacc := accOk_stableSetSame simLaws.stableSetSame ac.cfg i v hann0
      have hev : stEvV (.setU (go!"CurrentTerm" : List w8) v0) = evStableSetU go!"CurrentTerm" v.dur.term := by
        show evStableSetUV _ _ = _
        rw [evStableSetUV_eq _ _ (by rw [← hv]; exact hbd.2), hv]
      rw [hev, ← hv]
      exact hacc
    isplitr
    · iapply tokSet_one; iexact Hrd
    iframe Hlb Hview
    iintro -
    dsimp only
    iframe Hrole
    isplitr
    · rw [viewToks_congr i v (madeOf { v with ann := some (.term (uint.nat v0)) }) rfl
        (by show uint.nat v0 = v.dur.term; rw [hv]) rfl rfl]
      iexact Hvt
    isplitr
    · ipureintro
      show 1 ≤ uint.nat v0 ∧ uint.nat v0 < 2 ^ 63
      rw [← hv]; exact hbd
    isplitr
    · ipureintro; intro _; rw [hv]
    iintro -
    iunfold stWinB
    iright; iright
    iexists (go!"CurrentTerm" : List w8), v0, D, g
    iframe Hq Hpw
    ipureintro; exact ⟨rfl, hv0, rfl⟩
  iapply ant_wrStep ac γa γr γo γd k i LF tc H (stEvV (.setU (go!"CurrentTerm" : List w8) v0))
    (.term (uint.nat v0)) (fun v => { v with ann := some (.term (uint.nat v0)) })
    (stEvV_boot _) (cpOk_stSet i _) (fun v => ⟨rfl, rfl, rfl⟩) none _ _
    (StableOp.setU (go!"CurrentTerm" : List w8) v0).w rfl hC
    (fun r => repFits_stU _ _ _ _ (antSCV_name ac H.hsz γa γr k i H.hik) (by decide))
  iframe Hinv Hg Hrd
  unfold slCtx
  iframe Hinv Hg Hrd Hsi Hc Hd
  isplitl [HP]
  · iexact HP
  simp only [armR]; itrivial

/-- **A leader's append** (`.app es`, `accOk_logStoreLeader'`): the role reported leader (the deposit, `winRoleOk`),
the leadership of the window's term (its `leaderIs`, a lower bound of raft's state that has it, `psLb_leaderIs`),
the entries of the term at the end of the view's log (`pendPre`, `pendLogOk`, the view's log the window's). -/
theorem ant_logLeader (ac : AntCtx GF) (γa γr : SID → GName) (γo : GName) (γd : RoleD) (k : Nat) (i : SID)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (H : SlHyp ac γa γr γo γd k i LF tc) (s : SState) (es : RLog)
    (hes : es ≠ []) :
    slCtx ac γr γo γd tc i ∗ winResX ac.γg tc.rc i s (.app es) (pwQ tc.rc (.app es)) ∗
      armR ac.γ i (some tc.rc.dur.pw) ⊢
      ∃ P : IProp GF, syncArgPre tc false P ∗ (P -∗ wrStep tc
        (evLogStoreV (W64 ((s.log.length + 1 : Nat) : Int)) (HraftTrace.entsOf es))
        (logWin ac.γg tc.rc i (.store (s.log.length + 1) es))
        (tc.rc.hk.img.ar i (LogOp.store (s.log.length + 1) es).w)
        (tc.rc.hk.img.cl i (LogOp.store (s.log.length + 1) es).w)) := by
  iintro ⟨#Hctx, HW, HaR⟩
  unfold slCtx
  icases Hctx with ⟨Hinv, Hg, Hrd, Hsi, Hc, Hd⟩
  -- the window's persistent leadership, its batch's size and commands (for the report's fit)
  try iunfold winResX at HW
  iunfold winResXE at HW
  icases HW with ⟨Hpw, Hq, ⟨%D, %g, Hst, %hw⟩, Hh, #Han, %hpp, Hro, Hel, Hfl⟩
  have ehh : pendHyps (GF := GF) ac.γg i s (.app es) = iprop(gprot.leaderIs ac.γg s.term i ∗ ⧗ es.length ∗
      ([∗list] e ∈ es.filter (fun e => decide (e.kind = kCommand)), ∃ n, gprot.opTok ac.γg e.data n)) := rfl
  irevert Hh
  rw [ehh]
  iintro ⟨#Hl, Hrc, Hops⟩
  ihave ⟨Hops, %hcp⟩ := gprot.opToks_cp ac.γg _ $$ Hops
  ihave HW : winResX ac.γg tc.rc i s (.app es) (pwQ tc.rc (.app es)) $$ [Hpw Hq Hst Hrc Hops Hro Hel Hfl]
  · try iunfold winResX
    iunfold winResXE
    iframe Hpw Hq Hro Hel Hfl Han
    isplitl [Hst]
    · iexists D, g; iframe Hst; ipureintro; exact hw
    isplitl [Hrc Hops]
    · rw [ehh]; iframe Hl Hrc Hops
    ipureintro; exact hpp
  have hlen : es.length ≤ 65 := hw.2
  have hdata : ∀ e ∈ es, e.kind = kCommand → e.data.length ≤ 1000 := fun e he hk =>
    H.hsz.2.2 _ (hcp e (List.mem_filter.2 ⟨he, by simp [hk]⟩))
  have hpp' : ∀ e ∈ es, e.term = s.term ∧ (e.kind = kCommand ∨ e.kind = kNoop ∨ e.kind = kBarrier) := hpp
  ihave ⟨%st, %hst, Hsy⟩ := ant_syncWinX ac H.hs H.hL H.hE' γa γr H.hlk H.hfx γo γd k i H.hik H.hk tc H.hsc H.hrR H.hcell H.hel
    H.hi H.hresp H.hsz false ac.γg s (.app es) (pwQ tc.rc (.app es)) (fun d => by simp) iprop(True) $$ [Hinv Hg Hrd Hsi Hc Hd HW]
  · iframe Hinv Hg Hrd Hsi Hc Hd HW
  iexists _
  iframe Hsy
  iintro HP
  have hC : RepAccV ac γr i (evLogStoreV (W64 ((s.log.length + 1 : Nat) : Int)) (HraftTrace.entsOf es))
      (fun v => { v with ann := some (.store (s.log.length + 1) es) })
      iprop(slCtx ac γr γo γd tc i ∗ gprot.leaderIs ac.γg s.term i ∗
        synced γd tc.rc st false (winResX ac.γg tc.rc i s (.app es) (pwQ tc.rc (.app es))))
      (fun v => iprop(roleG γr i v.role ∗
        tokSet ac.γ (viewToks i (madeOf { v with ann := some (.store (s.log.length + 1) es) })) ∗
        ⌜1 ≤ (madeOf { v with ann := some (.store (s.log.length + 1) es) }).dur.term ∧
          (madeOf { v with ann := some (.store (s.log.length + 1) es) }).dur.term < 2 ^ 63⌝ ∗
        ⌜some tc.rc.dur.pw = none → (.store (s.log.length + 1) es : Write) = .term v.dur.term⌝ ∗
        (armR ac.γ i (some tc.rc.dur.pw) -∗ logWin ac.γg tc.rc i (.store (s.log.length + 1) es)))) := by
    intro v
    iintro ⟨%hann0, %hbd, Hrole, #Hvt, Hview, #Hctx, #Hl, HP⟩
    unfold slCtx
    icases Hctx with ⟨Hinv, Hg, Hrd, Hsi, Hc, Hd⟩
    imod ant_winBackX γr γo γd ac.γ ac.γg tc.rc i s (.app es) (pwQ tc.rc (.app es)) st hst false v.role $$ [Hsi HP Hrole]
      with ⟨HW, Hrole, Hro⟩
    · iframe Hsi HP Hrole
    ihave %hro := winBack_pure _ _ γd $$ Hro
    have hrole : v.role = leader := by
      rcases hro with h | h
      · exact h
      · cases h
    imod winRes_viewX ac γa H.hlk k i H.hik tc.rc v s (.app es) (pwQ tc.rc (.app es)) $$ [Hinv Hc Hd Hg Hview HW]
      with ⟨Hview, HW, %hv⟩
    · iframe Hinv Hc Hd Hg Hview HW
    obtain ⟨hlog, -, hterm, hT62, hL62, -, -⟩ := hv
    imod psLb_leaderIs ac.γg s.term i $$ [Hg Hl] with ⟨%σ1, %hg1, #Hlb⟩
    · iframe Hg Hl
    have hi1 : i ∈ σ1.srvs := by
      have hP := hg1.1.1
      unfold PInv at hP
      obtain ⟨-, hLead, -⟩ := hP
      exact (hLead.1 _ _ hg1.2).1
    imodintro
    iexists [.ready (nameOf i)], [], (fun σ => σ.leader v.dur.term = some i ∧ v.dur.term ≤ σ.term i ∧ i ∈ σ.srvs),
      σ1
    isplitr
    · ipureintro
      refine ⟨?_, aStableT_leader' i v, ?_⟩
      · have hacc := accOk_logStoreLeader' simLaws.logStoreLeader ac.cfg i v es hann0 hrole hes
          (fun e he => by rw [hterm]; exact (hpp' e he).1)
        rw [evLogStoreV_eq _ _ (by omega) (fun e he => by rw [(hpp' e he).1]; omega), ← hlog]
        exact hacc
      · rw [hterm]
        exact ⟨hg1.2, leader_le_term hg1.1.1 hg1.2, hi1⟩
    isplitr
    · iapply tokSet_one; iexact Hrd
    iframe Hlb Hview
    iintro -
    dsimp only
    iframe Hrole
    isplitr
    · rw [viewToks_congr i v (madeOf { v with ann := some (.store (s.log.length + 1) es) }) rfl rfl rfl rfl]
      iexact Hvt
    isplitr
    · ipureintro; exact hbd
    isplitr
    · ipureintro; intro h; cases h
    iintro HaR'
    ihave HW := winRes_fill ac.γg tc.rc i s (.app es) (fun d => by simp) ac.γ H.hwb $$ [HW HaR']
    · iframe HW HaR'
    iunfold logWin
    ileft
    iexists s, .app es
    isplitr
    · ipureintro; rfl
    isplitr
    · unfold discLo; itrivial
    iexact HW
  iapply ant_wrStep ac γa γr γo γd k i LF tc H
    (evLogStoreV (W64 ((s.log.length + 1 : Nat) : Int)) (HraftTrace.entsOf es))
    (.store (s.log.length + 1) es) (fun v => { v with ann := some (.store (s.log.length + 1) es) })
    (by show (go!"log.store" : Str) ≠ go!"boot"; decide)
    (cpOk_none (by show ([] : Str) ≠ go!"snapshot"; decide)
      (by show (go!"log.store" : Str) ≠ go!"rpc.send"; decide)
      (by show (go!"log.store" : Str) ≠ go!"rpc.reply"; decide))
    (fun v => ⟨rfl, rfl, rfl⟩) (some tc.rc.dur.pw) _ _ (LogOp.store (s.log.length + 1) es).w rfl hC
    (fun r => repFits_logStore _ _ _ _ (antSCV_name ac H.hsz γa γr k i H.hik)
      (by have := logN_entsOf es hdata; omega))
  iframe Hinv Hg Hrd
  unfold slCtx synced
  iframe Hinv Hg Hrd Hsi Hc Hd Hl HaR
  iexact HP

/-- (helper ev) The election's justification (`winElect`) read off its window; (#68 H2b, helper hk: X1) at the value
of the TimeoutNow token the window lends. -/
theorem winRes_elect (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) :
    winRes γ rc i s (.term .elect) ⊢ winResXE γ rc i s (.term .elect) (pwWin rc i (.term .elect)) iprop(True) ∗
      ∃ (b : Bool) (o : Option (Nat × Nat × Nat × Nat)), rc.hk.elect.tnSt i b ∗ rc.hk.elect.pvSt i o ∗
        electWhy γ rc i (s.term + 1) b o := by
  iintro HW
  iunfold winRes at HW
  icases HW with ⟨Hpw, Hq, Hst, Hh, Ha, %hpp, Hro, Hel, Hfl⟩
  iunfold winElect at Hel
  iframe Hel
  unfold winResXE
  iframe Hpw Hq Hst Hh Ha Hro Hfl
  ipureintro; exact hpp

/-- (helper hu) The election's window whole again, its justification back. -/
theorem winRes_electBack (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (b : Bool)
    (o : Option (Nat × Nat × Nat × Nat)) :
    winResXE γ rc i s (.term .elect) (pwWin rc i (.term .elect)) iprop(True) ∗ rc.hk.elect.tnSt i b ∗
      rc.hk.elect.pvSt i o ∗ electWhy γ rc i (s.term + 1) b o ⊢ winRes γ rc i s (.term .elect) := by
  iintro ⟨HW, Htn, Hpv, #Hwhy⟩
  unfold winResXE
  icases HW with ⟨Hpw, Hq, Hst, Hh, Ha, %hpp, Hro, -, Hfl⟩
  iunfold winRes
  iframe Hpw Hq Hst Hh Ha Hro Hfl
  isplitr; · ipureintro; exact hpp
  iunfold winElect
  iexists b, o; iframe Htn Hpv Hwhy

/-- (helper hu) A resource moved into (and out of) a window's `X`. -/
theorem winResXE_inX (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (p : Pend) (X Y E : IProp GF) :
    winResXE (GF := GF) γ rc i s p X E ∗ Y ⊣⊢ winResXE γ rc i s p iprop(X ∗ Y) E := by
  unfold winResXE
  constructor
  · iintro ⟨⟨H1, H⟩, HY⟩; iframe
  · iintro ⟨⟨H1, HY⟩, H⟩; iframe

/-- (helper hu) The window's second quarter apart, of a window whose election slot is `E`. -/
theorem winResE_take (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (p : Pend) (hp : ∀ d, p ≠ .discard d)
    (E : IProp GF) :
    winResXE γ rc i s p (pwWin rc i p) E ⊢ winResXE γ rc i s p (pwQ rc p) E ∗ (pwQ rc p ∨ rc.hk.img.wb i rc.dur.pw) := by
  have e : pwWin rc i p = pwW rc.hk i rc.dur.pw (some p) := by
    rcases p with _ | _ | _ | _ | d | _ | _
    · rfl
    · rfl
    · rfl
    · rfl
    · exact absurd rfl (hp d)
    · rfl
    · rfl
  rw [e]
  unfold winResXE pwW pwQ
  iintro ⟨⟨H1, H2⟩, H⟩
  iframe H1 H2 H

/-- (helper hu) The election's window as raft gets it back (`winResB`), the receipt in its second quarter's place. -/
theorem winRes_fillB (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (aγ : AntNames) (hwb : rc.hk.img.wb = antWb aγ)
    (E : IProp GF) :
    winResXE γ rc i s (.term .elect) (pwQ rc (.term .elect)) E ∗ armR aγ i (some rc.dur.pw) ⊢
      winResB γ rc i s (.term .elect) := by
  have e : pwWin rc i (.term .elect) = pwW rc.hk i rc.dur.pw (some (.term .elect)) := rfl
  unfold winResB
  rw [e]
  unfold winResXE pwW pwQ
  simp only [armR]
  rw [hwb]
  iintro ⟨⟨H1, H2, H3, H4, H5, H6, H7, -, H9⟩, Hw⟩
  iframe H1 H2 H3 H4 H5 H6 H7 H9
  iright; iexact Hw

/-- (helper hu: §12.6.2 T2) **The pre-grant tokens of a quorum, each or the epoch closed**, against a resource `X` that
refutes the epoch closed (the live epoch's token). -/
theorem tokSet_grantsX (γ : AntNames) (L : List SID) (P : SID → Tok) (D X : IProp GF) [Persistent D] :
    (□ ∀ j, ⌜j ∈ L⌝ -∗ tokF γ (P j) ∨ D) ∗ X ∗ □ (X -∗ D -∗ |={⊤}=> False) ⊢
      |={⊤}=> tokSet (GF := GF) γ (L.map P) ∗ X := by
  induction L with
  | nil =>
    iintro ⟨-, HX, -⟩
    imodintro; iframe HX
    simp only [List.map_nil]; iapply tokSet_nil
  | cons j L ih =>
    iintro ⟨#H, HX, #Hr⟩
    ihave #Hj := H $$ %j %(List.mem_cons_self)
    icases Hj with (#Ht | #Hd)
    · imod ih $$ [HX] with ⟨#Hts, HX⟩
      · iframe HX Hr
        iintro !> %j' %hj'
        iapply H $$ %j' %(List.mem_cons_of_mem _ hj')
      imodintro; iframe HX
      simp only [List.map_cons]; iapply tokSet_cons; iframe Ht Hts
    · ihave HF := Hr $$ HX Hd
      imod HF with HF
      iexfalso; iexact HF

/-- (helper hu: §12.6.2 T2) **The live epoch is not closed**: raft's half at `some (e, …)` refutes `deadA e`. -/
theorem pv_notDead (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF)
    (i : SID) (e T li lt : Nat) :
    inv roleRN (roleSI γ γg γr γo γd rc i) ⊢
      □ (pvStA (GF := GF) γ i (some (e, T, li, lt)) -∗ deadA γ i e -∗ |={⊤}=> False) := by
  iintro #Hsi !> Hpo #Hd
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, -⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn, %pin, %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, -, -, -, -, -, -, -, -, -, Hpv, -⟩
  iunfold pvPart at Hpv
  icases Hpv with ⟨%c, %cl, %R, %sn, Hc, Hcl, -, -, %hrel⟩
  unfold pvStA deadA
  ihave %hc := ghostVar_agree _ _ _ _ _ $$ Hc Hpo
  ihave %hv := monoNatLbOwn_valid _ _ _ _ $$ Hcl Hd
  subst hc
  obtain ⟨he, -⟩ := hrel.2.2 e T li lt rfl
  exfalso; omega

/-- (helper ev) **Why an election may start, as the checker's guard needs it** (`sim_stableSetElect`'s third
premise but the transfer): pre-vote disabled (raft's `rc.pvd`, the checker's `!preVote`), or a pre-election won
(`pvQuorum`): its voters but the node, a majority of the servers with the node (`gprot.llogPre_fixed_quorum`: the
configuration is fixed), each with its pre-grant token (the response's annotation, `pgAnn`); (helper hu: §12.6.2 T2)
a grant of the epoch closed (`respTok`'s other disjunct) refuted by the live epoch's token (raft's half, lent by the
election's window, at the pre-election's epoch). -/
theorem ant_electQ (ac : AntCtx GF) (γa γr : SID → GName) (γo : GName) (γd : RoleD) (k : Nat) (i : SID)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (H : SlHyp ac γa γr γo γd k i LF tc) (T : Nat)
    (o : Option (Nat × Nat × Nat × Nat)) :
    gprot.Inv ac.γg ∗ inv roleRN (roleSI ac.γ ac.γg γr γo γd tc.rc i) ∗ pvStA ac.γ i o ∗
      (⌜tc.rc.pvd = true⌝ ∨ ∃ e li lt : Nat, ⌜o = some (e, T, li, lt)⌝ ∗ pvQuorum ac.γg tc.rc.hk i T e) ⊢
      |={⊤}=> pvStA ac.γ i o ∗ ∃ Q : List SID, ⌜Q.Nodup ∧ (∀ j ∈ Q, j ≠ i) ∧ (ac.cfg.preVote = false ∨
        ((∀ j ∈ Q, j ∈ ac.γg.srvs) ∧ ac.γg.srvs.length < 2 * (Q.length + 1)))⌝ ∗
        tokSet ac.γ (Q.map (fun j => Tok.fact (preGrantFactOf j i T))) := by
  iintro ⟨#Hg, #Hsi, Hpo, (%hp | ⟨%ep, %eli, %elt, %ho, #Hq⟩)⟩
  · imodintro
    iframe Hpo
    iexists []
    isplitr
    · ipureintro
      refine ⟨List.nodup_nil, by simp, Or.inl ?_⟩
      have h := H.hpvd
      rw [hp] at h
      cases e : ac.cfg.preVote
      · rfl
      · rw [e] at h; cases h
    · simp only [List.map_nil]
      iapply tokSet_nil
  · subst ho
    iunfold pvQuorum at Hq
    icases Hq with ⟨%L, %G, %hQ, #Hlp, #HG⟩
    imod gprot.llogPre_fixed_quorum ac.γg ⊤ CoPset.subseteq_top (lastTerm L) L G hQ ac.fixed $$ [Hg Hlp]
      with %hc
    · iframe Hg Hlp
    ihave #Hgr : □ ∀ j, ⌜j ∈ G.filter (fun j => decide (j ≠ i))⌝ -∗
        tokF ac.γ (Tok.fact (preGrantFactOf j i T)) ∨ deadA ac.γ i ep $$ []
    · iintro !> %j %hj
      obtain ⟨hjG, hji⟩ := List.mem_filter.1 hj
      obtain ⟨n, hn⟩ := List.getElem?_of_mem hjG
      icases BigSepL.bigSepL_lookup_acc hn $$ HG with ⟨Hj, -⟩
      iunfold pgAnn at Hj
      icases Hj with (%e | ⟨%pli, %plt, %rt, Hra⟩)
      · exfalso; simp only [ne_eq, decide_eq_true_eq] at hji; exact hji e
      iunfold respAnn at Hra
      icases Hra with ⟨-, Hr⟩
      irevert Hr
      simp only [H.hresp, respTok]
      iintro Hr
      iexact Hr
    ihave #Hrule := pv_notDead ac.γ ac.γg γr γo γd tc.rc i ep T eli elt $$ Hsi
    imod tokSet_grantsX ac.γ (G.filter (fun j => decide (j ≠ i))) (fun j => Tok.fact (preGrantFactOf j i T))
      (deadA ac.γ i ep) (pvStA ac.γ i (some (ep, T, eli, elt))) $$ [Hpo] with ⟨#HQt, Hpo⟩
    · iframe Hgr Hpo Hrule
    imodintro
    iframe Hpo
    iexists G.filter (fun j => decide (j ≠ i))
    isplitr
    · ipureintro
      refine ⟨hQ.1.filter _, fun j hj => by simpa using (List.mem_filter.1 hj).2,
        Or.inr ⟨fun j hj => hc.1 j (List.mem_filter.1 hj).1, ?_⟩⟩
      have := filter_ne_len G i hQ.1
      omega
    iexact HQt

/-- (#68 H2b, helper hw: notes §12.8.d K9; helper ib: §12.8.f M-8) **The transfer's election's `xfer`**: at the report of
an election's term write whose window lends the TimeoutNow token at `true` (raft's `electWhy` by a leadership transfer),
the view's `xfer` (the binding's `transfer`) is set. The reporter is lent the token, the report state's half of the
mirror of the view's `(xfer, tnIn)` and the writer's deposit receipt (no TimeoutNow answer is open while a deposit is in,
`SlotOk.frz`); `ant_xferH` proves it from the role invariant's XV. -/
def XferH (ac : AntCtx GF) (i : SID) (rc : RCtx GF) : IProp GF :=
  iprop(□ ∀ (v : NodeV), rc.hk.elect.tnSt i true -∗ xvH ac.γ i (v.xfer, v.tnIn) -∗ armR ac.γ i (some rc.dur.pw) -∗
    |={⊤}=> ⌜v.xfer = true⌝ ∗ rc.hk.elect.tnSt i true ∗ xvH ac.γ i (v.xfer, v.tnIn) ∗ armR ac.γ i (some rc.dur.pw))

instance XferH_persistent ac i rc : Persistent (XferH (GF := GF) ac i rc) := by unfold XferH; infer_instance

/-- (#68 H2b, helper ib: §12.8.f M-8, K9) **`XferH` holds**: the deposit receipt is in the slot, so no TimeoutNow answer
is open (`SlotOk.frz`, `fdn`: an answered or sent entry has its record), the slot's half of the answered TimeoutNow is
`none`; with the token `true`, XV and TI give the mirror's `xfer` (`roleSI_xferH`). -/
theorem ant_xferH (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (i : SID)
    (hi : i ∈ ac.ids) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (hel : ElAt rc i ac.γ ac.γg γd) :
    antInv ac ∗ inv roleRN (roleSI ac.γ ac.γg γr γo γd rc i) ⊢ XferH ac i rc := by
  iintro #⟨Hinv, Hsi⟩
  unfold XferH
  rw [hel.tn true]
  iintro !> %v Hb Hxv HaR
  unfold armR antWb
  icases HaR with ⟨%j, Hj⟩
  imod ant_slotAcc ac γa hlk ⊤ (by simp) i hi $$ Hinv with ⟨%m0, Hq0, Hsl, Hcl⟩
  iunfold srvSlot at Hsl
  icases Hsl with ⟨%a, %Md, %kc, %F, %FD, %EE, %o, Ha, Hdep, HMd, Hmd, HF, HFD, Hc, Hfrt, HE, Hx, %hok⟩
  ihave %hl := ghost_map_lookup $$ HMd Hj
  iunfold slotX at Hx
  icases Hx with ⟨%f, %RP, Hf, Hfb, Hrp, Hrpm, Hvo, Hta, %hx⟩
  have hta : taOf EE o = none := by
    rcases o with _ | k
    · rfl
    · cases he : EE.lookup k with
      | none => simp [taOf, he]
      | some e =>
        rw [taOf_open he]
        by_cases hp : e.st = .pend
        · rcases e with ⟨m, st, cl, out⟩
          simp only at hp
          subst hp
          rcases m <;> rfl
        · have hfd := hok.fdn k e he hp
          cases hx' : FD.lookup k with
          | none => exact absurd hx' hfd
          | some x =>
            have hnd := (hok.frz k x rfl hx').2 j
            rw [hl] at hnd
            cases hnd
  ihave Hta : taH ac.γ i none $$ [Hta]
  · rw [← hta]; iexact Hta
  imod roleSI_xferH ac.γ ac.γg γr γo γd rc i _ roleRN_top v.xfer v.tnIn $$ [Hb Hta Hxv] with ⟨Hb, Hta, Hxv, %hxm⟩
  · iframe Hsi Hb Hta Hxv
  imod Hcl $$ Hq0 [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hf Hfb Hrp Hrpm Hvo Hta] with -
  · unfold srvSlot
    iexists a, Md, kc, F, FD, EE, o
    iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE
    isplitl [Hf Hfb Hrp Hrpm Hvo Hta]
    · unfold slotX
      iexists f, RP
      rw [hta]
      iframe Hf Hfb Hrp Hrpm Hvo Hta
      ipureintro; exact hx
    ipureintro; exact hok
  imodintro
  iframe Hb Hxv
  isplitr
  · ipureintro; exact hxm
  iexists j; iexact Hj

/-- (helper hw) **Why an election of `s.term + 1` may start, as the client checks it**: pre-vote off or a pre-election's
quorum (raft's `electWhy`, `ant_electQ`), or the TimeoutNow token at `true` with `XferH`. -/
def stElectJ (ac : AntCtx GF) (i : SID) (rc : RCtx GF) (s : SState) (b : Bool) (o : Option (Nat × Nat × Nat × Nat)) :
    IProp GF :=
  iprop((⌜rc.pvd = true⌝ ∨ ∃ e li lt : Nat, ⌜o = some (e, s.term + 1, li, lt)⌝ ∗
      pvQuorum ac.γg rc.hk i (s.term + 1) e) ∨ ⌜b = true⌝ ∗ XferH ac i rc)

instance stElectJ_persistent ac i rc s b o : Persistent (stElectJ (GF := GF) ac i rc s b o) := by
  unfold stElectJ; infer_instance

/-- (helper ev) **The election's term write** (`.term .elect`, `accOk_stableSetElectT`): the role reported
candidate from the deposit (`winRoleOk`; a write not waiting for `Attach` is the boot term's, `1`, never an
election's, above the view's term), why it may start (`ant_electQ`'s `Q`: pre-vote off, or a pre-election's
quorum and tokens); the vote fact of the election and the node's term token minted, given back to raft with the
window (`winPost`: `electSelf` passes them to its own vote and its vote requests). (#68 H2b, helper hu: §12.6.2 T2) The
window's justification taken apart by the caller (`winRes_elect`): its epoch token (raft's half at `o`) travels in the
window's `X`; the pre-grants refute the epoch closed against it (`ant_electQ`), and the report closes the epoch
(`roleSI_pvClose`), giving `winPost`'s token at `none`. (#68 H2b, helper hw: §12.8.d K9) Or a transfer's: the
TimeoutNow token at `true` and `XferH` give the view's `xfer` (`stElectJ`). -/
theorem ant_stElect (ac : AntCtx GF) (γa γr : SID → GName) (γo : GName) (γd : RoleD) (k : Nat) (i : SID)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (H : SlHyp ac γa γr γo γd k i LF tc) (s : SState) (op : StableOp)
    (hok : pendStOk s (.term .elect) op) (pre : Bool)
    (hpre : pre = true → op = .setU (go!"CurrentTerm" : List w8) (W64 1)) (b : Bool)
    (o : Option (Nat × Nat × Nat × Nat)) :
    slCtx ac γr γo γd tc i ∗ stElectJ ac i tc.rc s b o ∗
      winResXE ac.γg tc.rc i s (.term .elect) (pwQ tc.rc (.term .elect)) iprop(True) ∗
      tc.rc.hk.elect.tnSt i b ∗ tc.rc.hk.elect.pvSt i o ∗ armR ac.γ i (some tc.rc.dur.pw) ⊢
      ∃ P : IProp GF, syncArgPre tc pre P ∗ (P -∗ wrStep tc (stEvV op) (stWinB ac.γg tc.rc i op)
        (tc.rc.hk.img.ar i op.w) (tc.rc.hk.img.cl i op.w)) := by
  have hop : op = .setU (go!"CurrentTerm" : List w8) (W64 (s.term + 1)) := hok
  subst hop
  iintro ⟨#Hctx, #Hwhy, HW, Htn, Hpo, HaR⟩
  unfold slCtx
  icases Hctx with ⟨Hinv, Hg, Hrd, Hsi, Hc, Hd⟩
  ihave HW := (winResXE_inX ac.γg tc.rc i s (.term .elect) (pwQ tc.rc (.term .elect))
    iprop(tc.rc.hk.elect.tnSt i b ∗ tc.rc.hk.elect.pvSt i o) iprop(True)).1 $$ [HW Htn Hpo]
  · iframe HW Htn Hpo
  ihave ⟨%st, %hst, Hsy⟩ := ant_syncWinX ac H.hs H.hL H.hE' γa γr H.hlk H.hfx γo γd k i H.hik H.hk tc H.hsc H.hrR H.hcell H.hel
    H.hi H.hresp H.hsz pre ac.γg s (.term .elect)
    iprop(pwQ tc.rc (.term .elect) ∗ (tc.rc.hk.elect.tnSt i b ∗ tc.rc.hk.elect.pvSt i o)) (fun d => by simp) iprop(True)
    $$ [Hinv Hg Hrd Hsi Hc Hd HW]
  · iframe Hinv Hg Hrd Hsi Hc Hd HW
  iexists _
  iframe Hsy
  iintro HP
  have hC : RepAccVX ac γr i (stEvV (.setU (go!"CurrentTerm" : List w8) (W64 (s.term + 1))))
      (fun v => { v with ann := some (.term (uint.nat (W64 (s.term + 1)))), xfer := false }) (some tc.rc.dur.pw)
      iprop(slCtx ac γr γo γd tc i ∗ stElectJ ac i tc.rc s b o ∗
        synced γd tc.rc st pre (winResXE ac.γg tc.rc i s (.term .elect)
          iprop(pwQ tc.rc (.term .elect) ∗ (tc.rc.hk.elect.tnSt i b ∗ tc.rc.hk.elect.pvSt i o)) iprop(True)))
      (fun v => iprop(roleG γr i v.role ∗
        tokSet ac.γ (viewToks i (madeOf { v with ann := some (.term (uint.nat (W64 (s.term + 1)))), xfer := false })) ∗
        ⌜1 ≤ (madeOf { v with ann := some (.term (uint.nat (W64 (s.term + 1)))), xfer := false }).dur.term ∧
          (madeOf { v with ann := some (.term (uint.nat (W64 (s.term + 1)))), xfer := false }).dur.term < 2 ^ 63⌝ ∗
        ⌜some tc.rc.dur.pw = none → (.term (uint.nat (W64 (s.term + 1))) : Write) = .term v.dur.term⌝ ∗
        (armR ac.γ i (some tc.rc.dur.pw) -∗ stWinB ac.γg tc.rc i (.setU (go!"CurrentTerm" : List w8) (W64 (s.term + 1)))))) := by
    intro v
    iintro ⟨%hann0, %hbd, Hrole, #Hvt, Hview, Hxv, HaR0, #Hctx, #Hwhy, HP⟩
    unfold slCtx
    icases Hctx with ⟨Hinv, Hg, Hrd, Hsi, Hc, Hd⟩
    imod ant_winBackX γr γo γd ac.γ ac.γg tc.rc i s (.term .elect)
      iprop(pwQ tc.rc (.term .elect) ∗ (tc.rc.hk.elect.tnSt i b ∗ tc.rc.hk.elect.pvSt i o)) st hst pre v.role
      $$ [Hsi HP Hrole] with ⟨HW, Hrole, Hro⟩
    · iframe Hsi HP Hrole
    ihave ⟨HW, Htn, Hpo⟩ := (winResXE_inX ac.γg tc.rc i s (.term .elect) (pwQ tc.rc (.term .elect))
      iprop(tc.rc.hk.elect.tnSt i b ∗ tc.rc.hk.elect.pvSt i o) iprop(True)).2 $$ HW
    imod winRes_viewX ac γa H.hlk k i H.hik tc.rc v s (.term .elect) (pwQ tc.rc (.term .elect)) $$ [Hinv Hc Hd Hg Hview HW]
      with ⟨Hview, HW, %hv⟩
    · iframe Hinv Hc Hd Hg Hview HW
    obtain ⟨hlog, hvt, hterm, hT62, -, hvle, -⟩ := hv
    -- (helper hu: §12.6.2 T2) the pre-grants, a closed epoch's refuted by the live epoch's token; (helper hw: §12.8.d K9)
    -- or a transfer's, the view's `xfer` from `XferH`; then the close
    rw [H.hel.pv o]
    ihave HJ : |={⊤}=> pvStA ac.γ i o ∗ tc.rc.hk.elect.tnSt i b ∗ xvH ac.γ i (v.xfer, v.tnIn) ∗
        armR ac.γ i (some tc.rc.dur.pw) ∗
        ∃ Q : List SID, ⌜Q.Nodup ∧ (∀ j ∈ Q, j ≠ i) ∧ (ac.cfg.preVote = false ∨ v.xfer = true ∨
          ((∀ j ∈ Q, j ∈ ac.γg.srvs) ∧ ac.γg.srvs.length < 2 * (Q.length + 1)))⌝ ∗
          tokSet ac.γ (Q.map (fun j => Tok.fact (preGrantFactOf j i (s.term + 1)))) $$ [Hg Hsi Hpo Hwhy Htn Hxv HaR0]
    · iunfold stElectJ at Hwhy
      icases Hwhy with (#Hw0 | ⟨%hb, #Hx⟩)
      · imod ant_electQ ac γa γr γo γd k i LF tc H (s.term + 1) o $$ [Hg Hsi Hpo Hw0] with ⟨Hpo, %Q, %hQA, #HQt⟩
        · iframe Hg Hsi Hpo Hw0
        obtain ⟨hQ, hQi, hA⟩ := hQA
        imodintro
        iframe Hpo Htn Hxv HaR0
        iexists Q
        iframe HQt
        ipureintro
        refine ⟨hQ, hQi, ?_⟩
        rcases hA with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · subst hb
        iunfold XferH at Hx
        imod Hx $$ %v Htn Hxv HaR0 with ⟨%hx, Htn, Hxv, HaR0⟩
        imodintro
        iframe Hpo Htn Hxv HaR0
        iexists []
        isplitr
        · ipureintro; exact ⟨List.nodup_nil, by simp, Or.inr (Or.inl hx)⟩
        · simp only [List.map_nil]; iapply tokSet_nil
    imod HJ with ⟨Hpo, Htn, Hxv, HaR0, %Q, %hQA, #HQt⟩
    obtain ⟨hQ, hQi, hA⟩ := hQA
    -- (#68 H2b, helper hx: §12.8.d K10) the report closes the epoch and takes the TimeoutNow token back (`false`)
    rw [H.hel.tn b]
    imod roleSI_pvClose ac k i H.hik γr γo γd tc.rc o b $$ [Hsi Hinv Hpo Htn] with ⟨Hpo, Htn⟩
    · iframe Hsi Hinv Hpo Htn
    -- (#68 H2b, helper ib: §12.8.f M-8) the election clears `xfer`: the mirror with it (the token now `false`)
    imod roleSI_xmClearX ac.γ ac.γg γr γo γd tc.rc i ⊤ (fun _ _ => CoPset.mem_full) v.xfer v.tnIn $$ [Htn Hxv]
      with ⟨Htn, Hxv⟩
    · iframe Hsi Htn Hxv
    ihave %hro := winBack_pure _ _ γd $$ Hro
    imod gprot.psLb_get ⊤ CoPset.subseteq_top ac.γg $$ Hg with ⟨%σ1, %hg1, #Hlb⟩
    have h0 : uint.nat (W64 (s.term + 1)) = s.term + 1 := by have := hT62; word
    have hnp : pre = true → False := by
      intro h
      have e := hpre h
      simp only [StableOp.setU.injEq, _root_.true_and] at e
      have e2 : uint.nat (W64 (s.term + 1)) = uint.nat (W64 1) := by rw [e]
      rw [h0] at e2
      have e3 : uint.nat (W64 1) = 1 := by word
      rw [e3] at e2
      omega
    have hrole : v.role = candidate := by
      rcases hro with h | h
      · exact h
      · exact (hnp h).elim
    ihave #Hsw : synW γd $$ [Hro]
    · icases Hro with (⟨-, #Hsw⟩ | %hp)
      · iexact Hsw
      · exact (hnp hp).elim
    imodintro
    iexists (.ready (nameOf i) :: Q.map (fun j => .fact (preGrantFactOf j i (v.dur.term + 1)))),
      [.fact (voteFactOf i (v.dur.term + 1) v.dur.log.length (github_com.hashicorp.raft.proto.lastTerm v.dur.log)),
        .term (nameOf i) ((v.dur.term + 1 : Nat) : Int)],
      (fun σ => ac.cfg.preVote = false ∨ v.xfer = true ∨
        ((∀ j ∈ Q, j ∈ σ.srvs) ∧ σ.srvs.length < 2 * (Q.length + 1))), σ1
    isplitr
    · ipureintro
      refine ⟨?_, aStable_elect i v ac.cfg Q, ?_⟩
      · have hacc := accOk_stableSetElectT simLaws.stableSetElect ac.cfg i v Q hann0 hrole hQ hQi
        have hev : stEvV (.setU (go!"CurrentTerm" : List w8) (W64 (s.term + 1))) =
            evStableSetU go!"CurrentTerm" (v.dur.term + 1) := by
          show evStableSetUV _ _ = _
          rw [evStableSetUV_eq _ _ (by rw [h0]; omega), h0, hterm]
        rw [hev, h0, ← hterm]
        exact hacc
      · have hs : σ1.srvs = ac.γg.srvs := hg1.2.1
        rcases hA with h | h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨fun j hj => by rw [hs]; exact h1 j hj, by rw [hs]; exact h2⟩)
    isplitr
    · iapply tokSet_cons; iframe Hrd; rw [hterm]; iexact HQt
    iframe Hlb Hview Hxv HaR0
    iintro #Hnt
    dsimp only
    iframe Hrole
    iunfold tokSet at Hnt
    ihave #Hvf : tokF ac.γ (.fact (voteFactOf i (s.term + 1) s.log.length
        (github_com.hashicorp.raft.proto.lastTerm s.log))) $$ []
    · iapply Hnt; ipureintro; rw [hterm, hlog]; simp
    ihave #Htm : tokF ac.γ (.term (nameOf i) ((s.term + 1 : Nat) : Int)) $$ []
    · iapply Hnt; ipureintro; rw [hterm]; simp
    isplitr
    · rw [viewToks_nil i (madeOf { v with ann := some (.term (uint.nat (W64 (s.term + 1)))), xfer := false })
        (by show v.role ≠ leader; rw [hrole]; decide)
        (by show v.dur.vterm ≠ uint.nat (W64 (s.term + 1)); rw [h0]; omega)]
      iapply tokSet_nil
    isplitr
    · ipureintro
      show 1 ≤ uint.nat (W64 (s.term + 1)) ∧ uint.nat (W64 (s.term + 1)) < 2 ^ 63
      rw [h0]; omega
    isplitr
    · ipureintro; intro h; cases h
    iintro HaR'
    ihave HW := winRes_fillB ac.γg tc.rc i s ac.γ H.hwb iprop(True) $$ [HW HaR']
    · iframe HW HaR'
    iunfold stWinB
    ileft
    iexists s, .term .elect
    iframe HW
    isplitr
    · ipureintro; rfl
    unfold winPost
    simp only [H.hterm, H.hvote, H.hel.ran, H.hel.tn, H.hel.pv]
    iframe Htm Hvf Hsw Hpo Htn
    try itrivial
  iapply ant_wrStepX ac γa γr γo γd k i LF tc H (stEvV (.setU (go!"CurrentTerm" : List w8) (W64 (s.term + 1))))
    (.term (uint.nat (W64 (s.term + 1))))
    (fun v => { v with ann := some (.term (uint.nat (W64 (s.term + 1)))), xfer := false })
    (stEvV_boot _) (cpOk_stSet i _) (fun v => ⟨rfl, rfl, rfl⟩) (some tc.rc.dur.pw) _ _
    (StableOp.setU (go!"CurrentTerm" : List w8) (W64 (s.term + 1))).w rfl hC
    (fun r => repFits_stU _ _ _ _ (antSCV_name ac H.hsz γa γr k i H.hik) (by decide))
  iframe Hinv Hg Hrd
  unfold slCtx synced
  iframe Hinv Hg Hrd Hsi Hc Hd Hwhy HaR
  iexact HP

/-- (helper hi, §12.1.A L1', L2') **A follower write's acceptance reads its window**: the window back (the deposit
withdrawn), the view's log and term the window's, the view's flight the request's (`ant_vfWin`, the window's flight
token). -/
theorem ant_folWin (ac : AntCtx GF) (γa γr : SID → GName) (γo : GName) (γd : RoleD) (k : Nat) (i : SID)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (H : SlHyp ac γa γr γo γd k i LF tc) (s : SState) (p : Pend)
    (snd : SID) (prev pt : Nat) (ents : RLog) (lci : Nat) (st : w32) (hst : winRoleOk s p st) (pre : Bool)
    (hfw : winFlight (GF := GF) tc.rc.hk i s p =
      iprop(tc.rc.hk.net.flight i (.ae snd s.term prev pt ents lci) ∗ tc.rc.hk.elect.pvSt i none))
    (v : NodeV) :
    slCtx ac γr γo γd tc i ∗ gprot.aeValid ac.γg s.term prev pt ents lci ∗
      synced γd tc.rc st pre (winResX ac.γg tc.rc i s p (pwQ tc.rc p)) ∗ roleG γr i v.role ∗
      viewH ac.γ i v ∗ vfH ac.γ i v.flight ⊢
    |={⊤}=> winResX ac.γg tc.rc i s p (pwQ tc.rc p) ∗ roleG γr i v.role ∗ viewH ac.γ i v ∗ vfH ac.γ i v.flight ∗
      ⌜(roleOkV s p v.role ∨ pre = true) ∧ v.dur.log = s.log ∧ v.dur.term = s.term ∧ s.term < 2 ^ 62 ∧
        s.log.length < 2 ^ 62 ∧ v.flight = some (aeFact snd i v.dur.term prev pt ents lci)⌝ ∗
      ∃ σ1 : PState, ⌜FolA i v prev pt ents lci σ1 ∧ gprot.AeBnd s.term prev pt ents lci⌝ ∗ gprot.psLb ac.γg σ1 := by
  have hi : i ∈ ac.ids := List.mem_of_getElem? H.hik
  iintro ⟨#Hctx, #Hae, HP, Hrole, Hview, Hvf⟩
  unfold slCtx
  icases Hctx with ⟨Hinv, Hg, Hrd, Hsi, Hc, Hd⟩
  imod ant_winBackX γr γo γd ac.γ ac.γg tc.rc i s p (pwQ tc.rc p) st hst pre v.role $$ [Hsi HP Hrole]
    with ⟨HW, Hrole, Hro⟩
  · iframe Hsi HP Hrole
  ihave %hro := winBack_pure _ _ γd $$ Hro
  imod winRes_viewX ac γa H.hlk k i H.hik tc.rc v s p (pwQ tc.rc p) $$ [Hinv Hc Hd Hg Hview HW]
    with ⟨Hview, HW, %hv⟩
  · iframe Hinv Hc Hd Hg Hview HW
  obtain ⟨hlog, -, hterm, hT62, hL62, -, -⟩ := hv
  try iunfold winResX at HW
  iunfold winResXE at HW
  icases HW with ⟨H1, H2, H3, H4, H5, %h6, H7, H8, Hfl⟩
  irevert Hfl
  rw [hfw, H.hfl]
  iintro ⟨Hfl, Hpv⟩
  imod ant_vfWin ac γa H.hlk i hi snd s.term prev pt ents lci v.flight $$ [Hinv Hfl Hvf] with ⟨Hfl, Hvf, %hfv⟩
  · iframe Hinv Hfl Hvf
  imod ant_winNow ac.γg tc.rc i s none (pendDp p) s.term prev pt ents lci $$ [Hc Hd Hg H2 Hae]
    with ⟨H2, %σ1, %hσ1, #Hlb⟩
  · iframe Hc Hd Hg H2 Hae
  imod gprot.aeValid_get ac.γg ⊤ CoPset.subseteq_top s.term prev pt ents lci $$ [Hg Hae] with ⟨%σ0, %hσ0, -⟩
  · iframe Hg Hae
  imodintro
  iframe Hrole Hview Hvf
  isplitl [H1 H2 H3 H4 H5 H7 H8 Hfl Hpv]
  · try iunfold winResX
    iunfold winResXE
    rw [hfw, H.hfl]
    iframe H1 H2 H3 H4 H5 H7 H8 Hfl Hpv
    ipureintro; exact h6
  isplitr
  · ipureintro
    exact ⟨hro, hlog, hterm, hT62, hL62, by rw [hterm]; exact hfv⟩
  iexists σ1
  iframe Hlb
  ipureintro
  refine ⟨⟨by rw [hterm]; exact hσ1.2.1, ?_, hσ1.2.2.2⟩, hσ0.2.2⟩
  show v.dur.term ≤ (σ1.srv i).term
  rw [hσ1.2.2.1, hterm]
  exact Nat.le_refl _

/-- (helper hi, §12.1.A L1') **A follower's append** (`.fstore`, `accOk_logStoreFollower`): the role reported not
leader (the deposit, `winRoleOk`), the request in flight the view's (`ant_folWin`), valid in the node's term (the window's
`aeValid` and raft's state now, `ant_winNow`), the log matched up to `prev + j` (`pendPre`); the batch's size and terms
from the request's validity. -/
theorem ant_logFol (ac : AntCtx GF) (γa γr : SID → GName) (γo : GName) (γd : RoleD) (k : Nat) (i : SID)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (H : SlHyp ac γa γr γo γd k i LF tc) (s : SState) (prev pt : Nat)
    (ents : RLog) (lci j : Nat) (lc : Option Nat) (snd : SID) (hes : ents.drop j ≠ []) :
    slCtx ac γr γo γd tc i ∗ winResX ac.γg tc.rc i s (.fstore prev pt ents lci j lc snd)
        (pwQ tc.rc (.fstore prev pt ents lci j lc snd)) ∗ armR ac.γ i (some tc.rc.dur.pw) ⊢
      ∃ P : IProp GF, syncArgPre tc false P ∗ (P -∗ wrStep tc
        (evLogStoreV (W64 ((prev + j + 1 : Nat) : Int)) (HraftTrace.entsOf (ents.drop j)))
        (logWin ac.γg tc.rc i (.store (prev + j + 1) (ents.drop j)))
        (tc.rc.hk.img.ar i (LogOp.store (prev + j + 1) (ents.drop j)).w)
        (tc.rc.hk.img.cl i (LogOp.store (prev + j + 1) (ents.drop j)).w)) := by
  iintro ⟨#Hctx, HW, HaR⟩
  unfold slCtx
  icases Hctx with ⟨Hinv, Hg, Hrd, Hsi, Hc, Hd⟩
  try iunfold winResX at HW
  iunfold winResXE at HW
  icases HW with ⟨Hpw, Hq, ⟨%D, %g, Hst, %hw⟩, Hh, #Han, %hpp, Hro, Hel, Hfl⟩
  have ehh : pendHyps (GF := GF) ac.γg i s (.fstore prev pt ents lci j lc snd) =
      gprot.aeValid ac.γg s.term prev pt ents lci := rfl
  irevert Hh
  rw [ehh]
  iintro #Hh
  ihave %hlen := gprot.aeValid_len ac.γg s.term prev pt ents lci $$ Hh
  ihave #He := gprot.aeValid_ents ac.γg s.term prev pt ents lci $$ Hh
  ihave HW : winResX ac.γg tc.rc i s (.fstore prev pt ents lci j lc snd) (pwQ tc.rc (.fstore prev pt ents lci j lc snd))
      $$ [Hpw Hq Hst Hro Hel Hfl]
  · try iunfold winResX
    iunfold winResXE
    iframe Hpw Hq Hro Hel Hfl Han
    isplitl [Hst]
    · iexists D, g; iframe Hst; ipureintro; exact hw
    isplitr
    · rw [ehh]; iexact Hh
    ipureintro; exact hpp
  obtain ⟨hpm, hmu, hcase, -⟩ := (hpp : pendPre ac.γg i s (.fstore prev pt ents lci j lc snd))
  have hjl : j < ents.length ∧ s.log.length = prev + j := by
    rcases hcase with h | ⟨rfl, -⟩
    · exact h
    · exact absurd (List.drop_eq_nil_of_le (Nat.le_refl _)) hes
  have hdl : (ents.drop j).length ≤ 64 := by rw [List.length_drop]; omega
  ihave ⟨%st, %hst, Hsy⟩ := ant_syncWinX ac H.hs H.hL H.hE' γa γr H.hlk H.hfx γo γd k i H.hik H.hk tc H.hsc H.hrR H.hcell H.hel
    H.hi H.hresp H.hsz false ac.γg s (.fstore prev pt ents lci j lc snd) (pwQ tc.rc (.fstore prev pt ents lci j lc snd))
    (fun d => by simp) iprop(True) $$ [Hinv Hg Hrd Hsi Hc Hd HW]
  · iframe Hinv Hg Hrd Hsi Hc Hd HW
  iexists _
  iframe Hsy
  iintro HP
  -- the batch's sizes (for the report's fit), under the report's step
  unfold wrStep
  iintro %r
  iunfold emitStep
  iintro HR Hrc
  imod gprot.llogIdx_list_cp ac.γg ⊤ CoPset.subseteq_top s.term ents (fun j => prev + 1 + j) $$ [Hg He] with %hcp
  · iframe Hg He
  have hdata : ∀ e ∈ ents.drop j, e.kind = kCommand → e.data.length ≤ 1000 := fun e he hk =>
    H.hsz.2.2 _ (hcp e (List.mem_of_mem_drop he) hk)
  have hlog' := logN_entsOf (ents.drop j) hdata
  have hC : RepAccVF ac γr i (evLogStoreV (W64 ((prev + j + 1 : Nat) : Int)) (HraftTrace.entsOf (ents.drop j)))
      (fun v => { v with ann := some (.store (prev + j + 1) (ents.drop j)) }) (some tc.rc.dur.pw)
      iprop(slCtx ac γr γo γd tc i ∗ gprot.aeValid ac.γg s.term prev pt ents lci ∗ synced γd tc.rc st false
        (winResX ac.γg tc.rc i s (.fstore prev pt ents lci j lc snd) (pwQ tc.rc (.fstore prev pt ents lci j lc snd))))
      (fun v => iprop(roleG γr i v.role ∗
        tokSet ac.γ (viewToks i (madeOf { v with ann := some (.store (prev + j + 1) (ents.drop j)) })) ∗
        ⌜1 ≤ (madeOf { v with ann := some (.store (prev + j + 1) (ents.drop j)) }).dur.term ∧
          (madeOf { v with ann := some (.store (prev + j + 1) (ents.drop j)) }).dur.term < 2 ^ 63⌝ ∗
        ⌜some tc.rc.dur.pw = none → (.store (prev + j + 1) (ents.drop j) : Write) = .term v.dur.term⌝ ∗
        (armR ac.γ i (some tc.rc.dur.pw) -∗ logWin ac.γg tc.rc i (.store (prev + j + 1) (ents.drop j))))) := by
    intro v
    iintro ⟨%hann0, %hbd, Hrole, #Hvt, Hview, Hvf, Hxv, HaR0, #Hctx, #Hae, HP⟩
    imod ant_folWin ac γa γr γo γd k i LF tc H s (.fstore prev pt ents lci j lc snd) snd prev pt ents lci st hst false
      rfl v $$ [Hctx Hae HP Hrole Hview Hvf] with ⟨HW, Hrole, Hview, Hvf, %hv, %σ1, %hσ1, #Hlb⟩
    · iframe Hctx Hae HP Hrole Hview Hvf
    ihave #Hrd : tokF ac.γ (.ready (nameOf i)) $$ []
    · unfold slCtx; icases Hctx with ⟨-, -, H3, -⟩; iexact H3
    obtain ⟨hro, hlog, hterm, hT62, hL62, hfl⟩ := hv
    have hb := hσ1.2
    have hterms : ∀ e ∈ ents.drop j, e.term < 2 ^ 63 := fun e he => by
      have := hb.2.2.2.2 e (List.mem_of_mem_drop he); omega
    have hrole : v.role ≠ leader := by
      rcases hro with h | h
      · exact h
      · cases h
    imodintro
    iexists [.ready (nameOf i)], [], FolA i v prev pt ents lci, σ1
    isplitr
    · ipureintro
      refine ⟨?_, aStable_fol i v prev pt ents lci, ?_⟩
      · have hacc := accOk_logStoreFollower simLaws.logStoreFollower ac.cfg i snd v prev pt ents lci j hann0 hrole hfl
          (by rw [hlog]; exact hpm) (by rw [hlog]; exact hmu) hjl.1 (by rw [hlog]; exact hjl.2)
        rw [evLogStoreV_eq _ _ (by have := hb.2.1; omega) hterms]
        exact hacc
      · exact hσ1.1
    isplitr
    · iapply tokSet_one; iexact Hrd
    iframe Hlb Hview Hvf Hxv HaR0
    iintro -
    dsimp only
    iframe Hrole
    isplitr
    · rw [viewToks_congr i v (madeOf { v with ann := some (.store (prev + j + 1) (ents.drop j)) }) rfl rfl rfl rfl]
      iexact Hvt
    isplitr
    · ipureintro; exact hbd
    isplitr
    · ipureintro; intro h; cases h
    iintro HaR'
    ihave HW := winRes_fill ac.γg tc.rc i s (.fstore prev pt ents lci j lc snd) (fun d => by simp) ac.γ H.hwb
      $$ [HW HaR']
    · iframe HW HaR'
    iunfold logWin
    ileft
    iexists s, .fstore prev pt ents lci j lc snd
    isplitr
    · ipureintro; rfl
    isplitr
    · unfold discLo; itrivial
    iexact HW
  ihave Hw := ant_wrStepF ac γa γr γo γd k i LF tc H
    (evLogStoreV (W64 ((prev + j + 1 : Nat) : Int)) (HraftTrace.entsOf (ents.drop j)))
    (.store (prev + j + 1) (ents.drop j)) (fun v => { v with ann := some (.store (prev + j + 1) (ents.drop j)) })
    (by show (go!"log.store" : Str) ≠ go!"boot"; decide)
    (cpOk_none (by show ([] : Str) ≠ go!"snapshot"; decide)
      (by show (go!"log.store" : Str) ≠ go!"rpc.send"; decide)
      (by show (go!"log.store" : Str) ≠ go!"rpc.reply"; decide))
    (fun v => ⟨rfl, rfl, rfl⟩) (some tc.rc.dur.pw) _ _ (LogOp.store (prev + j + 1) (ents.drop j)).w rfl hC
    (fun r => repFits_logStore _ _ _ _ (antSCV_name ac H.hsz γa γr k i H.hik) (by omega)) $$ [HP HaR]
  · iframe Hinv Hg Hrd
    unfold slCtx synced
    iframe Hinv Hg Hrd Hsi Hc Hd HaR Hh
    iexact HP
  iunfold wrStep at Hw
  ihave Hw := Hw $$ %r
  iunfold emitStep at Hw
  iapply Hw $$ HR Hrc

/-- (helper hi, §12.1.A L2') **A follower's truncation** (`.trunc`, `accOk_logDeleteV`): as the append, any `first`
and commit reported; with or without the sync (`pre`: the role is not read). -/
theorem ant_logTrunc (ac : AntCtx GF) (γa γr : SID → GName) (γo : GName) (γd : RoleD) (k : Nat) (i : SID)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (H : SlHyp ac γa γr γo γd k i LF tc) (s : SState) (prev pt : Nat)
    (ents : RLog) (lci j : Nat) (snd : SID) (mn mx : w64) (hmn : uint.nat mn = prev + 1 + j)
    (hmx : uint.nat mx = s.log.length) (pre : Bool) :
    slCtx ac γr γo γd tc i ∗ winResX ac.γg tc.rc i s (.trunc prev pt ents lci j snd)
        (pwQ tc.rc (.trunc prev pt ents lci j snd)) ∗ armR ac.γ i (some tc.rc.dur.pw) ⊢
      ∃ P : IProp GF, syncArgPre tc pre P ∗ (P -∗ ∀ (first : w64) (c : Option w64), wrStep tc (delEvV mn mx first c)
        (logWin ac.γg tc.rc i (.del true (uint.nat mn) (uint.nat mx)))
        (tc.rc.hk.img.ar i (LogOp.del true (uint.nat mn) (uint.nat mx)).w)
        (tc.rc.hk.img.cl i (LogOp.del true (uint.nat mn) (uint.nat mx)).w)) := by
  iintro ⟨#Hctx, HW, HaR⟩
  unfold slCtx
  icases Hctx with ⟨Hinv, Hg, Hrd, Hsi, Hc, Hd⟩
  try iunfold winResX at HW
  iunfold winResXE at HW
  icases HW with ⟨Hpw, Hq, ⟨%D, %g, Hst, %hw⟩, Hh, #Han, %hpp, Hro, Hel, Hfl⟩
  have ehh : pendHyps (GF := GF) ac.γg i s (.trunc prev pt ents lci j snd) =
      gprot.aeValid ac.γg s.term prev pt ents lci := rfl
  irevert Hh
  rw [ehh]
  iintro #Hh
  ihave HW : winResX ac.γg tc.rc i s (.trunc prev pt ents lci j snd) (pwQ tc.rc (.trunc prev pt ents lci j snd))
      $$ [Hpw Hq Hst Hro Hel Hfl]
  · try iunfold winResX
    iunfold winResXE
    iframe Hpw Hq Hro Hel Hfl Han
    isplitl [Hst]
    · iexists D, g; iframe Hst; ipureintro; exact hw
    isplitr
    · rw [ehh]; iexact Hh
    ipureintro; exact hpp
  obtain ⟨hpm, hmu, hj, hle, hconf⟩ := (hpp : pendPre ac.γg i s (.trunc prev pt ents lci j snd))
  ihave ⟨%st, %hst, Hsy⟩ := ant_syncWinX ac H.hs H.hL H.hE' γa γr H.hlk H.hfx γo γd k i H.hik H.hk tc H.hsc H.hrR H.hcell H.hel
    H.hi H.hresp H.hsz pre ac.γg s (.trunc prev pt ents lci j snd) (pwQ tc.rc (.trunc prev pt ents lci j snd))
    (fun d => by simp) iprop(True) $$ [Hinv Hg Hrd Hsi Hc Hd HW]
  · iframe Hinv Hg Hrd Hsi Hc Hd HW
  iexists _
  iframe Hsy
  iintro HP %first %c
  have hC : RepAccVF ac γr i (delEvV mn mx first c)
      (fun v => { v with ann := some (.del (uint.nat mn) (uint.nat mx)) }) (some tc.rc.dur.pw)
      iprop(slCtx ac γr γo γd tc i ∗ gprot.aeValid ac.γg s.term prev pt ents lci ∗ synced γd tc.rc st pre
        (winResX ac.γg tc.rc i s (.trunc prev pt ents lci j snd) (pwQ tc.rc (.trunc prev pt ents lci j snd))))
      (fun v => iprop(roleG γr i v.role ∗
        tokSet ac.γ (viewToks i (madeOf { v with ann := some (.del (uint.nat mn) (uint.nat mx)) })) ∗
        ⌜1 ≤ (madeOf { v with ann := some (.del (uint.nat mn) (uint.nat mx)) }).dur.term ∧
          (madeOf { v with ann := some (.del (uint.nat mn) (uint.nat mx)) }).dur.term < 2 ^ 63⌝ ∗
        ⌜some tc.rc.dur.pw = none → (.del (uint.nat mn) (uint.nat mx) : Write) = .term v.dur.term⌝ ∗
        (armR ac.γ i (some tc.rc.dur.pw) -∗ logWin ac.γg tc.rc i (.del true (uint.nat mn) (uint.nat mx))))) := by
    intro v
    iintro ⟨%hann0, %hbd, Hrole, #Hvt, Hview, Hvf, Hxv, HaR0, #Hctx, #Hae, HP⟩
    imod ant_folWin ac γa γr γo γd k i LF tc H s (.trunc prev pt ents lci j snd) snd prev pt ents lci st hst pre
      rfl v $$ [Hctx Hae HP Hrole Hview Hvf] with ⟨HW, Hrole, Hview, Hvf, %hv, %σ1, %hσ1, #Hlb⟩
    · iframe Hctx Hae HP Hrole Hview Hvf
    ihave #Hrd : tokF ac.γ (.ready (nameOf i)) $$ []
    · unfold slCtx; icases Hctx with ⟨-, -, H3, -⟩; iexact H3
    obtain ⟨-, hlog, hterm, hT62, hL62, hfl⟩ := hv
    imodintro
    iexists [.ready (nameOf i)], [], FolA i v prev pt ents lci, σ1
    isplitr
    · ipureintro
      refine ⟨?_, aStable_fol i v prev pt ents lci, ?_⟩
      · exact accOk_logDeleteV ac.cfg i snd v prev pt ents lci j mn mx first c (uint.nat mn) (uint.nat mx) hann0 hfl
          (by rw [hlog]; exact hpm) (by rw [hlog]; exact hmu) hj hmn (by rw [hmx, hlog]) (by rw [hmn, hmx]; exact hle)
          (by rw [hlog, hmn]; exact hconf) (sint_nat _ (by omega)) (sint_nat _ (by omega))
      · exact hσ1.1
    isplitr
    · iapply tokSet_one; iexact Hrd
    iframe Hlb Hview Hvf Hxv HaR0
    iintro -
    dsimp only
    iframe Hrole
    isplitr
    · rw [viewToks_congr i v (madeOf { v with ann := some (.del (uint.nat mn) (uint.nat mx)) }) rfl rfl rfl rfl]
      iexact Hvt
    isplitr
    · ipureintro; exact hbd
    isplitr
    · ipureintro; intro h; cases h
    iintro HaR'
    ihave HW := winRes_fill ac.γg tc.rc i s (.trunc prev pt ents lci j snd) (fun d => by simp) ac.γ H.hwb
      $$ [HW HaR']
    · iframe HW HaR'
    iunfold logWin
    ileft
    iexists s, .trunc prev pt ents lci j snd
    isplitr
    · ipureintro; show LogOp.del true (uint.nat mn) (uint.nat mx) = .del true (prev + 1 + j) s.log.length
      rw [hmn, hmx]
    isplitr
    · unfold discLo; itrivial
    iexact HW
  iapply ant_wrStepF ac γa γr γo γd k i LF tc H (delEvV mn mx first c) (.del (uint.nat mn) (uint.nat mx))
    (fun v => { v with ann := some (.del (uint.nat mn) (uint.nat mx)) })
    (by cases c <;> (show (go!"log.delete" : Str) ≠ go!"boot"; decide))
    (cpOk_del i mn mx first c)
    (fun v => ⟨rfl, rfl, rfl⟩) (some tc.rc.dur.pw) _ _ (LogOp.del true (uint.nat mn) (uint.nat mx)).w rfl hC
    (fun r => repFits_del _ _ _ _ _ _ (antSCV_name ac H.hsz γa γr k i H.hik))
  iframe Hinv Hg Hrd
  unfold slCtx synced
  iframe Hinv Hg Hrd Hsi Hc Hd HaR Hh
  iexact HP

/-! ### The laws, but at the windows they leave -/

/-- A law's step at a window family, given back at a larger one. -/
theorem wrStep_mono (tc : TracerCtx GF) (ev : Event) (W1 W2 Ar Cl : IProp GF) :
    wrStep tc ev W1 Ar Cl ∗ (W1 -∗ W2) ⊢ wrStep tc ev W2 Ar Cl := by
  unfold wrStep emitStep
  iintro ⟨Hs, Hw⟩ %r HR Hrc
  imod Hs $$ HR Hrc with ⟨%Hfit, Hsent, Hk⟩
  imodintro
  iframe Hsent
  isplitr
  · ipureintro; exact Hfit
  iintro #Hok
  imod Hk $$ Hok with ⟨H1, H2, H3⟩
  imodintro
  dsimp only
  iframe H2 H3
  iapply Hw $$ H1

/-- (helper ha, design (b)) **A writer's flush, then its sync**: the window's second quarter (or a receipt it came with)
flushed (`ant_flushSlot`), the receipt for the rest (the arm reads it, `ant_arm`). -/
theorem flushCore (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (tc : TracerCtx GF)
    (i : SID) (hi : i ∈ ac.ids) (hcell : tc.cellR = cellH ac.γ i) (hwb : tc.rc.hk.img.wb = antWb ac.γ) (v : Pend)
    (pre : Bool) (K : IProp GF) :
    antInv ac ∗ tieF ac.γ i tc.rc.dur.pw ∗ (pwQ tc.rc v ∨ tc.rc.hk.img.wb i tc.rc.dur.pw) ∗
      (armR ac.γ i (some tc.rc.dur.pw) -∗ ∃ P : IProp GF, syncArgPre tc pre P ∗ (P -∗ K)) ⊢
      ∃ P' : IProp GF, flushArg tc P' ∗ (P' -∗ syncArgPre tc pre K) := by
  iintro ⟨#Hinv, #Ht, Hs2, Hrest⟩
  ihave ⟨%P', Hfa, Hk⟩ := ant_flushSlot ac γa hlk tc i hi hcell hwb v $$ [Hs2]
  · iframe Hinv Ht Hs2
  iexists P'
  iframe Hfa
  iintro HP'
  ihave HaR := Hk $$ HP'
  ihave ⟨%P, Hsy, Hw⟩ := Hrest $$ HaR
  iapply syncArgPre_mono
  iframe Hsy Hw

/-- A write's window, its second quarter flushed. -/
theorem flushWin (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (tc : TracerCtx GF)
    (i : SID) (hi : i ∈ ac.ids) (hcell : tc.cellR = cellH ac.γ i) (hwb : tc.rc.hk.img.wb = antWb ac.γ) (s : SState)
    (p : Pend) (hp : ∀ d, p ≠ .discard d) (pre : Bool) (K : IProp GF) :
    antInv ac ∗ tieF ac.γ i tc.rc.dur.pw ∗ winRes ac.γg tc.rc i s p ∗
      (winResX ac.γg tc.rc i s p (pwQ tc.rc p) ∗ armR ac.γ i (some tc.rc.dur.pw) -∗
        ∃ P : IProp GF, syncArgPre tc pre P ∗ (P -∗ K)) ⊢
      ∃ P' : IProp GF, flushArg tc P' ∗ (P' -∗ syncArgPre tc pre K) := by
  iintro ⟨#Hinv, #Ht, HW, Hrest⟩
  ihave ⟨HW, Hs2⟩ := winRes_take ac.γg tc.rc i s p hp $$ HW
  iapply flushCore ac γa hlk tc i hi hcell hwb p pre K
  iframe Hinv Ht Hs2
  iintro HaR
  iapply Hrest
  iframe HW HaR

/-- No deposit (a rewrite of the stored term, or a law left open): the flush asks nothing. -/
theorem flushNone (tc : TracerCtx GF) (pre : Bool) (K : IProp GF) :
    (∃ P : IProp GF, syncArgPre tc pre P ∗ (P -∗ K)) ⊢
      ∃ P' : IProp GF, flushArg tc P' ∗ (P' -∗ syncArgPre tc pre K) := by
  iintro ⟨%P, Hsy, Hw⟩
  iexists iprop(True)
  isplitr
  · iapply flushArg_true
  iintro -
  iapply syncArgPre_mono
  iframe Hsy Hw

/-- **The stable store law's body at a window** of `stWin`. -/
theorem ant_stBody (ac : AntCtx GF) (γa γr : SID → GName) (γo : GName) (γd : RoleD) (k : Nat) (i : SID)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (H : SlHyp ac γa γr γo γd k i LF tc) (op : StableOp) (pre : Bool)
    (hpre : pre = true → op = .setU (go!"CurrentTerm" : List w8) (W64 1)) :
    slCtx ac γr γo γd tc i ∗ tieF ac.γ i tc.rc.dur.pw ∗ XferH ac i tc.rc ∗ stWin ac.γg tc.rc i op ⊢
      ∃ P' : IProp GF, flushArg tc P' ∗
        (P' -∗ syncArgPre tc pre (wrStep tc (stEvV op) (stWinB ac.γg tc.rc i op) (tc.rc.hk.img.ar i op.w)
          (tc.rc.hk.img.cl i op.w))) := by
  have hi : i ∈ ac.ids := List.mem_of_getElem? H.hik
  iintro ⟨#Hctx, #Htie, #Hx, HW⟩
  ihave #Hinv : antInv ac $$ [Hctx]
  · unfold slCtx; icases Hctx with ⟨H1, -⟩; iexact H1
  iunfold stWin at HW
  icases HW with (⟨%s, %p, %hok, HW⟩ | ⟨%vb, %s, %hop, Hq, ⟨%li, %lt, #Hcand, %hup, #Han, HpwW⟩, %st, Hro⟩ |
    ⟨%kb, %v0, %D, %g, %hop, Hst, Hpw⟩)
  · rcases p with es | ⟨e, k', p'⟩ | ⟨prev, pt, ents, lci, j, snd⟩ | ⟨prev, pt, ents, lci, j, lc, snd⟩ | d |
      ⟨c, li, lt⟩ | (t | _)
    · exact (hok : False).elim
    · exact (hok : False).elim
    · exact (hok : False).elim
    · exact (hok : False).elim
    · exact (hok : False).elim
    · have hop : op = .setU (go!"LastVoteTerm" : List w8) (W64 s.term) := hok
      subst hop
      iapply flushWin ac γa H.hlk tc i hi H.hcell H.hwb s (.vote c li lt) (fun d => by simp) pre
      iframe Hinv Htie HW
      iintro HW
      iapply ant_stVoteTerm ac γa γr γo γd k i LF tc H s c li lt pre
      iframe Hctx HW
    · have hop : op = .setU (go!"CurrentTerm" : List w8) (W64 (t : Int)) := hok
      subst hop
      iapply flushWin ac γa H.hlk tc i hi H.hcell H.hwb s (.term (.set t)) (fun d => by simp) pre
      iframe Hinv Htie HW
      iintro HW
      iapply ant_stTermSet ac γa γr γo γd k i LF tc H s t pre hpre
      iframe Hctx HW
    · -- (helper hu: §12.6.2.A T2) the election's justification taken apart, its epoch token kept with its reason;
      -- (helper hw: §12.8.d K9) a transfer's by `XferH`
      ihave ⟨HW, %bw, %ow, Htn, Hpo, #Hwhy⟩ := winRes_elect ac.γg tc.rc i s $$ HW
      ihave #HJ : stElectJ ac i tc.rc s bw ow $$ []
      · iunfold electWhy at Hwhy
        iunfold stElectJ
        icases Hwhy with (%hp | %hbw | #Hq)
        · ileft; ileft; ipureintro; exact hp
        · iright; iframe Hx; ipureintro; exact hbw
        · ileft; iright; iexact Hq
      ihave ⟨HW, Hs2⟩ := winResE_take ac.γg tc.rc i s (.term .elect) (fun d => by simp) iprop(True) $$ HW
      iapply flushCore ac γa H.hlk tc i hi H.hcell H.hwb (.term .elect) pre
      iframe Hinv Htie Hs2
      iintro HaR
      iapply ant_stElect ac γa γr γo γd k i LF tc H s op hok pre hpre bw ow
      iframe Hctx HJ HW Htn Hpo HaR
  · obtain ⟨rfl, hvt⟩ := hop
    unfold pwW
    icases HpwW with ⟨Hq1, Hs2⟩
    iapply flushCore ac γa H.hlk tc i hi H.hcell H.hwb (.vote vb li lt) pre
    iframe Hinv Htie Hs2
    iintro HaR
    iapply ant_stVoteCand ac γa γr γo γd k i LF tc H vb s li lt st hvt hup pre hpre
    iframe Hctx Hq Hcand Han Hro HaR
    iexact Hq1
  · obtain ⟨rfl, hv0, rfl⟩ := hop
    iapply flushNone
    iapply ant_stSame ac γa γr γo γd k i LF tc H D g v0 hv0 pre
    iframe Hctx Hst Hpw

/-- **The deployment's stable store law** (`stWriteLaw` at raft's windows `stWin`, given back as `stWinB`), (helper hw)
over `XferH` (a transfer's election). -/
theorem ant_stWriteLaw (ac : AntCtx GF) (γa γr : SID → GName) (γo : GName) (γd : RoleD) (k : Nat) (i : SID)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (H : SlHyp ac γa γr γo γd k i LF tc) :
    slCtx ac γr γo γd tc i ∗ tieF ac.γ i tc.rc.dur.pw ∗ XferH ac i tc.rc ⊢
      stWriteLaw tc (W64 1) (stWin ac.γg tc.rc i) (stWinB ac.γg tc.rc i) (fun op => tc.rc.hk.img.ar i op.w)
        (fun op => tc.rc.hk.img.cl i op.w) := by
  iintro ⟨#Hctx, #Htie, #Hx⟩
  unfold stWriteLaw
  iintro !> %op %pre %hpre HW
  have h := ant_stBody ac γa γr γo γd k i LF tc H op pre hpre
  unfold wrStep at h
  iapply h
  iframe Hctx Htie Hx HW

/-- **The deployment's log store append law** (`logWriteLaw` at raft's windows `logWin`): a leader's append
(`ant_logLeader`), (helper hi) a follower's (`ant_logFol`; one storing nothing is no `StoreLogs`); a configuration
entry's is refuted (the run's configuration is fixed); a delete's window is no append's. -/
theorem ant_logWriteLaw (ac : AntCtx GF) (γa γr : SID → GName) (γo : GName) (γd : RoleD) (k : Nat) (i : SID)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (H : SlHyp ac γa γr γo γd k i LF tc) :
    slCtx ac γr γo γd tc i ∗ tieF ac.γ i tc.rc.dur.pw ⊢
      logWriteLaw tc (logWin ac.γg tc.rc i) (logWin ac.γg tc.rc i) (fun op => tc.rc.hk.img.ar i op.w)
        (fun op => tc.rc.hk.img.cl i op.w) := by
  have hi : i ∈ ac.ids := List.mem_of_getElem? H.hik
  iintro ⟨#Hctx, #Htie⟩
  unfold logWriteLaw
  iintro !> %first %es %hes HW
  suffices h : slCtx ac γr γo γd tc i ∗ tieF ac.γ i tc.rc.dur.pw ∗ logWin ac.γg tc.rc i (.store first es) ⊢
      ∃ P' : IProp GF, flushArg tc P' ∗
        (P' -∗ syncArgPre tc false (wrStep tc (evLogStoreV (W64 (first : Int)) (HraftTrace.entsOf es))
          (logWin ac.γg tc.rc i (.store first es)) (tc.rc.hk.img.ar i (LogOp.store first es).w)
          (tc.rc.hk.img.cl i (LogOp.store first es).w))) by
    unfold wrStep at h
    iapply h
    iframe Hctx Htie HW
  iintro ⟨#Hctx, #Htie, HW⟩
  ihave #Hinv : antInv ac $$ [Hctx]
  · unfold slCtx; icases Hctx with ⟨H1, -⟩; iexact H1
  iunfold logWin at HW
  icases HW with (⟨%s, %p, %hok, Hd, HW⟩ | ⟨%mn, %mx, %h, -⟩)
  rotate_left
  · cases h
  rcases p with es' | ⟨e, k', p'⟩ | ⟨prev, pt, ents, lci, j, snd⟩ | ⟨prev, pt, ents, lci, j, lc, snd⟩ | d |
    ⟨c, li, lt⟩ | (t | _)
  · have hop : LogOp.store first es = .store (s.log.length + 1) es' := hok
    simp only [LogOp.store.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    iapply flushWin ac γa H.hlk tc i hi H.hcell H.hwb s (.app es) (fun d => by simp) false
    iframe Hinv Htie HW
    iintro HW
    iapply ant_logLeader ac γa γr γo γd k i LF tc H s es hes
    iframe Hctx HW
  · iunfold winRes at HW
    icases HW with ⟨-, -, -, -, -, %hpp, -⟩
    have hf : ac.γg.cfgFixed = false := hpp.2.2.2.2.2
    rw [ac.fixed] at hf
    cases hf
  · have hop : LogOp.store first es = .del true (prev + 1 + j) s.log.length := hok
    cases hop
  · have hop : LogOp.store first es = .store (prev + j + 1) (ents.drop j) := hok
    simp only [LogOp.store.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    iapply flushWin ac γa H.hlk tc i hi H.hcell H.hwb s (.fstore prev pt ents lci j lc snd) (fun d => by simp) false
    iframe Hinv Htie HW
    iintro HW
    iapply ant_logFol ac γa γr γo γd k i LF tc H s prev pt ents lci j lc snd hes
    iframe Hctx HW
  · have hop : ∃ mn mx, LogOp.store first es = .del true mn mx := hok
    obtain ⟨_, _, h⟩ := hop
    cases h
  · exact (hok : False).elim
  · exact (hok : False).elim
  · exact (hok : False).elim

/-- (helper hi, §12.1.A) **The deployment's log store delete law** (`logDelLaw` at raft's windows `logWin`): a
follower's truncation (`ant_logTrunc`, row L2'); an install's or `NewRaft`'s discard (row L12) and the snapshot
goroutine's compaction (row L13) refuted by raft's `noSnap = false` in their windows (N1) against the deployment's
`noSnap`; no other step deletes. -/
theorem ant_logDelLaw (ac : AntCtx GF) (γa γr : SID → GName) (γo : GName) (γd : RoleD) (k : Nat) (i : SID)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (H : SlHyp ac γa γr γo γd k i LF tc) :
    slCtx ac γr γo γd tc i ∗ tieF ac.γ i tc.rc.dur.pw ⊢
      logDelLaw tc (logWin ac.γg tc.rc i) (logWin ac.γg tc.rc i) (fun op => tc.rc.hk.img.ar i op.w)
        (fun op => tc.rc.hk.img.cl i op.w) := by
  have hi : i ∈ ac.ids := List.mem_of_getElem? H.hik
  iintro ⟨#Hctx, #Htie⟩
  unfold logDelLaw
  iintro !> %main %pre %mn %mx HW
  ihave #Hinv : antInv ac $$ [Hctx]
  · unfold slCtx; icases Hctx with ⟨H1, -⟩; iexact H1
  iunfold logWin at HW
  icases HW with (⟨%s, %p, %hok, Hd, HW⟩ | ⟨%a, %b, %h, %hns, -⟩)
  rotate_left
  · rw [H.hns] at hns; cases hns
  rcases p with es' | ⟨e, k', p'⟩ | ⟨prev, pt, ents, lci, j, snd⟩ | ⟨prev, pt, ents, lci, j, lc, snd⟩ | d |
    ⟨c, li, lt⟩ | (t | _)
  · have hop : LogOp.del main (uint.nat mn) (uint.nat mx) = .store (s.log.length + 1) es' := hok
    cases hop
  · have hop : LogOp.del main (uint.nat mn) (uint.nat mx) = .store (s.log.length + 1) [e] := hok
    cases hop
  · have hop : LogOp.del main (uint.nat mn) (uint.nat mx) = .del true (prev + 1 + j) s.log.length := hok
    simp only [LogOp.del.injEq] at hop
    obtain ⟨rfl, hmn, hmx⟩ := hop
    iapply flushWin ac γa H.hlk tc i hi H.hcell H.hwb s (.trunc prev pt ents lci j snd) (fun d => by simp) pre
    iframe Hinv Htie HW
    iintro HW
    ihave ⟨%P, Hsy, Hk⟩ := ant_logTrunc ac γa γr γo γd k i LF tc H s prev pt ents lci j snd mn mx hmn hmx pre $$ [HW]
    · iframe Hctx HW
    iexists P
    iframe Hsy
    iintro HP %first %c %r -
    ihave Hw := Hk $$ HP %first %c
    iunfold wrStep at Hw
    iapply Hw
  · have hop : LogOp.del main (uint.nat mn) (uint.nat mx) = .store (prev + j + 1) (ents.drop j) := hok
    cases hop
  · iunfold discLo at Hd
    icases Hd with ⟨%hns, -⟩
    rw [H.hns] at hns; cases hns
  · exact (hok : False).elim
  · exact (hok : False).elim
  · exact (hok : False).elim

end laws

end HraftAnt
end EtcdGrove
end Perennial
