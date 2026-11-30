/-
Lean-first (no Rocq counterpart).

# #68 H2b: the tracer's caller laws, from the report protocol (helper dl, 2026-11-30)

The tracer's specs (`tracer/{SinkDefs,TracerDefs,TxDefs,RxDefs,StoreDefs}.lean`) leave each report's
protocol work to persistent caller laws in the style of `emitStep`. This module instantiates them for
the traced deployment (`Proto/`):

* **the sink's context** `antSC ac k i` (node `k + 1` of the collector, raft server `i = ac.ids[k]`, name
  `nameOf i`, generation `1`) and its **report state** `antR ac i r`: node `i` idle at some view (`idleTok`,
  which the report protocol's `ant_register`/`ant_claim` consume and give back), and **one time receipt per
  report made** (`⧗ r`);
* **the sequence counter's bound** (`antR_tick`): `emitStep` hands its caller the receipt of the sink's
  numbering step (`Sink.emit` takes it at `ev.Has | FNode`, helper dl), so `R r ∗ ⧗ 1` holds `⧗ (r + 1)`,
  and `r + 1 < receiptBound ≤ 2^62` (the deployment's `ReceiptBoundLe GF (2^62)`, as the kit's counters);
* **a report, generically** (`ant_emitStep`, `ant_emitStepS`): every caller law is an `emitStep`; given
  the report's acceptance (`AccOkC`, from a `sim_<kind>.law`: `Proto/Defs.lean`, `Proto/Laws.lean`), its
  stable protocol premise and its tokens, the step registers the report (`ant_registerC`, or on a synced
  state `ant_register_syncC`), and on the collector's acknowledgment claims the answer (`ant_claimC`; a
  `stale` acknowledgment is impossible at generation `1`) and gives the continuation the new report state
  and the tokens minted;
* **the laws discharged** with them: the four `rpc.fail` laws (`aeLaw`, `rvLaw`, `pvLaw`, `tnLaw`'s third
  parts: `sim_noStep`), each over the report's fit (`repFits`, a hypothesis: see below).

**What is not discharged here** (`notes/hraft-antithesis-h2-refinement.md` §8 "Helper dl"):
* `repFits` of a report is not true of every report the laws quantify over: the transport laws take any
  peer `id` (raft's contract does not tie `RequestVote(id, target, …)`'s `id` to the configuration, so
  `nameV id` is unbounded), the boot law any stored candidate (`LastVoteCand`), and a report carrying
  entries (`log.store`, an append's `rpc.*`) any number of commands of any size (raft's `aeReq` and log
  windows bound neither the batch, though raft's code cuts it at `MaxAppendEntries ≤ 64`, nor a command's
  data, which comes from `Raft.Apply`'s caller). Each fail law here takes `repFits` as a hypothesis.
* every other law needs the tracer's view (`NodeV`, in `idleTok`) tied to raft's state (its role, its
  announced write, its stores' contents, its request in flight), which `antR` does not hold.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.StoreDefs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Proto.Laws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rpctransport.WireLen
public import Dsverify.Proof.github_com.hashicorp.raft.gprot.Ops
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.ServerDefs

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open Iris Iris.BI HraftCheck HraftSim HraftCollect HraftTrace
open github_com.hashicorp.raft github_com.hashicorp.raft.proto

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **Node `i`'s report state after `r` reports**: idle at some view, and a time receipt per report. -/
def antR (ac : AntCtx GF) (i : SID) (r : Nat) : IProp GF :=
  iprop(∃ v : NodeV, idleTok ac i r v ∗ ⧗ r)

/-- **The sink's context of raft server `i`**, the collector's node `k + 1` (`i = ac.ids[k]`): the
deployment's protocol, generation `1`, the report state `antR`. -/
def antSC (ac : AntCtx GF) (k : Nat) (i : SID) : SinkCtx GF :=
  { P := antProto ac, id := W64 ((k + 1 : Nat) : Int), name := nameOf i, gen := W64 1, R := antR ac i }

variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- **The sink's counter is bounded**: a report state and the numbering step's receipt hold one receipt
more, so the new sequence number fits a `uint64`. -/
theorem antR_tick (ac : AntCtx GF) (i : SID) (r : Nat) :
    antR ac i r ∗ ⧗ 1 ⊢ ⌜r + 1 < 2 ^ 64⌝ ∗ ∃ v : NodeV, idleTok ac i r v ∗ ⧗ (r + 1) := by
  iintro ⟨HR, Hrc⟩
  iunfold antR at HR
  icases HR with ⟨%v, Hidle, Hrs⟩
  ihave ⟨%hb, Hrs⟩ := receipt_add_one_lt r $$ [Hrc Hrs]
  · iframe Hrc Hrs
  have hle := ReceiptBoundLe.le (GF := GF) (2 ^ 62)
  isplitr
  · ipureintro; omega
  iexists v
  iframe Hidle Hrs

/-- A report of the sink of `antSC` is registered under the collector's node `k + 1`. -/
theorem antSC_id (ac : AntCtx GF) (k : Nat) (i : SID) (hk : k + 1 < 2 ^ 64) :
    uint.nat (antSC ac k i).id = k + 1 := by
  show uint.nat (W64 ((k + 1 : Nat) : Int)) = k + 1
  word

theorem w64_succ (r : Nat) : W64 ((r + 1 : Nat) : Int) = W64 ((r : Int) + 1) := by
  rw [show ((r + 1 : Nat) : Int) = (r : Int) + 1 by omega]

/-- **The acknowledgment of a report claims its answer**: `taken` (a `stale` acknowledgment is impossible:
the tracers report in generation `1`). -/
theorem ant_ack (ac : AntCtx GF) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (r : Nat) (ev : Event) (v' : NodeV) (nt : List Tok) (c : CpIO) :
    antInv ac ∗ waitTokC ac i (r + 1) (atNode (nameOf i) ev) v' nt c ∗
      sendOk (antSC ac k i).P (repOf (antSC ac k i) (r + 1) ev) ⊢
    |={⊤}=> idleTok ac i (r + 1) v' ∗ tokSet ac.γ nt ∗ cpOut ac.γ c := by
  iintro ⟨#Hinv, Hw, Hok⟩
  unfold sendOk repOf
  simp only [antSC, antProto]
  icases Hok with (Ht | Hst)
  · have hn : uint.nat (W64 ((k + 1 : Nat) : Int)) = k + 1 := by word
    rw [hn]
    iapply ant_claimC ac ⊤ CoPset.subseteq_top k i (r + 1) (atNode (nameOf i) ev) v' nt c hik
    iframe Hinv Hw
    rw [show W64 ((r + 1 : Nat) : Int) = W64 ((r + 1 : Nat) : Int) from rfl]
    iexact Ht
  · unfold antStale
    icases Hst with %h
    exfalso
    have : uint.nat (W64 1) = 1 := by word
    omega

/-- **A report, registered on any state** (`ant_registerC`; its premise `A` holds of every state related by
`Sim`): from the report state, the protocol's tokens and the deposited ticket, the report's step, whose
continuation gets the new report state, the tokens minted and the answer's tickets. -/
theorem ant_emitStep (ac : AntCtx GF) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (ev : Event) (f : NodeV → NodeV) (toks nt : List Tok) (A : PState → Prop) (c : CpIO)
    (hacc : ∀ v, AccOkC ac.cfg i v (atNode (nameOf i) ev) (f v) toks nt A c.1)
    (hst : ∀ v, AStable i v A) (hboot : ev.e ≠ go!"boot") (hvd : ∀ v, (f v).dur = v.dur)
    (hcp : CpOk (atNode (nameOf i) ev) c)
    (hA : ∀ (S : State) (σ : PState) (V : SID → NodeV), Sim ac.cfg S σ V → PInv σ → σ.srvs = ac.ids → A σ)
    (r : Nat) (hfit : repFits (repOf (antSC ac k i) (r + 1) ev)) (Q : Nat → IProp GF) :
    antInv ac ∗ tokF ac.γ (.ready (nameOf i)) ∗ tokSet ac.γ toks ∗ cpTkO ac.γ c.1 ∗
      (∀ r', antR ac i r' -∗ tokSet ac.γ nt -∗ cpOut ac.γ c ={⊤}=∗ Q r') ⊢
    emitStep (antSC ac k i) ev r Q := by
  iintro ⟨#Hinv, #Hrdy, #Hts, Hcin, Hk⟩
  iunfold emitStep
  rw [show (antSC ac k i).R r = antR ac i r from rfl]
  iintro HR Hrc
  ihave ⟨%hr, ⟨%v, Hidle, Hrs⟩⟩ := antR_tick ac i r $$ [HR Hrc]
  · iframe HR Hrc
  imod ant_registerC ac ⊤ CoPset.subseteq_top k i r v (atNode (nameOf i) ev) (f v) toks nt A c hik hr
    (hacc v) (hst v) hboot (hvd v) hcp rfl (fun S σ V hS hP hs _ => hA S σ V hS hP hs)
    $$ [Hinv Hidle Hts Hcin Hrdy] with ⟨Hw, Hsent⟩
  · iframe Hinv Hidle Hts Hcin Hrdy
  imodintro
  isplitr
  · ipureintro; exact ⟨hr, hfit⟩
  isplitl [Hsent]
  · simp only [antSC, antProto]
    have hn : uint.nat (W64 ((k + 1 : Nat) : Int)) = k + 1 := by word
    rw [hn, w64_succ]
    iexact Hsent
  iintro #Hok
  imod ant_ack ac k i hik hk r ev (f v) nt c $$ [Hinv Hw Hok] with ⟨Hidle, #Hnt, Hout⟩
  · iframe Hinv Hw Hok
  iapply Hk $$ %(r + 1) [Hidle Hrs] Hnt Hout
  iunfold antR
  iexists f v
  iframe Hidle Hrs

/-- **A report, registered on a synced state** (`ant_register_syncC`): as `ant_emitStep`, its premise `A`
read from raft's persistent facts at a lower bound `σ1` (`gprot.psLb`), stable from lower bounds. -/
theorem ant_emitStepS (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac)
    (hE' : ac.linkMask ⊆ ⊤ \ ↑antN) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (ev : Event) (f : NodeV → NodeV) (toks nt : List Tok) (A : PState → Prop) (c : CpIO) (σ1 : PState)
    (hacc : ∀ v, AccOkC ac.cfg i v (atNode (nameOf i) ev) (f v) toks nt A c.1)
    (hst : ∀ v, AStableT i v A) (hboot : ev.e ≠ go!"boot") (hvd : ∀ v, (f v).dur = v.dur)
    (hcp : CpOk (atNode (nameOf i) ev) c) (hA1 : A σ1)
    (r : Nat) (hfit : repFits (repOf (antSC ac k i) (r + 1) ev)) (Q : Nat → IProp GF) :
    antInv ac ∗ tokF ac.γ (.ready (nameOf i)) ∗ tokSet ac.γ toks ∗ cpTkO ac.γ c.1 ∗ gprot.Inv (GF := GF) ac.γg ∗ gprot.psLb ac.γg σ1 ∗
      (∀ r', antR ac i r' -∗ tokSet ac.γ nt -∗ cpOut ac.γ c ={⊤}=∗ Q r') ⊢
    emitStep (antSC ac k i) ev r Q := by
  iintro ⟨#Hinv, #Hrdy, #Hts, Hcin, #Hg, #Hlb, Hk⟩
  iunfold emitStep
  rw [show (antSC ac k i).R r = antR ac i r from rfl]
  iintro HR Hrc
  ihave ⟨%hr, ⟨%v, Hidle, Hrs⟩⟩ := antR_tick ac i r $$ [HR Hrc]
  · iframe HR Hrc
  imod ant_register_syncC ac hs hL ⊤ CoPset.subseteq_top hE' k i r v (atNode (nameOf i) ev) (f v) toks nt A c
    σ1 hik hr (hacc v) (hst v) hboot (hvd v) hcp rfl hA1 $$ [Hinv Hidle Hts Hcin Hg Hlb Hrdy] with ⟨Hw, Hsent⟩
  · iframe Hinv Hidle Hts Hcin Hg Hlb Hrdy
  imodintro
  isplitr
  · ipureintro; exact ⟨hr, hfit⟩
  isplitl [Hsent]
  · simp only [antSC, antProto]
    have hn : uint.nat (W64 ((k + 1 : Nat) : Int)) = k + 1 := by word
    rw [hn, w64_succ]
    iexact Hsent
  iintro #Hok
  imod ant_ack ac k i hik hk r ev (f v) nt c $$ [Hinv Hw Hok] with ⟨Hidle, #Hnt, Hout⟩
  · iframe Hinv Hw Hok
  iapply Hk $$ %(r + 1) [Hidle Hrs] Hnt Hout
  iunfold antR
  iexists f v
  iframe Hidle Hrs

end defs

/-! ## A report's fit, from its sizes

`repFits` asks the report's encoding to fit net/rpc's frame (`maxFrameN = 2^30`) and its event's weight
to fit a `uint64`. Both follow from a bound on the event's strings and entries (`evBoundN`): what each law
must show of its report (`repFits_of`). -/

section fits
open github_com.hashicorp.raft.examples.antithesis
  (ReportV encReport encEvent encReq encResp encScalar encCEntry fLog fInt fN32 fU32)
open github_com.hashicorp.raft.examples.hraftnet.rpctransport
  (fld fStr fU64 fBool fStruct strct tagged encStr encU64 encBool fld_le fU64_le fBool_le
    fStruct_len maxFrameN_eq)

/-- An entry's encoded size, bounded. -/
def entN (e : HraftCheck.Entry) : Nat := 40 + e.type.length + e.value.length

/-- A `[]Entry` field's encoded size, bounded. -/
def logN (l : List HraftCheck.Entry) : Nat := 9 + (l.map entN).sum

/-- **An event's encoded size, bounded**: its strings, its entries and its request's. -/
def evBoundN (ev : Event) : Nat :=
  1000 + ev.e.length + ev.node.length + ev.voteFor.length + ev.key.length + ev.value.str.length +
    ev.role.length + ev.kind.length + ev.peer.length + ev.src.length + logN ev.entries +
    logN ev.req.entries + entN ev.entry

theorem fStr_le' (s : List w8) : (fStr s).length ≤ 9 + s.length :=
  Nat.le_trans (fld_le _ _) (by simp only [encStr, List.length_append, u64Le_length]; omega)

theorem fInt_le (x : Int) : (fInt x).length ≤ 9 := fU64_le _

theorem fN32_le (n : Nat) : (fN32 n).length ≤ 9 :=
  Nat.le_trans (fld_le _ _) (by simp only [encU64, u64Le_length]; omega)

theorem encCEntry_le (e : HraftCheck.Entry) : (encCEntry e).length ≤ entN e := by
  have := fInt_le e.term
  have := fStr_le' e.type
  have := fStr_le' e.value
  simp only [encCEntry, entN, strct, List.flatten_cons, List.flatten_nil, List.length_cons,
    List.length_append, List.append_nil]
  omega

theorem flat_le (l : List HraftCheck.Entry) : ((l.map encCEntry).flatten).length ≤ (l.map entN).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have := encCEntry_le e
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons]
    omega

theorem fLog_le (l : List HraftCheck.Entry) : (fLog l).length ≤ logN l := by
  have := flat_le l
  refine Nat.le_trans (fld_le _ _) ?_
  simp only [logN, List.length_append, encU64, u64Le_length]
  omega

theorem len_le_logN (l : List HraftCheck.Entry) : l.length ≤ logN l := by
  have : l.length ≤ (l.map entN).sum := by
    induction l with
    | nil => simp
    | cons e l ih => simp only [List.length_cons, List.map_cons, List.sum_cons, entN]; omega
  unfold logN; omega

theorem encEvent_le (ev : Event) : (encEvent ev).length ≤ evBoundN ev := by
  have h1 := fLog_le ev.entries
  have h2 := fLog_le ev.req.entries
  have h3 := encCEntry_le ev.entry
  have := fN32_le ev.has; have := fN32_le ev.bad
  have := fStr_le' ev.e; have := fStr_le' ev.node; have := fStr_le' ev.voteFor; have := fStr_le' ev.key
  have := fStr_le' ev.role; have := fStr_le' ev.kind; have := fStr_le' ev.peer; have := fStr_le' ev.src
  have := fStr_le' ev.value.str; have := fBool_le ev.value.isStr; have := fInt_le ev.value.int
  have := fInt_le ev.term; have := fInt_le ev.voteTerm; have := fInt_le ev.lastIndex
  have := fInt_le ev.lastTerm; have := fInt_le ev.snapIndex; have := fInt_le ev.snapTerm
  have := fInt_le ev.firstIndex; have := fInt_le ev.first; have := fInt_le ev.frm; have := fInt_le ev.to
  have := fInt_le ev.commit; have := fInt_le ev.index
  have := fN32_le ev.req.has; have := fN32_le ev.req.bad; have := fInt_le ev.req.term
  have := fInt_le ev.req.lastLogIndex; have := fInt_le ev.req.lastLogTerm; have := fInt_le ev.req.prevLogIndex
  have := fInt_le ev.req.prevLogTerm; have := fInt_le ev.req.commit; have := fInt_le ev.req.index
  have := fInt_le ev.req.lastTerm
  have := fN32_le ev.resp.has; have := fN32_le ev.resp.bad; have := fBool_le ev.resp.granted
  have := fBool_le ev.resp.success; have := fInt_le ev.resp.term
  simp only [encEvent, encScalar, encReq, encResp, evBoundN, strct, fStruct_len, List.flatten_cons,
    List.flatten_nil, List.length_cons, List.length_append, List.append_nil]
  omega

/-- **A report fits** when its event (as sent: `atNode`) is within `evBoundN`'s budget. -/
theorem repFits_of (v : ReportV) (h : evBoundN v.ev + 1024 ≤ 2 ^ 30) : repFits v := by
  have he := encEvent_le v.ev
  have := fU64_le v.node; have := fU64_le v.gen; have := fU64_le v.seq
  have hw : v.ev.weight ≤ evBoundN v.ev := by
    have := len_le_logN v.ev.entries; have := len_le_logN v.ev.req.entries
    simp only [Event.weight, Event.size, evBoundN]; omega
  refine ⟨?_, by omega⟩
  rw [maxFrameN_eq]
  simp only [encReport, tagged, encStr, strct, fStruct_len, List.flatten_cons, List.flatten_nil,
    List.length_cons, List.length_append, List.length_nil, List.append_nil, u64Le_length]
  have ht : (go!"github.com/hashicorp/raft/examples/antithesis/tracer.Report" : List w8).length ≤ 100 := by decide
  omega

end fits

/-! ## The reports' sizes (helper rf)

Every name a report carries is a raft server's (`nameV j`, `nameOf i`: at most 64 bytes in the deployment, its
IDs being `sidOf` of the server numbers), every entry is a command whose data the clients' predicate bounds (at
most 1000 bytes, `antCp`), or a no-op, barrier or configuration (no value), and every batch has at most 64 entries
(`aeValid`, raft's `MaxAppendEntries`). So every event is within `evBoundN`'s budget (`repFits_of`). -/

section sizes

theorem typeNameV_len (t : Nat) : (typeNameV t).length ≤ 32 := by
  unfold typeNameV; (repeat' split) <;> simp

theorem nameV_len (j : Str) : (nameV j).length ≤ 4 + j.length := by
  unfold nameV; split
  · simp
  · have : (go!"raft" : List w8).length = 4 := by decide
    simp only [List.length_append]; omega

theorem nameOf_len (j : Str) : (HraftSim.nameOf j).length ≤ 4 + j.length := by
  unfold HraftSim.nameOf; split
  · simp
  · have : (go!"raft" : List w8).length = 4 := by decide
    simp only [List.length_append]; omega

/-- An entry's encoded size: at most 1072 bytes when a command's data has at most 1000. -/
theorem entN_entOf (e : github_com.hashicorp.raft.proto.Entry)
    (h : e.kind = github_com.hashicorp.raft.proto.kCommand → e.data.length ≤ 1000) : entN (HraftTrace.entOf e) ≤ 1072 := by
  have ht := typeNameV_len e.kind
  show 40 + (typeNameV e.kind).length + (if e.kind = 0 then e.data else []).length ≤ 1072
  split
  · rename_i hk
    have := h (by unfold github_com.hashicorp.raft.proto.kCommand; exact hk)
    omega
  · simp only [List.length_nil]; omega

theorem logN_entsOf (ents : List github_com.hashicorp.raft.proto.Entry)
    (h : ∀ e ∈ ents, e.kind = github_com.hashicorp.raft.proto.kCommand → e.data.length ≤ 1000) :
    logN (HraftTrace.entsOf ents) ≤ 9 + 1072 * ents.length := by
  unfold logN HraftTrace.entsOf
  have : ((ents.map HraftTrace.entOf).map entN).sum ≤ 1072 * ents.length := by
    induction ents with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := entN_entOf e (h e List.mem_cons_self)
      have h2 := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
      omega
  omega

/-- The budget of an `rpc.*` event of kind `kind` to `peer` with the request `rq` (no response strings). -/
theorem evBoundN_rpc (ev : Event) (hv : ev.voteFor = [] ∧ ev.key = [] ∧ ev.value.str = [] ∧ ev.role = [] ∧
      ev.src = [] ∧ ev.entries = [] ∧ ev.entry = {}) (he : ev.e.length ≤ 16) :
    evBoundN ev ≤ 1065 + ev.kind.length + ev.peer.length + logN ev.req.entries + ev.node.length := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv
  simp only [evBoundN, h1, h2, h3, h4, h5, h6, h7, List.length_nil, logN, entN, List.map_nil, List.sum_nil]
  omega

end sizes

section sizedefs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The deployment's sizes** (helper rf), what the reports' fit needs: raft's servers' and the collector's
nodes' IDs have at most 64 bytes, and the clients' predicate on commands (`GNames.cp`) bounds their data by 1000
bytes. The deployment has them (`antSizes_of`: IDs `sidOf` of the server numbers, at most 21 bytes; `antCp`). -/
def AntSizes (ac : AntCtx GF) : Prop :=
  (∀ j ∈ ac.γg.srvs, j.length ≤ 64) ∧ (∀ j ∈ ac.ids, j.length ≤ 64) ∧ ∀ d, ac.γg.cp d → d.length ≤ 1000

theorem antSizes_of (ac : AntCtx GF) (n : Nat)
    (hs : ac.γg.srvs = github_com.hashicorp.raft.examples.hraftnet.sidsUpTo n) (hids : ac.ids = ac.γg.srvs)
    (hcp : ac.γg.cp = antCp) : AntSizes ac := by
  have hl : ∀ j ∈ github_com.hashicorp.raft.examples.hraftnet.sidsUpTo n, j.length ≤ 64 := by
    intro j hj
    unfold github_com.hashicorp.raft.examples.hraftnet.sidsUpTo at hj
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hj
    have := github_com.hashicorp.raft.examples.hraftnet.sidOf_length_le (W64 ((k + 1 : Nat) : Int))
    omega
  refine ⟨fun j hj => hl j (hs ▸ hj), fun j hj => hl j (hs ▸ hids ▸ hj), fun d hd => ?_⟩
  rw [hcp] at hd; exact hd

/-- **A report fits** when its event is within `evBoundN`'s budget with the sink's name (`atNode`'s). -/
theorem repFits_name (sc : SinkCtx GF) (r : Nat) (ev : Event) (hn : ev.node = [])
    (h : evBoundN ev + sc.name.length + 1024 ≤ 2 ^ 30) : repFits (repOf sc r ev) := by
  apply repFits_of
  have : evBoundN (HraftSim.atNode sc.name ev) = evBoundN ev + sc.name.length := by
    simp only [evBoundN, HraftSim.atNode, hn, List.length_nil]; omega
  show evBoundN (HraftSim.atNode sc.name ev) + 1024 ≤ 2 ^ 30
  omega


/-- **A role report fits** (a role name of at most 32 bytes). -/
theorem repFits_role (sc : SinkCtx GF) (r : Nat) (role : Str) (hn : sc.name.length ≤ 68)
    (hr : role.length ≤ 32) : repFits (repOf sc r (evRoleV role)) := by
  apply repFits_name sc r _ rfl
  have he : (go!"role" : List w8).length ≤ 16 := by decide
  simp only [evBoundN, evRoleV, List.length_nil, logN, entN, List.map_nil, List.sum_nil]
  omega

theorem aeKindV_len (rq : github_com.hashicorp.raft.AppendEntriesRequest) : (aeKindV rq).length ≤ 16 := by
  unfold aeKindV; split <;> decide

end sizedefs



section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]


theorem aeKindV_ne (rq : github_com.hashicorp.raft.AppendEntriesRequest) : aeKindV rq ≠ go!"snapshot" := by
  unfold aeKindV; split <;> decide

/-- A report's step whose fit is shown under an update (`emitStep` is a wand to an update). -/
theorem emitStep_pre (sc : SinkCtx GF) (ev : Event) (r : Nat) (Q : Nat → IProp GF) (P : Prop) :
    (|={⊤}=> ⌜P⌝) ∗ (⌜P⌝ -∗ emitStep sc ev r Q) ⊢ emitStep sc ev r Q := by
  iintro ⟨Hp, Hk⟩
  iunfold emitStep
  iintro HR Hrc
  imod Hp with %hp
  ihave Hs := Hk $$ %hp
  iunfold emitStep at Hs
  iapply Hs $$ HR Hrc

/-- **A server's name fits**: `j` is one of raft's servers (`isSrv`), so its ID has at most 64 bytes. -/
theorem isSrv_len (ac : AntCtx GF) (hsz : AntSizes ac) (j : SID) :
    gprot.Inv (GF := GF) ac.γg ∗ gprot.isSrv ac.γg j ⊢ |={⊤}=> ⌜j.length ≤ 64⌝ := by
  iintro ⟨#Hg, #Hv⟩
  imod gprot.isSrv_mem ac.γg ⊤ CoPset.subseteq_top j $$ [Hg Hv] with %h
  · iframe Hg Hv
  imodintro; ipureintro; exact hsz.1 j h

/-- **A valid request's entries fit**: at most 64 (`aeValid_len`), each a command of at most 1000 bytes or no
value (`llogIdx_list_cp` and the deployment's predicate). -/
theorem aeReq_len (ac : AntCtx GF) (hsz : AntSizes ac) (rq : github_com.hashicorp.raft.AppendEntriesRequest)
    (snd : SID) (T prev pt : Nat) (ents : RLog) (lci : Nat) (ss : Snap) :
    gprot.Inv (GF := GF) ac.γg ∗ github_com.hashicorp.raft.aeReq ac.γg rq snd T prev pt ents lci ss ⊢
      |={⊤}=> ⌜logN (HraftTrace.entsOf ents) ≤ 9 + 1072 * 64⌝ := by
  iintro ⟨#Hg, #Hrq⟩
  iunfold github_com.hashicorp.raft.aeReq at Hrq
  icases Hrq with ⟨-, -, -, -, #Hv, -⟩
  ihave %hl := gprot.aeValid_len ac.γg T prev pt ents lci $$ Hv
  ihave #He := gprot.aeValid_ents ac.γg T prev pt ents lci $$ Hv
  imod gprot.llogIdx_list_cp ac.γg ⊤ CoPset.subseteq_top T ents (fun j => prev + 1 + j) $$ [Hg He] with %hc
  · iframe Hg He
  imodintro; ipureintro
  have := logN_entsOf ents (fun e he hk => hsz.2.2 _ (hc e he hk))
  omega

/-- The sink of node `i`'s name fits. -/
theorem antSC_name (ac : AntCtx GF) (hsz : AntSizes ac) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) :
    (antSC ac k i).name.length ≤ 68 := by
  have := nameOf_len i
  have := hsz.2.1 i (List.mem_of_getElem? hik)
  show (HraftSim.nameOf i).length ≤ 68
  omega

/-- **An `rpc.fail` report fits** (to a peer of at most 68 bytes' name, with a request of at most 64 entries of at
most 1072 bytes). -/
theorem repFits_fail (sc : SinkCtx GF) (r : Nat) (kind peer : Str) (rq : Req) (hn : sc.name.length ≤ 68)
    (hk : kind.length ≤ 16) (hp : peer.length ≤ 68) (hq : logN rq.entries ≤ 9 + 1072 * 64) :
    repFits (repOf sc r (evFailV kind peer rq)) := by
  apply repFits_name sc r _ rfl
  have he : (go!"rpc.fail" : List w8).length ≤ 16 := by decide
  have := evBoundN_rpc (evFailV kind peer rq) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ he
  rw [show (evFailV kind peer rq).kind = kind from rfl, show (evFailV kind peer rq).peer = peer from rfl,
    show (evFailV kind peer rq).req = rq from rfl, show (evFailV kind peer rq).node = [] from rfl] at this
  simp only [List.length_nil] at this
  omega

/-- **An `rpc.fail` report** (`sim_noStep.law`: the checker takes it without a step), over its fit. -/
theorem ant_failStep (ac : AntCtx GF) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (kind peer : Str) (rq : Req) (hks : kind ≠ go!"snapshot") (r : Nat)
    (hfit : repFits (repOf (antSC ac k i) (r + 1) (evFailV kind peer rq))) :
    antInv ac ∗ tokF ac.γ (.ready (nameOf i)) ⊢
      emitStep (antSC ac k i) (evFailV kind peer rq) r (fun r' => (antSC ac k i).R r') := by
  iintro #⟨Hinv, Hrdy⟩
  rw [show (fun r' => (antSC ac k i).R r') = (fun r' => antR ac i r') from rfl]
  have hE : (evFailV kind peer rq).has &&& fE ≠ 0 := by
    show (fE ||| fKind ||| fPeer ||| fReq) &&& fE ≠ 0; decide
  have hK : (evFailV kind peer rq).has &&& fKind ≠ 0 := by
    show (fE ||| fKind ||| fPeer ||| fReq) &&& fKind ≠ 0; decide
  have he : (atNode (nameOf i) (evFailV kind peer rq)).e = go!"rpc.fail" := rfl
  iapply ant_emitStep ac k i hik hk (evFailV kind peer rq) id [] [] (fun _ => True) cpNone
    (fun v => (accOk_fail simLaws.noStep ac.cfg i v (evFailV kind peer rq) rfl hE rfl hK).c _)
    (fun v => aStable_true i v) (by show go!"rpc.fail" ≠ go!"boot"; decide) (fun _ => rfl)
    (cpOk_none hks (by rw [he]; decide) (by rw [he]; decide)) (fun _ _ _ _ _ _ => trivial) r hfit
  iframe Hinv Hrdy
  isplitr
  · iapply tokSet_nil
  isplitr
  · simp only [cpNone, cpTkO]; itrivial
  iintro %r' HR - -
  imodintro
  iexact HR

/-- **The four `rpc.fail` laws** (`aeLaw`, `rvLaw`, `pvLaw`, `tnLaw`'s third parts) of a tracer whose sink
is the deployment's (`antSC`): each report fits (helper rf: the peer is a server, `isSrv`, from raft's transport
contract; an append's entries are at most 64, each within the clients' predicate, `aeReq_len`), from the
deployment's sizes (`AntSizes`). -/
theorem ant_failLaws (ac : AntCtx GF) (tc : TracerCtx GF) (k : Nat) (i : SID) (hsc : tc.sc = antSC ac k i)
    (hγ : tc.γ = ac.γg) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64) (hsz : AntSizes ac) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ⊢
      (□ ∀ (j : SID) (rq : github_com.hashicorp.raft.AppendEntriesRequest) (snd : SID)
          (T prev pt : Nat) (ents : RLog) (lci : Nat) (ss : Snap) (r : Nat),
        gprot.isSrv tc.γ j -∗ github_com.hashicorp.raft.aeReq tc.γ rq snd T prev pt ents lci ss -∗
        emitStep tc.sc (evFailV (aeKindV rq) (nameV j) (aeReqV rq ents)) r (fun r' => tc.sc.R r')) ∗
      (□ ∀ (j : SID) (rq : github_com.hashicorp.raft.RequestVoteRequest) (r : Nat),
        gprot.isSrv tc.γ j -∗
        emitStep tc.sc (evFailV go!"vote" (nameV j) (rvReqV rq)) r (fun r' => tc.sc.R r')) ∗
      (□ ∀ (j : SID) (rq : github_com.hashicorp.raft.RequestPreVoteRequest) (r : Nat),
        gprot.isSrv tc.γ j -∗
        emitStep tc.sc (evFailV go!"prevote" (nameV j) (pvReqV rq)) r (fun r' => tc.sc.R r')) ∗
      (□ ∀ (j : SID) (r : Nat),
        gprot.isSrv tc.γ j -∗
        emitStep tc.sc (evFailV go!"timeoutnow" (nameV j) {}) r (fun r' => tc.sc.R r')) := by
  rw [hsc, hγ]
  iintro ⟨#Hinv, #Hg, #Hrdy⟩
  have hn := antSC_name ac hsz k i hik
  have hpv : ∀ j : SID, j.length ≤ 64 → (nameV j).length ≤ 68 := fun j h => by have := nameV_len j; omega
  have hq0 : logN ([] : List HraftCheck.Entry) ≤ 9 + 1072 * 64 := by simp [logN]
  isplitr
  · iintro !> %j %rq %snd %T %prev %pt %ents %lci %ss %r #Hvj #Hrq
    iapply emitStep_pre _ _ _ _ (j.length ≤ 64 ∧ logN (HraftTrace.entsOf ents) ≤ 9 + 1072 * 64)
    isplitl
    · imod isSrv_len ac hsz j $$ [Hg Hvj] with %h1
      · iframe Hg Hvj
      imod aeReq_len ac hsz rq snd T prev pt ents lci ss $$ [Hg Hrq] with %h2
      · iframe Hg Hrq
      imodintro; ipureintro; exact ⟨h1, h2⟩
    iintro %h12
    obtain ⟨h1, h2⟩ := h12
    iapply ant_failStep ac k i hik hk _ _ _ (aeKindV_ne rq) r
      (repFits_fail _ _ _ _ _ hn (aeKindV_len rq) (hpv j h1) h2)
    iframe Hinv Hrdy
  isplitr
  · iintro !> %j %rq %r #Hvj
    iapply emitStep_pre _ _ _ _ (j.length ≤ 64)
    isplitl
    · iapply isSrv_len ac hsz j; iframe Hg Hvj
    iintro %h1
    iapply ant_failStep ac k i hik hk _ _ _ (by decide) r
      (repFits_fail _ _ _ _ _ hn (by decide) (hpv j h1) hq0)
    iframe Hinv Hrdy
  isplitr
  · iintro !> %j %rq %r #Hvj
    iapply emitStep_pre _ _ _ _ (j.length ≤ 64)
    isplitl
    · iapply isSrv_len ac hsz j; iframe Hg Hvj
    iintro %h1
    iapply ant_failStep ac k i hik hk _ _ _ (by decide) r
      (repFits_fail _ _ _ _ _ hn (by decide) (hpv j h1) hq0)
    iframe Hinv Hrdy
  · iintro !> %j %r #Hvj
    iapply emitStep_pre _ _ _ _ (j.length ≤ 64)
    isplitl
    · iapply isSrv_len ac hsz j; iframe Hg Hvj
    iintro %h1
    iapply ant_failStep ac k i hik hk _ _ _ (by decide) r
      (repFits_fail _ _ _ _ _ hn (by decide) (hpv j h1) hq0)
    iframe Hinv Hrdy


/-- (helper rf) **A log store write's batch fits**: the entries raft's window for a `StoreLogs` stores are at most
65 (a leader's batch, `winPure`; a follower's at most 64, `aeValid`; a configuration entry alone), and each command
among them satisfies the clients' predicate (a leader's from its operation token, `opTok`; a follower's from the
leader log, `llogIdx_cp`). The window is given back. -/
theorem logWin_store_fit (γ : gprot.GNames) (rc : github_com.hashicorp.raft.RCtx GF) (i : SID) (first : Nat)
    (es : RLog) :
    gprot.Inv (GF := GF) γ ∗ github_com.hashicorp.raft.logWin γ rc i (.store first es) ⊢
      |={⊤}=> github_com.hashicorp.raft.logWin γ rc i (.store first es) ∗
        ⌜es.length ≤ 65 ∧ ∀ e ∈ es, e.kind = github_com.hashicorp.raft.proto.kCommand → γ.cp e.data⌝ := by
  iintro ⟨#Hg, Hw⟩
  iunfold github_com.hashicorp.raft.logWin at Hw
  icases Hw with (⟨%s, %p, %hp, Hd, Hr⟩ | ⟨%mn, %mx, %h, -⟩)
  rotate_left
  · cases h
  cases p with
  | app es' =>
    simp only [github_com.hashicorp.raft.pendLogOk, github_com.hashicorp.raft.LogOp.store.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    iunfold github_com.hashicorp.raft.winRes at Hr
    icases Hr with ⟨Hpw, Hv, ⟨%D, %g, Hst, %hw⟩, Hh, Hr⟩
    iunfold github_com.hashicorp.raft.pendHyps at Hh
    icases Hh with ⟨Hl, Hrc, Hops⟩
    ihave ⟨Hops, %hc⟩ := gprot.opToks_cp γ _ $$ Hops
    imodintro
    isplitl
    · iunfold github_com.hashicorp.raft.logWin
      ileft
      iexists s, .app es
      iframe Hd
      isplitr; · ipureintro; simp [github_com.hashicorp.raft.pendLogOk]
      iunfold github_com.hashicorp.raft.winRes
      iframe Hpw Hv Hr
      isplitl [Hst]
      · iexists D, g; iframe Hst; ipureintro; exact hw
      simp only [github_com.hashicorp.raft.pendHyps]
      iframe Hl Hrc Hops
    · ipureintro
      refine ⟨hw.2, fun e he hk => hc e (List.mem_filter.mpr ⟨he, by simp [hk]⟩)⟩
  | cfg e k pp =>
    simp only [github_com.hashicorp.raft.pendLogOk, github_com.hashicorp.raft.LogOp.store.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    iunfold github_com.hashicorp.raft.winRes at Hr
    icases Hr with ⟨Hpw, Hv, HD, Hh, Ha, %hpre, Hr⟩
    imodintro
    isplitl
    · iunfold github_com.hashicorp.raft.logWin
      ileft
      iexists s, .cfg e k pp
      iframe Hd
      isplitr; · ipureintro; simp [github_com.hashicorp.raft.pendLogOk]
      iunfold github_com.hashicorp.raft.winRes
      iframe
      ipureintro; exact hpre
    · ipureintro
      refine ⟨by simp, fun e' he' hk => ?_⟩
      simp only [List.mem_singleton] at he'
      subst he'
      have := hpre.2.1
      rw [hk] at this
      exact absurd this (by decide)
  | fstore prev pt ents lci j lc snd =>
    simp only [github_com.hashicorp.raft.pendLogOk, github_com.hashicorp.raft.LogOp.store.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    iunfold github_com.hashicorp.raft.winRes at Hr
    icases Hr with ⟨Hpw, Hv, HD, Hh, Hr⟩
    iunfold github_com.hashicorp.raft.pendHyps at Hh
    ihave #Hv' : gprot.aeValid γ s.term prev pt ents lci $$ [Hh]
    · iexact Hh
    ihave %hl := gprot.aeValid_len γ s.term prev pt ents lci $$ Hv'
    ihave #He := gprot.aeValid_ents γ s.term prev pt ents lci $$ Hv'
    imod gprot.llogIdx_list_cp γ ⊤ CoPset.subseteq_top s.term ents (fun j => prev + 1 + j) $$ [Hg He] with %hc
    · iframe Hg He
    imodintro
    isplitl
    · iunfold github_com.hashicorp.raft.logWin
      ileft
      iexists s, .fstore prev pt ents lci j lc snd
      iframe Hd
      isplitr; · ipureintro; simp [github_com.hashicorp.raft.pendLogOk]
      iunfold github_com.hashicorp.raft.winRes
      iframe
      simp only [github_com.hashicorp.raft.pendHyps]
      iexact Hv'
    · ipureintro
      refine ⟨by simp only [List.length_drop]; omega, fun e he hk => hc e (List.mem_of_mem_drop he) hk⟩
  | trunc => simp [github_com.hashicorp.raft.pendLogOk] at hp
  | discard => simp [github_com.hashicorp.raft.pendLogOk] at hp
  | vote => simp [github_com.hashicorp.raft.pendLogOk] at hp
  | term => simp [github_com.hashicorp.raft.pendLogOk] at hp

end laws

end HraftAnt
end EtcdGrove
end Perennial
