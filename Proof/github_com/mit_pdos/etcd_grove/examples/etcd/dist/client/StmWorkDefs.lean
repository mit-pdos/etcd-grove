/- Lean-first (no Rocq counterpart).

# The stm workload's invariant, updates and share (#102 item 13, 2026-12-24)

The workload owns the prefix `st/` of the cluster's KV (`kvPfxH`; its half of the prefix's key-values is in the
workload's invariant `stmInv`, at `kvClientN.@"st"`). The invariant, at the prefix's key-values `v`:

- `StmOk v`: they are the accounts, whose balances total 400 (`StmModel.lean`);
- `stmPuts v`, the puts the accounts have taken, is backed by as many time receipts (`⧗ n`, `stmPuts v ≤ n`): a
  transfer leaves two in the invariant when etcd commits it, so the versions the audit adds up do not wrap;
- the ledger: one token per put (`stmToks`, the tokens numbered below `stmPuts v`), which the update of a committed
  transfer gives to its caller, and the puts so far as a lower bound (`monoNatLbOwn`).

A transfer that returned success leaves its tokens in the counters' mutex (`stmCountInv`: `cnt.puts` is the number of
tokens there), with the puts etcd had when it did: what `stmAudit` reads there, `acked`, is a lower bound of the puts of
every state read later. A transfer that returned an error may have been committed: its tokens are lost, nothing else.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVPfxHist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.StmModel
public import Proof.go_etcd_io.etcd.client.v3.KeyOps
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.go_etcd_io.etcd.client.v3.InvOp
public import Perennial.Ghost.All
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist concurrency
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The tokens numbered `ks`, one per put (exclusive). -/
def stmToks (γt : GName) : List Nat → IProp GF
  | [] => iprop(emp)
  | k :: ks => iprop((k ↪[γt] ()) ∗ stmToks γt ks)

instance stmToks_timeless (γt : GName) (ks : List Nat) : Timeless (stmToks (GF := GF) γt ks) := by
  induction ks with
  | nil => unfold stmToks; infer_instance
  | cons k ks ih => unfold stmToks; infer_instance

theorem stmToks_append (γt : GName) (ks1 ks2 : List Nat) :
    stmToks (GF := GF) γt ks1 ∗ stmToks γt ks2 ⊢ stmToks γt (ks1 ++ ks2) := by
  induction ks1 with
  | nil =>
    simp only [List.nil_append]
    iintro ⟨-, H⟩
    iexact H
  | cons k ks ih =>
    simp only [List.cons_append]
    iintro ⟨H1, H2⟩
    iunfold stmToks at H1
    icases H1 with ⟨Hk, H1⟩
    iunfold stmToks
    iframe Hk
    iapply ih
    iframe H1 H2

theorem stmToks_not_mem (γt : GName) (k : Nat) (ks : List Nat) :
    (k ↪[γt] ()) ∗ stmToks (GF := GF) γt ks ⊢ ⌜k ∉ ks⌝ := by
  induction ks with
  | nil => iintro -; ipureintro; simp
  | cons a ks ih =>
    iintro ⟨Hk, H⟩
    iunfold stmToks at H
    icases H with ⟨Ha, H⟩
    ihave %Hne := ghostMapElem_ne γt k a _ () () $$ Hk Ha
    ihave %Hn := ih $$ [Hk H]
    · iframe Hk H
    ipureintro
    simp [Hne, Hn]

theorem stmToks_nodup (γt : GName) (ks : List Nat) : stmToks (GF := GF) γt ks ⊢ ⌜ks.Nodup⌝ := by
  induction ks with
  | nil => iintro -; ipureintro; simp
  | cons a ks ih =>
    iintro H
    iunfold stmToks at H
    icases H with ⟨Ha, H⟩
    ihave %Hn := ih $$ H
    ihave %Hm := stmToks_not_mem γt a ks $$ [Ha H]
    · iframe Ha H
    ipureintro
    exact List.nodup_cons.2 ⟨Hm, Hn⟩

/-- **The ledger at `N` puts**: the tokens given out are numbered below `N`, and `N` is a lower bound for good. -/
def stmLedger (γm γt : GName) (N : Nat) : IProp GF :=
  iprop(monoNatAuthOwn γm 1 N ∗ ∃ m : GMap Nat Unit, ghostMapAuth γt 1 m ∗ ⌜∀ k u, m.lookup k = some u → k < N⌝)

instance stmLedger_timeless (γm γt : GName) (N : Nat) : Timeless (stmLedger (GF := GF) γm γt N) := by
  unfold stmLedger; infer_instance

/-- Tokens are no more than the puts. -/
theorem stmLedger_le (γm γt : GName) (N : Nat) (ks : List Nat) :
    stmLedger (GF := GF) γm γt N ∗ stmToks γt ks ⊢ ⌜ks.length ≤ N⌝ := by
  iintro ⟨HL, H⟩
  iunfold stmLedger at HL
  icases HL with ⟨-, %m, Hm, %hm⟩
  ihave %Hnd := stmToks_nodup γt ks $$ H
  ihave %Hlt : ⌜∀ k ∈ ks, k < N⌝ $$ [Hm H]
  · clear Hnd
    iinduction ks with
    | nil => ipureintro; simp
    | cons a ks IH =>
      iunfold stmToks at H
      icases H with ⟨Ha, H⟩
      ihave %Hl := ghost_map_lookup $$ Hm Ha
      ihave %Hr := IH $$ H Hm
      ipureintro
      intro k hk
      rcases List.mem_cons.1 hk with rfl | hk
      · exact hm _ _ Hl
      · exact Hr k hk
  ipureintro
  have := List.Nodup.length_le_of_subset Hnd (l₂ := List.range N) (fun k hk => List.mem_range.2 (Hlt k hk))
  simpa using this

/-- One more put, and its token. -/
theorem stmLedger_put (γm γt : GName) (N : Nat) :
    stmLedger (GF := GF) γm γt N ⊢ |==> (stmLedger γm γt (N + 1) ∗ N ↪[γt] ()) := by
  iintro HL
  iunfold stmLedger at HL
  icases HL with ⟨Ha, %m, Hm, %hm⟩
  have hf : m.lookup N = none := by
    cases h : m.lookup N with
    | none => rfl
    | some u => exact absurd (hm N u h) (Nat.lt_irrefl _)
  imod ghost_map_insert N () hf $$ Hm with ⟨Hm, Hk⟩
  imod mono_nat_own_update (N + 1) (Nat.le_succ N) $$ Ha with ⟨Ha, -⟩
  imodintro
  iframe Hk
  iunfold stmLedger
  iframe Ha
  iexists _
  iframe Hm
  ipureintro
  intro k u h
  by_cases hk : k = N
  · omega
  · have h' : m.lookup k = some u := by
      rw [← h]; exact (GMap.lookup_insert_ne _ _ (Ne.symm hk)).symm
    exact Nat.lt_succ_of_lt (hm k u h')

/-- `d` more puts, and their tokens. -/
theorem stmLedger_puts (γm γt : GName) (N d : Nat) :
    stmLedger (GF := GF) γm γt N ⊢ |==> (stmLedger γm γt (N + d) ∗ ∃ ks, stmToks γt ks ∗ ⌜ks.length = d⌝) := by
  induction d with
  | zero =>
    iintro H
    imodintro
    iframe H
    iexists []
    iunfold stmToks
    isplitl []
    · iempintro
    ipureintro; rfl
  | succ d ih =>
    iintro H
    imod ih $$ H with ⟨H, %ks, Hks, %hl⟩
    imod stmLedger_put γm γt (N + d) $$ H with ⟨H, Hk⟩
    imodintro
    iframe H
    iexists (N + d) :: ks
    iunfold stmToks
    iframe Hk Hks
    ipureintro
    simp [hl]

/-- **What the workload's invariant says of the prefix's key-values `v`** (see the file header). -/
def stmW (γm γt : GName) (v : List EtcdKv) : IProp GF :=
  iprop(⌜StmOk v⌝ ∗ (∃ n : Nat, ⧗ n ∗ ⌜stmPuts v ≤ n⌝) ∗ stmLedger γm γt (stmPuts v))

instance stmW_timeless (γm γt : GName) (v : List EtcdKv) : Timeless (stmW (GF := GF) γm γt v) := by
  unfold stmW; infer_instance

/-- **The workload's invariant**: the owner's half of its prefix's key-values. -/
def stmInv (γ γm γt : GName) : IProp GF :=
  inv (client.kvClientN .@ "st") iprop(∃ v : List EtcdKv, ghostVar γ (1 : Qp).half v ∗ stmW γm γt v)

instance stmInv_persistent (γ γm γt : GName) : Persistent (stmInv (GF := GF) γ γm γt) := by
  unfold stmInv; infer_instance

theorem stmN_mask : (↑(client.kvClientN .@ "st") : CoPset) ⊆ ((⊤ \ ↑srvRaftN) \ ↑kvN) \ ↑kvShareN := by
  intro p hp
  rw [Std.LawfulSet.mem_diff]
  exact ⟨client.kvClientN_mask p (nclose_subseteq client.kvClientN "st" p hp),
    fun h => ndot_ne_disjoint client.kvClientN (by decide : ("st" : String) ≠ "share") p ⟨hp, h⟩⟩

/-- **What the audit reads**: the accounts, which have taken at least the `a` puts recorded before. -/
def StmSeen (a : Nat) (σ : KVState) : Prop :=
  StmOk (pfxView stmPfx σ) ∧ a ≤ stmPuts (pfxView stmPfx σ) ∧ stmPuts (pfxView stmPfx σ) < 2 ^ 56

/-- The audit's read update. -/
theorem stmReadAu (γk : KVNames) (γ γm γt γh : GName) (σ₀ : KVState) (a : Nat) (hrb : receiptBound GF ≤ 2 ^ 56) :
    kvPfxH (GF := GF) γk stmPfx γ (fun _ => True) γh σ₀ ∗ stmInv γ γm γt ∗ monoNatLbOwn γm a ⊢ |==>
      kvReadAu γk (fun σ => iprop(⌜StmSeen a σ⌝)) := by
  iintro ⟨#Hp, #Hi, #Ha⟩
  imod (monoListLbOwn_nil (GF := GF) (A := List mvcc.Change) γh) with #Hl0
  imodintro
  iunfold stmInv at Hi
  iapply (kvPfx_readAuH γk stmPfx γ (fun _ => True) γh σ₀ "st" (by decide) (stmW γm γt) [] _)
  isplitr
  · iexact Hp
  isplitr
  · iexact Hi
  isplitr
  · iexact Hl0
  iintro !> %σ - - HW
  iunfold stmW at HW
  icases HW with ⟨%Hok, ⟨%n, Hn, %hn⟩, HL⟩
  ihave %Hlt := receipt_lt (GF := GF) n $$ Hn
  iunfold stmLedger at HL
  icases HL with ⟨Hau, Hm⟩
  ihave %Hle := monoNatLbOwn_valid γm 1 (stmPuts (pfxView stmPfx σ)) a $$ Hau Ha
  imodintro
  isplitl
  · iunfold stmW
    isplitr
    · ipureintro; exact Hok
    isplitl [Hn]
    · iexists n; iframe Hn; ipureintro; exact hn
    iunfold stmLedger
    iframe Hau Hm
  imodintro
  ipureintro
  exact ⟨Hok, Hle.2, by omega⟩

end ghost

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The STM's view of the workload's prefix**: its owner's half, at the current key-values. -/
def stmView (γ : GName) : EtcdView GF where
  X := List EtcdKv
  own v := ghostVar γ (1 : Qp).half v
  shows v s := v = s
  mask := ((⊤ \ ↑srvRaftN) \ ↑kvN) \ ↑kvShareN

/-- **A transfer's update** (`NewSTM`'s): it takes two receipts and gives a token for each put. -/
theorem stmXferUpdate [EM : EtcdModel GF] (hlaw : StmXferLaw) (γ γm γt : GName) (i j : Nat) (lvl lo : w64)
    (hrb : receiptBound GF ≤ 2 ^ 56) (hl : lvl ≠ isoRC) :
    stmInv (Gg := hG.goose_globalGS) γ γm γt ⊢
      stmUpdate (stmView γ) stmPfx lvl lo (StmXfer i j) (⧗ 2)
        (fun _ _ _ _ => iprop(∃ ks, stmToks (Gg := hG.goose_globalGS) γt ks ∗ ⌜ks.length = stmXferPuts i j⌝)) := by
  iintro #Hinv
  iunfold stmInv at Hinv
  iunfold stmUpdate
  iintro !> %st %Hx
  iunfold etcdUpdate
  iintro !> Hr
  simp only [stmView]
  have Hm := stmN_mask
  iinv Hinv with >Hw Hclose
  icases Hw with ⟨%v, Hhalf, HW⟩
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists v
  iframe Hhalf
  isplit
  · iintro Hhalf
    imod Hmask with -
    imod Hclose $$ [Hhalf HW] with -
    · inext; iexists v; iframe Hhalf HW
    imodintro
    iexact Hr
  · iintro %R %s %s' %v' %Hs Hstep Hhalf
    obtain ⟨rfl, rfl⟩ := Hs
    iunfold stmStep at Hstep
    icases Hstep with ⟨%ops, %Hc, -⟩
    imod Hmask with -
    iunfold stmW at HW
    icases HW with ⟨%Hok, ⟨%n, Hn, %hn⟩, HL⟩
    ihave Hn := (receipt_add (GF := GF) n 2).2 $$ [Hn Hr]
    · iframe Hn Hr
    ihave %Hlt := receipt_lt (GF := GF) (n + 2) $$ Hn
    obtain ⟨Hok', hp⟩ := hlaw i j lvl lo R st v v' ops hl Hx Hc Hok (by omega)
    imod stmLedger_puts γm γt (stmPuts v) (stmXferPuts i j) $$ HL with ⟨HL, Hks⟩
    imod Hclose $$ [Hhalf Hn HL] with -
    · inext; iexists v'; iframe Hhalf
      iunfold stmW
      isplitr
      · ipureintro; exact Hok'
      isplitl [Hn]
      · iexists n + 2
        iframe Hn
        ipureintro
        have : stmXferPuts i j ≤ 2 := by unfold stmXferPuts; split <;> decide
        omega
      · rw [hp]; iexact HL
    imodintro
    iexact Hks

/-- **A transfer's tokens are recorded**: no more than the puts, for good. -/
theorem stmToks_record (γ γm γt : GName) (ks : List Nat) :
    stmInv (Gg := hG.goose_globalGS) γ γm γt ∗ stmToks (Gg := hG.goose_globalGS) γt ks ⊢ |={⊤}=>
      (stmToks (Gg := hG.goose_globalGS) γt ks ∗ monoNatLbOwn γm ks.length) := by
  iintro ⟨#Hinv, H⟩
  iunfold stmInv at Hinv
  iinv Hinv with >Hw Hclose
  icases Hw with ⟨%v, Hhalf, HW⟩
  iunfold stmW at HW
  icases HW with ⟨%Hok, Hn, HL⟩
  ihave %Hle := stmLedger_le γm γt (stmPuts v) ks $$ [HL H]
  · iframe HL H
  iunfold stmLedger at HL
  icases HL with ⟨Ha, Hm⟩
  ihave #Hlb := monoNatLbOwn_get γm 1 (stmPuts v) $$ Ha
  ihave #Hlb' := monoNatLbOwn_le ks.length Hle $$ Hlb
  imod Hclose $$ [Hhalf Hn Ha Hm] with -
  · inext; iexists v; iframe Hhalf
    iunfold stmW
    iframe Hn
    isplitr
    · ipureintro; exact Hok
    iunfold stmLedger
    iframe Ha Hm
  imodintro
  iframe H Hlb'

/-- **The workload's invariant, allocated** from the owner's half of the empty prefix. -/
theorem stmInv_alloc (γ : GName) (E : CoPset) :
    ghostVar (GF := GF) γ (1 : Qp).half ([] : List EtcdKv) ={E}=∗
      ∃ γm γt, stmInv (Gg := hG.goose_globalGS) γ γm γt ∗ monoNatLbOwn γm 0 := by
  iintro Hh
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γm, Ha, #Hlb⟩
  imod ghost_map_alloc_strong_empty (GF := GF) (K := Nat) (V := Unit) (fun _ => True) PredInfinite.true
    with ⟨%γt, -, Hm⟩
  imod receipt_zero (GF := GF) with Hr
  imod (inv_alloc (client.kvClientN .@ "st") E
      iprop(∃ v : List EtcdKv, ghostVar (GF := GF) γ (1 : Qp).half v ∗
        stmW (Gg := hG.goose_globalGS) γm γt v)) $$ [Hh Ha Hm Hr] with #Hinv
  · inext; iexists []; iframe Hh
    iunfold stmW
    isplitr
    · ipureintro; exact stmOk_nil
    isplitl [Hr]
    · iexists 0; iframe Hr; ipureintro; exact Nat.le_refl _
    rw [show stmPuts [] = 0 from rfl]
    iunfold stmLedger
    iframe Ha
    iexists ∅
    iframe Hm
    ipureintro
    intro k u h; cases h
  imodintro
  iexists γm, γt
  iframe Hlb
  iunfold stmInv
  iexact Hinv

end alloc

/-! ## The counters -/

section counts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **What `cnt.mu` protects**: `puts` counts the tokens of the transfers that returned success, of puts etcd has taken;
`runs` and `audits` are any numbers (the result's note). -/
def stmCountInv (γm γt : GName) (cnt : Loc) : IProp GF :=
  iprop(∃ (ks : List Nat) (r a : w64),
    structFieldRef client.stmCount go!"puts" cnt ↦ W64 (ks.length : Int) ∗
    structFieldRef client.stmCount go!"runs" cnt ↦ r ∗
    structFieldRef client.stmCount go!"audits" cnt ↦ a ∗
    stmToks (Gg := hG.goose_globalGS) γt ks ∗ monoNatLbOwn γm ks.length)

theorem stmCountInv_close (γm γt : GName) (cnt : Loc) (ks : List Nat) (p r a : w64) (hp : p = W64 (ks.length : Int)) :
    structFieldRef client.stmCount go!"puts" cnt ↦ p ∗ structFieldRef client.stmCount go!"runs" cnt ↦ r ∗
      structFieldRef client.stmCount go!"audits" cnt ↦ a ∗ stmToks (Gg := hG.goose_globalGS) γt ks ∗
      monoNatLbOwn γm ks.length ⊢ stmCountInv (GF := GF) γm γt cnt := by
  subst hp
  iintro H
  iunfold stmCountInv
  iexists ks, r, a
  iexact H

variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- The loops' handle on the counters (persistent). -/
def isStmCount (γm γt : GName) (cnt : Loc) : IProp GF :=
  iprop(∃ γ, sync.isMutex γ (structFieldRef client.stmCount go!"mu" cnt) (stmCountInv γm γt cnt))

instance isStmCount_persistent (γm γt : GName) (cnt : Loc) : Persistent (isStmCount (GF := GF) γm γt cnt) := by
  unfold isStmCount
  infer_instance

theorem isStmCount_alloc (γm γt : GName) (cnt : Loc) (E : CoPset) :
    cnt ↦ zero_val client.stmCount ∗ monoNatLbOwn γm 0 ⊢ |={E}=> isStmCount (GF := GF) γm γt cnt := by
  iintro ⟨H, #Hlb⟩
  iStructNamed H
  iunfold isStmCount
  iapply sync.init_Mutex (stmCountInv γm γt cnt) E _ $$ mu
  inext
  let z := zero_val client.stmCount
  iapply stmCountInv_close γm γt cnt [] z.puts' z.runs' z.audits' rfl
  iframe puts runs audits Hlb
  iunfold stmToks
  iempintro

/-- **The workload on an STM client**: a client for the prefix `st/` whose callers see it through `stmView`, and the
workload's invariant (persistent). -/
def isStmClient [EtcdModel GF] [go_etcd_io.etcd.client.v3.concurrency.Assumptions] (cl : Loc) (γ γm γt : GName) :
    IProp GF :=
  iprop(isEtcdSTMClient (stmView γ) cl stmPfx ∗ etcdReached (W64 0) ∗
    stmInv (Gg := hG.goose_globalGS) γ γm γt)

instance isStmClient_persistent [EtcdModel GF] [go_etcd_io.etcd.client.v3.concurrency.Assumptions] (cl : Loc)
    (γ γm γt : GName) : Persistent (isStmClient (GF := GF) cl γ γm γt) := by
  unfold isStmClient; infer_instance

end counts

/-! ## The orchestrator's share (global) -/

section shares
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

/-- **The stm workload's orchestrator share at the endpoints `eps`** (`RunSTM.spec`'s): the members' addresses, and the
prefix `st/` with its owner's half, empty at the start `σ₀`. The KV's invariant and `1 < log0.length` are for reads that
answer from the past (`stmClient_of_new`). -/
def stmShare (eps : List GoString) : IProp GF :=
  iprop(∃ (Γ : DistView) (γ γh : GName) (σ₀ : KVState) (γr : ServerRaftNames),
    ⌜Γ.auth = false ∧ σ₀.compacted = 0 ∧ σ₀.base.kvs = [] ∧ 1 ≤ σ₀.rev ∧ 1 < Γ.kv.log0.length⌝ ∗ membersAt eps Γ ∗
    kvInv γr Γ.kv ∗ kvPfxH Γ.kv stmPfx γ (fun _ => True) γh σ₀ ∗
    ghostVar γ (1 : Qp).half ([] : List EtcdKv))

end shares

end etcd_dist_client
end EtcdGrove
end Perennial

end
