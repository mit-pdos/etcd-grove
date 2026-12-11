/- Lean-first (no Rocq counterpart).

**S0a, the gate (coordinator-E #92 7581036089, scope #84 7581368028).** One concrete run's keep slot `srvK` (with
code's writers `SW = SW'`) at one `P := compPK …`, meeting the slot laws of `I_comp_laws` at once:
`compSWAlloc.law` (so `memBootFK.law`, through `memBootFK_compPK`), `compSrvCrash.law`, `compSrvBorn.law`; the slot's
allocation at a restart's arm (ii) (`memBootR.law`'s slot half, `s0_allocII`); and the shape check that arm (ii) gives
exactly `compCrashPreRaft.law`'s inputs (`s0_preRaftShape`). No `sorry`, no axiom.

The slot is an invariant shared by the keep and code (`srvKeepInv`'s pattern, `SrvKeep.lean`): its open side holds a
later credit and the arms (`s0Arms`, the four arms `compSrvCrash.law` returns, word for word), its closed side the
generation's `crashed` and the slot's token. The crash opens it with the token (the keep's), takes the credit out
from under the later, strips the arms' later with it and closes it on the closed side. Code writes the slot by
opening it while not crashed, with a credit for the content it puts back (`s0_write`). `compSrvBorn.law` holds because
arms (iii)/(iii′) hold the slot's half of the generation's not-born mark (S0 finding 12), which its premise refutes.

**P7 (#92 7607355847): the slot's phase.** Code could not tell the slot's arm (i) from arm (iii′) before
`newRaftNode` (D7, #92 7606781355): the two hold the same exclusive resources. The slot now keeps a phase ghost
(`S0Ph`, `srvKeepPh`'s pattern), half in the slot and half with code (`s0SW`, `s0SW'`): `.fresh x` (arms (iii) and
(iii′), at the arm `x`), `.image` (arm (ii)), `.raft` (arm (i)). Arms (iii) and (iii′) share a phase; a token
`s0CrN γs`, code's from the allocation until `Create`'s end and the slot's from then on, tells them apart. The two
ghost names are derived from the slot's token name `γs` (`s0PhN`, `s0CrN`): `compSWAlloc.law`'s `SW L γs` and the
custody's `srvK N n` name the slot only through `γs`. The crash side ignores code's half (`s0Body_arms`): what the
crash laws return, `s0Arms`, is unchanged, and so is every law's text.

**S0 note** (coordinator-E #84 7583160309): `gapL_revLost` (a premise false at every choice of names: a closed
entailment from a discarded ghost variable to a lower bound) made `compCrashPreRaft.law` and `compCrashCreated.law`
vacuously true; S0's concrete-`P` gate exists to catch exactly that; M′ (d4-integ) removed it.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartGlue

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (WalAbs DataCl)

/-- The S0 slot's invariant namespace. -/
abbrev s0SlotN : Namespace := nroot .@ "etcdS0Slot"

/-- It is in the slot laws' mask. -/
theorem s0SlotN_sub_robustMask : (↑s0SlotN : CoPset) ⊆ ⊤ \ ↑memberRobustN := by
  unfold s0SlotN memberRobustN
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h' => ndot_ne_disjoint nroot
    (by decide : "etcdS0Slot" ≠ "etcdMemberRobust") p ⟨hp, h'⟩⟩

section s0

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- **The slot's four arms** at the generation `L` and the stores' names `n` (`compSrvCrash.law`'s output, with the
member's WAL area predicate `walA` for `P.walA`): (i) raft's durability keep; (ii) raft's state before `newRaftNode`
with arm (ii)'s WAL side `compArmII`; (iii) raft never started, the WAL not created; (iii′) the WAL created.
(Finding 9 (a), coordinator-E #84 7584437000) Arms (ii), (iii), (iii′) hold the not-born raft state's receipt whole and
unlent; arm (i) the birth mark or the receipt's lent half. (P7) Unchanged: what the slot gives the crash; the slot's
invariant keeps them by phase (`s0Body`). -/
def s0Arms (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (n : CompRN etcdDistGF) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop((∃ (γn : SrvRaft) (νk : WalNamesK etcdDistGF) (h : WalH etcdDistGF), ⌜γn.cl = C.γ.cl ∧ γn.snapLoc id = C.γ.snapLoc id ∧ walA L h.toWalA⌝ ∗
        ⌜h.toWalA = n.a⌝ ∗ Perennial.EtcdGrove.Robust.walHdlCur n.γhw n.γhw2 h ∗
        srvDurKeep γn id νk h ∗ srvWalKeep h ∗
        (Perennial.EtcdGrove.Robust.walBornG n.γbn ∨
          Perennial.EtcdGrove.Robust.walHdlS n.γhw h ∗ ghostVar n.γrl (1 : Qp).half true)) ∨
      (∃ (S : RaftState) (x : CrashNames), raftState C.γ.cl id S ∗ nodeCrashTok C.γ.cl id x ∗
        compArmII C id n S ∗ ghostVar n.γrl (1 : Qp) false) ∨
      (∃ x : CrashNames, nodeCrashTok C.γ.cl id x ∗ Perennial.EtcdGrove.Robust.walHdlQ n.γhw ∗
        Perennial.EtcdGrove.Robust.walHdlQ n.γhw2 ∗ Perennial.EtcdGrove.Robust.walUnbornH n.γbn ∗ ghostVar n.γrl (1 : Qp) false) ∨
      (∃ (x : CrashNames) (h : WalH etcdDistGF), nodeCrashTok C.γ.cl id x ∗ compArmCreated n h ∗
        Perennial.EtcdGrove.Robust.walUnbornH n.γbn ∗ ghostVar n.γrl (1 : Qp) false))

/-! ### The slot's phase (P7, #92 7607355847) -/

/-- (#92 7607355847, P7) **The slot's phase**, half in the slot and half with code: `.fresh x`, a first start before
`newRaftNode` at the arm `x` (arms (iii) and (iii′)); `.image`, a restart before `newRaftNode` (arm (ii)); `.raft`,
after it (arm (i)). Why: arms (i) and (iii′) hold the same exclusive resources, so only a phase code holds tells them
apart (D7, #92 7606781355); `newRaftNode` runs once, after `Create` (`bootstrap.go:233`, `:647`). The fresh phase
carries the arm `x`, which `newRaftNode`'s lend names before it runs (`compRNLend`). -/
inductive S0Ph | raft | image (S : RaftState) | fresh (x : CrashNames)

instance S0Ph.countable : Pos.Countable S0Ph :=
  .ofInjective (fun
      | .raft => Pos.Countable.encode (none : Option (RaftState ⊕ List GName))
      | .image S => Pos.Countable.encode (some (Sum.inl S : RaftState ⊕ List GName))
      | .fresh x => Pos.Countable.encode (some (Sum.inr x.toList : RaftState ⊕ List GName)))
    (by
      rintro (_ | S | x) (_ | S' | y) h <;> have h := Pos.encode_inj h <;> simp only [Option.some.injEq,
        reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at h
      · rfl
      · rw [h]
      · rw [CrashNames.toList_inj h])

/-- A pairing of names (`(a + b)² + a`), which `s0Dec₁`/`s0Dec₂` invert. -/
def s0Enc (a b : Nat) : Nat := (a + b) * (a + b) + a

/-- The pairing's first component. -/
def s0Dec₁ (m : Nat) : Nat := m - Nat.sqrt m * Nat.sqrt m

/-- The pairing's second component. -/
def s0Dec₂ (m : Nat) : Nat := Nat.sqrt m - s0Dec₁ m

theorem s0_sqrt_eq {k m : Nat} (h1 : k * k ≤ m) (h2 : m < (k + 1) * (k + 1)) : Nat.sqrt m = k := by
  have hs1 := Nat.sqrt_le m
  have hs2 := Nat.lt_succ_sqrt m
  simp only [Nat.succ_eq_add_one] at hs2
  rcases Nat.lt_trichotomy (Nat.sqrt m) k with h | h | h
  · have := Nat.mul_self_le_mul_self (Nat.succ_le_of_lt h)
    simp only [Nat.succ_eq_add_one] at this
    omega
  · exact h
  · have := Nat.mul_self_le_mul_self (Nat.succ_le_of_lt h)
    simp only [Nat.succ_eq_add_one] at this
    omega

theorem s0_sqrt_enc (a b : Nat) : Nat.sqrt (s0Enc a b) = a + b := by
  unfold s0Enc
  generalize hs : a + b = s
  have ha : a ≤ s := by omega
  apply s0_sqrt_eq
  · omega
  · have e : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    omega

theorem s0Dec₁_enc (a b : Nat) : s0Dec₁ (s0Enc a b) = a := by
  unfold s0Dec₁
  rw [s0_sqrt_enc]
  unfold s0Enc
  omega

theorem s0Dec₂_enc (a b : Nat) : s0Dec₂ (s0Enc a b) = b := by
  unfold s0Dec₂
  rw [s0Dec₁_enc, s0_sqrt_enc]
  omega

theorem s0_le_foldr_max : ∀ (l : List Nat) (k : Nat), k ∈ l → k ≤ l.foldr max 0
  | [], _, h => by simp at h
  | x :: xs, k, h => by
    simp only [List.mem_cons] at h
    simp only [List.foldr_cons]
    rcases h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (s0_le_foldr_max xs k h) (Nat.le_max_right _ _)

/-- Every name has infinitely many names pairing it first: a token's name can be allocated with a given first
component. -/
theorem s0Dec₁_infinite (c : Nat) : PredInfinite (fun γ : GName => s0Dec₁ γ = c) := by
  intro xs
  refine ⟨s0Enc c (xs.foldr max 0 + 1), s0Dec₁_enc _ _, ?_⟩
  intro hm
  have h1 := s0_le_foldr_max xs _ hm
  have h2 := Nat.le_mul_self (c + (xs.foldr max 0 + 1))
  unfold s0Enc at h1
  omega

/-- (P7) **The phase's name, derived from the slot's token name `γs`**. Why derived: `compSWAlloc.law`'s writer
`SW L γs` and the custody's slot `srvK N n` meet only at `γs` (`n.γs`), and `CompRN` has no field for it. -/
def s0PhN (γs : GName) : GName := s0Dec₁ (s0Dec₁ (s0Dec₁ (s0Dec₁ γs)))

/-- (#92 (C), E OK 7615988469 Q2) **Arm (ii)'s WAL stage's name** (`BrSt`), derived from `γs` beside the phase's (its
own name, not riding in the phase). -/
def s0BrN (γs : GName) : GName := s0Dec₂ (s0Dec₁ (s0Dec₁ (s0Dec₁ γs)))

/-- (#92 D12/P12) **The arm mark's name**, derived from `γs` (beside the phase's). -/
def s0ArmN (γs : GName) : GName := s0Dec₂ (s0Dec₁ (s0Dec₁ γs))

/-- (P7) **The creation token's name**, derived from `γs`: code holds the token at a first start until `Create`'s
end (`s0_btfSlotAcc` hands it to the slot), the slot from then on, and from the allocation at a restart. -/
def s0CrN (γs : GName) : GName := s0Dec₂ (s0Dec₁ γs)

/-- (#92 D12/P12) **The slot's arm mark** (persistent): the raft vacancy's arm `x` the slot was allocated at (its crash
token's, `compSWAlloc.law`'s `x`), minted with the names. Code's fresh writer `s0SW` carries it, so a lent first start
ties its vacancy's arm (compK's `.fresh` row `L.Vx`) to the phase's arm the lend names (`s0ArmMark_agree`): the
crash token itself, under the slot's later, is not timeless. Stored as the arm's names' list (`CrashNames.toList`,
injective). -/
def s0ArmMark (γs : GName) (x : CrashNames) : IProp etcdDistGF :=
  dghostVar (s0ArmN γs) DFrac.discard x.toList

instance s0ArmMark_persistent (γs : GName) (x : CrashNames) : Persistent (s0ArmMark γs x) := by
  unfold s0ArmMark; infer_instance

theorem s0ArmMark_agree (γs : GName) (x x' : CrashNames) :
    s0ArmMark γs x ∗ s0ArmMark γs x' ⊢ ⌜x = x'⌝ := by
  unfold s0ArmMark
  iintro ⟨H1, H2⟩
  icases dghostVar_agree (s0ArmN γs) _ _ _ _ $$ H1 H2 with %h
  ipureintro; exact CrashNames.toList_inj h

/-- **Arm (i)** (`s0Arms`'s first disjunct). -/
def s0Arm1 (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (n : CompRN etcdDistGF) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(∃ (γn : SrvRaft) (νk : WalNamesK etcdDistGF) (h : WalH etcdDistGF), ⌜γn.cl = C.γ.cl ∧ γn.snapLoc id = C.γ.snapLoc id ∧ walA L h.toWalA⌝ ∗
        ⌜h.toWalA = n.a⌝ ∗ Perennial.EtcdGrove.Robust.walHdlCur n.γhw n.γhw2 h ∗
        srvDurKeep γn id νk h ∗ srvWalKeep h ∗
        (Perennial.EtcdGrove.Robust.walBornG n.γbn ∨
          Perennial.EtcdGrove.Robust.walHdlS n.γhw h ∗ ghostVar n.γrl (1 : Qp).half true))

/-- (#92 S0 pin (B), E OK 7615765770) **Arm (ii) at raft's state `S`** (the image phase names it, `S0Ph.image S`).
(#92 P-SlotR (a), E OK 7616101108) With the slot's arm mark at its crash token's arm (`s0ArmMark n.γs x`), which ties
the restart lend's arm to the token (`compLendR`). -/
def s0Arm2At (C : MemberCl) (id : w64) (L : GooseLocalGS etcdDistGF) (n : CompRN etcdDistGF) (S : RaftState) :
    IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  -- (#92 7616101108) the arm `x` marked; (#92 (C), E OK 7615988469) the WAL side at the slot's half of the stage `st`
  iprop(∃ (x : CrashNames) (st : BrSt), s0ArmMark n.γs x ∗ raftState C.γ.cl id S ∗ nodeCrashTok C.γ.cl id x ∗
        ghostVar (s0BrN n.γs) (1 : Qp).half st ∗ compArmIIAt C id n S st ∗ ghostVar n.γrl (1 : Qp) false)

/-- **Arm (ii)** (`s0Arms`'s second disjunct). -/
def s0Arm2 (C : MemberCl) (id : w64) (L : GooseLocalGS etcdDistGF) (n : CompRN etcdDistGF) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(∃ (S : RaftState) (x : CrashNames), raftState C.γ.cl id S ∗ nodeCrashTok C.γ.cl id x ∗
        compArmII C id n S ∗ ghostVar n.γrl (1 : Qp) false)

/-- **Arm (iii) at the arm `x`** (`s0Arms`'s third disjunct, its existential fixed). -/
def s0ArmU (C : MemberCl) (id : w64) (L : GooseLocalGS etcdDistGF) (n : CompRN etcdDistGF) (x : CrashNames) :
    IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(nodeCrashTok C.γ.cl id x ∗ Perennial.EtcdGrove.Robust.walHdlQ n.γhw ∗
        Perennial.EtcdGrove.Robust.walHdlQ n.γhw2 ∗ Perennial.EtcdGrove.Robust.walUnbornH n.γbn ∗
        ghostVar n.γrl (1 : Qp) false)

/-- **Arm (iii′)'s body at the arm `x` and the handle `h`** (`s0Arms`'s fourth disjunct, its existentials fixed). -/
def s0Arm3 (C : MemberCl) (id : w64) (L : GooseLocalGS etcdDistGF) (n : CompRN etcdDistGF) (x : CrashNames)
    (h : WalH etcdDistGF) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(nodeCrashTok C.γ.cl id x ∗ compArmCreated n h ∗ Perennial.EtcdGrove.Robust.walUnbornH n.γbn ∗
    ghostVar n.γrl (1 : Qp) false)

/-- (P7) **The arm at a phase, once the creation token is the slot's**: `.raft`, arm (i); `.image`, arm (ii) with the
member's saved mark `walSaved N.γwf md` (`memBootR.law` takes it: the image is saved), which a first start's code
refutes (`s0SW_fresh`); `.fresh x`, arm (iii′) at `x`. -/
def s0ArmAt (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) : S0Ph → IProp etcdDistGF
  | .raft => s0Arm1 C id walA L n
  | .image S => letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      iprop(s0Arm2At C id L n S ∗ ∃ md, Perennial.EtcdGrove.Robust.walSaved N.γwf md)
  | .fresh x => iprop(∃ h, s0Arm3 C id L n x h)

/-- (#92 7607355847, P7) **The slot's content**: the slot's half of the phase (at `s0PhN n.γs`) and the arm it names.
Either arm (iii) at the fresh phase's arm `x`, while code holds the creation token `s0CrN n.γs`; or the token is the
slot's, and the arm is the phase's (`s0ArmAt`). Why the token: arms (iii) and (iii′) share the fresh phase (the phase
moves only at `newRaftNode`, when code holds its half), and `Create`'s end, which moves (iii) to (iii′), gets nothing
back from the accessor it runs (`btfSlotAcc` closes at `emp`): code gives the token, and keeps its half for the lend. -/
def s0Body (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop((∃ x : CrashNames, ghostVar (s0PhN n.γs) (1 : Qp).half (S0Ph.fresh x) ∗ s0ArmU C id L n x) ∨
    (token (GF := etcdDistGF) (s0CrN n.γs) ∗
      ∃ ph : S0Ph, ghostVar (s0PhN n.γs) (1 : Qp).half ph ∗ s0ArmAt C id walA L N n ph))

/-- **The run's keep slot** (S0a's `srvK`): the invariant, open (a credit and the content `s0Body`) or closed (the
generation's `crashed` and the slot's token `n.γs`). (#92 7607355847, P7) The open side was `£ 1 ∗ s0Arms …`; it is
now `s0Body`, the arms by the phase, of which code holds the other half (`s0SW`, `s0SW'`). -/
def s0SrvK (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  inv s0SlotN iprop((£ 1 ∗ s0Body C id walA L N n) ∨ (crashed (hC := L.goose_crashGS) ∗ token (GF := etcdDistGF) n.γs))

/-- **Code's writer before `newRaftNode`** (S0a's `SW`, the custody's `dir`): (#92 7607355847, P7) code's half of the
slot's phase at the token's name `γs`: `.image` at a restart, or `.fresh x` with the creation token at a first start.
It was the slot itself at some stores' names (`∃ N n, ⌜n.γs = γs⌝ ∗ s0SrvK …`), which the custody now names at `n`
(P1's `compKCtx`). -/
def s0SW (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (γs : GName) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  -- (#92 (C)) at a restart, code's half of arm (ii)'s WAL stage, closed (the restart contract opens it)
  iprop((∃ S : RaftState, ghostVar (s0PhN γs) (1 : Qp).half (S0Ph.image S) ∗
      ghostVar (s0BrN γs) (1 : Qp).half BrSt.closed) ∨
    ∃ x : CrashNames, ghostVar (s0PhN γs) (1 : Qp).half (S0Ph.fresh x) ∗ token (GF := etcdDistGF) (s0CrN γs) ∗
      -- (#92 D12/P12) the slot's arm mark at the phase's arm
      s0ArmMark γs x)

/-- (#92 7607355847, P7) **Code's writer after `newRaftNode`** (S0a's `SW'`, the custody's `run`): code's half of the
phase at `.raft` (`compLend` moves it there). -/
def s0SW' (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (γs : GName) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(ghostVar (s0PhN γs) (1 : Qp).half S0Ph.raft)

instance s0SrvK_persistent (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) :
    Persistent (s0SrvK C id walA L N n) := by
  unfold s0SrvK; infer_instance

/-- S0a's `P`: `compPK` at the slot `s0SrvK` and its writers. -/
abbrev s0P (C : MemberCl) (id : w64) (cl : DataClF etcdDistGF)
    (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop) (dd : GoString)
    (rows : GooseLocalGS etcdDistGF → ImgRowsK etcdDistGF)
    (Bt : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (BtF : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → List (List w8) → IProp etcdDistGF) : CompP etcdDistGF :=
  compPK C cl walA id dd rows Bt BtF (s0SrvK C id walA) (s0SW C id walA) (s0SW' C id walA)

/-- **The content gives the crash's arms** (code's half is not needed: the slot's half and the token are dropped). -/
theorem s0Body_arms (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) :
    s0Body C id walA L N n ⊢ s0Arms C id walA L n := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  unfold s0Body s0Arms
  iintro (⟨%x, -, Ha⟩ | ⟨-, %ph, -, Ha⟩)
  · unfold s0ArmU
    iright; iright; ileft
    iexists x
    iexact Ha
  · cases ph with
    | raft =>
      unfold s0ArmAt s0Arm1
      ileft; iexact Ha
    | image S =>
      unfold s0ArmAt s0Arm2At
      icases Ha with ⟨⟨%x, %st, -, HrS, Htk, -, Hw, Hrl⟩, -⟩
      iright; ileft; iexists S, x; iframe HrS Htk Hrl
      iapply compArmIIAt_arm $$ Hw
    | fresh x =>
      unfold s0ArmAt s0Arm3
      icases Ha with ⟨%h, Ha⟩
      iright; iright; iright
      iexists x, h
      iexact Ha

/-- **The slot's names allocated** (P7): the token's name `γs`, with the phase whole at `s0PhN γs` and the creation
token at `s0CrN γs`. -/
theorem s0_names_alloc (L : GooseLocalGS etcdDistGF) (ph : S0Ph) (x : CrashNames) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ |==> ∃ γs : GName, ghostVar (s0PhN γs) (1 : Qp) ph ∗ token (GF := etcdDistGF) (s0CrN γs) ∗
      token (GF := etcdDistGF) γs ∗ s0ArmMark γs x ∗ ghostVar (s0BrN γs) (1 : Qp) BrSt.closed := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  imod ghostVar_alloc (GF := etcdDistGF) ph with ⟨%γph, Hph⟩
  imod ghostVar_alloc (GF := etcdDistGF) BrSt.closed with ⟨%γbr, Hbr⟩
  imod token_alloc (GF := etcdDistGF) with ⟨%γc, Hc⟩
  imod dghostVar_alloc (GF := etcdDistGF) x.toList with ⟨%γa, Ha⟩
  imod dghostVar_persist γa (1 : Qp) x.toList $$ Ha with #Ha
  imod token_alloc_strong (GF := etcdDistGF) (fun γ => s0Dec₁ γ = s0Enc (s0Enc (s0Enc γph γbr) γa) γc) (s0Dec₁_infinite _)
    with ⟨%γs, %hγs, Hs⟩
  imodintro
  iexists γs
  have h1 : s0PhN γs = γph := by unfold s0PhN; rw [hγs, s0Dec₁_enc, s0Dec₁_enc, s0Dec₁_enc]
  have h4 : s0BrN γs = γbr := by unfold s0BrN; rw [hγs, s0Dec₁_enc, s0Dec₁_enc, s0Dec₂_enc]
  have h2 : s0CrN γs = γc := by unfold s0CrN; rw [hγs, s0Dec₂_enc]
  have h3 : s0ArmN γs = γa := by unfold s0ArmN; rw [hγs, s0Dec₁_enc, s0Dec₂_enc]
  unfold s0ArmMark
  rw [h1, h2, h3, h4]
  iframe Hph Hc Hs Ha Hbr

/-- **The slot's invariant allocated** from a credit and its content. -/
theorem s0_inv_alloc (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (E : CoPset) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ £ 1 -∗ s0Body C id walA L N n ={E}=∗ s0SrvK C id walA L N n := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro Hlc Hb
  unfold s0SrvK
  iapply inv_alloc s0SlotN E
  inext
  ileft
  iframe Hlc Hb

/-- **The slot opened at the crash**: the keep's token and the generation's `crashed` give the content; the slot is
closed on its crashed side. -/
theorem s0_open_crash (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ s0SrvK C id walA L N n -∗ token (GF := etcdDistGF) n.γs -∗ crashed (hC := L.goose_crashGS) ={⊤ \ ↑memberRobustN}=∗
      s0Body C id walA L N n := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hinv Htk #Hcr
  unfold s0SrvK
  imod inv_acc s0SlotN_sub_robustMask $$ Hinv with ⟨Hb, Hclose⟩
  icases later_or.1 $$ Hb with (Hb | ⟨-, >Htk'⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Htk Htk'
  icases Hb with ⟨>Hlc, Hb⟩
  imod Hclose $$ [Htk] with -
  · inext
    iright
    iframe Hcr Htk
  imod lc_fupd_elim_later (E := ⊤ \ ↑memberRobustN) $$ Hlc Hb with Hb
  iexact Hb

/-- **Code writes the slot** (while not crashed, a credit for the content it puts back): any update of the content. -/
theorem s0_write (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (E : CoPset) (hE : ↑s0SlotN ⊆ E)
    (R : IProp etcdDistGF) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ s0SrvK C id walA L N n -∗ notCrashed (hC := L.goose_crashGS) -∗ £ 1 -∗
      (s0Body C id walA L N n ={E \ ↑s0SlotN}=∗ s0Body C id walA L N n ∗ R) ={E}=∗
      notCrashed (hC := L.goose_crashGS) ∗ R := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hinv Hnc Hlc Hup
  unfold s0SrvK
  imod inv_acc hE $$ Hinv with ⟨Hb, Hclose⟩
  icases later_or.1 $$ Hb with (Hb | ⟨>Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases Hb with ⟨>Hlc0, Hb⟩
  imod lc_fupd_elim_later (E := E \ ↑s0SlotN) $$ Hlc0 Hb with Hb
  imod Hup $$ Hb with ⟨Hb, HR⟩
  imod Hclose $$ [Hlc Hb] with -
  · inext
    ileft
    iframe Hlc Hb
  imodintro
  iframe Hnc HR

/-- **`compSWAlloc.law` at S0a's slot** (arm (iii): the crash token, the slot's quarter of the unchosen handle, its
half of the not-born mark and (finding 9 (a)) the receipt, whole and unlent). (P7) At the fresh phase at the arm `x`;
code's writer is its half of the phase and the creation token. -/
theorem s0_compSWAlloc (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop) :
    compSWAlloc.law C id (s0SrvK C id walA) (s0SW C id walA) := by
  intro L N n x
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro Htk Hub Hhq Hhq2 Hrl Hlc
  imod s0_names_alloc L (S0Ph.fresh x) x with ⟨%γs, Hph, Hc, Hs, #Hm, -⟩
  icases (ghostVar_split_half (GF := etcdDistGF) (s0PhN γs) (1 : Qp) (S0Ph.fresh x)).1 $$ Hph with ⟨Hp1, Hp2⟩
  imod s0_inv_alloc C id walA L N { n with γs := γs } (⊤ \ ↑memberRobustN) $$ Hlc [Htk Hub Hhq Hhq2 Hrl Hp1]
    with #Hinv
  · unfold s0Body
    ileft
    iexists x
    iframe Hp1
    unfold s0ArmU
    iframe Htk Hhq Hhq2 Hub Hrl
  imodintro
  iexists γs
  iframe Hinv Hs
  unfold s0SW
  iright
  iexists x
  iframe Hp2 Hc Hm

/-- **`compSrvCrash.law` at S0a's `P`**: the slot opened at the crash. -/
theorem s0_compSrvCrash (C : MemberCl) (id : w64) (cl : DataClF etcdDistGF)
    (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop) (dd : GoString)
    (rows : GooseLocalGS etcdDistGF → ImgRowsK etcdDistGF)
    (Bt : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (BtF : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → List (List w8) → IProp etcdDistGF) :
    compSrvCrash.law C id (s0P C id cl walA dd rows Bt BtF) := by
  intro L N n
  dsimp only [s0P, compPK]
  iintro Hk Htk Hcr
  imod s0_open_crash C id walA L N n $$ Hk Htk Hcr with Hb
  ihave Ha := s0Body_arms C id walA L N n $$ Hb
  iunfold s0Arms at Ha
  imodintro
  iexact Ha

/-- **`compSrvBorn.law` at S0a's `P`**: arms (iii)/(iii′) hold the slot's half of the not-born mark, which the
premise `Q` refutes (S0 finding 12); arms (i)/(ii) are returned with `Q`. -/
theorem s0_compSrvBorn (C : MemberCl) (id : w64) (cl : DataClF etcdDistGF)
    (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop) (dd : GoString)
    (rows : GooseLocalGS etcdDistGF → ImgRowsK etcdDistGF)
    (Bt : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (BtF : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → List (List w8) → IProp etcdDistGF) :
    compSrvBorn.law C id (s0P C id cl walA dd rows Bt BtF) := by
  intro L N n Q hQ
  dsimp only [s0P, compPK]
  iintro HQ Hk Htk Hcr
  imod s0_open_crash C id walA L N n $$ Hk Htk Hcr with Hb
  ihave Ha := s0Body_arms C id walA L N n $$ Hb
  unfold s0Arms
  icases Ha with (Ha | Ha | ⟨%x, -, -, -, Hsl, -⟩ | ⟨%x, %h, -, -, Hsl, -⟩)
  · imodintro; iframe HQ; ileft; iexact Ha
  · imodintro; iframe HQ; iright; iexact Ha
  · iexfalso; iapply hQ; iframe HQ Hsl
  · iexfalso; iapply hQ; iframe HQ Hsl

/-- **`memBootFK.law` at S0a's `P`** (`memBootFK_compPK` over `s0_compSWAlloc`). -/
theorem s0_memBootFK (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (cl : DataClF etcdDistGF) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop) (dd : GoString)
    (rows : GooseLocalGS etcdDistGF → ImgRowsK etcdDistGF)
    (Bt : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (BtF : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → List (List w8) → IProp etcdDistGF) :
    memBootFK.law C cfg id (s0P C id cl walA dd rows Bt BtF) :=
  memBootFK_compPK C cfg id cl walA dd rows Bt BtF (s0SrvK C id walA) (s0SW C id walA) (s0SW' C id walA)
    (s0_compSWAlloc C id walA) (fun L N n => s0SrvK_persistent C id walA L N n)

/-- **The slot allocated at a restart's arm (ii)** (`memBootR.law`'s slot half): raft's state given to the code
(`compRestI`'s), its crash token, and arm (ii)'s WAL side (not opened: the tie at the boot's read history, the
slot's quarter of the unchosen handle), and (finding 9 (a)) the receipt whole and unlent (`memBootR.law` takes it).
(P7) At the image phase, with the member's saved mark (`memBootR.law` takes `walSaved N.γwf md`), the creation token
the slot's; code's writer is its half of the phase. (#92 P-SlotR (b), E OK 7616101108) Code also gets the slot's
arm mark at `x` (`s0ArmMark γs x`, the slot's arm (ii) holds it too), for the restart lend's arm (`compLendR`). -/
theorem s0_allocII (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (S : RaftState) (x : CrashNames)
    (md : Perennial.EtcdGrove.Robust.WalMeta) (E : CoPset) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ £ 1 -∗ raftState C.γ.cl id S -∗ nodeCrashTok C.γ.cl id x -∗ compArmIIAt C id n S BrSt.closed -∗
      ghostVar n.γrl (1 : Qp) false -∗ Perennial.EtcdGrove.Robust.walSaved N.γwf md ={E}=∗
      ∃ γs : GName, s0SrvK C id walA L N { n with γs := γs } ∗ token (GF := etcdDistGF) γs ∗
        s0SW C id walA L γs ∗ s0ArmMark γs x := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro Hlc HrS Htk Hw Hrl Hsv
  imod s0_names_alloc L (S0Ph.image S) x with ⟨%γs, Hph, Hc, Hs, #Hm, Hbr⟩
  icases (ghostVar_split_half (GF := etcdDistGF) (s0PhN γs) (1 : Qp) (S0Ph.image S)).1 $$ Hph with ⟨Hp1, Hp2⟩
  icases (ghostVar_split_half (GF := etcdDistGF) (s0BrN γs) (1 : Qp) BrSt.closed).1 $$ Hbr with ⟨Hb1, Hb2⟩
  imod s0_inv_alloc C id walA L N { n with γs := γs } E $$ Hlc [HrS Htk Hw Hrl Hsv Hp1 Hc Hb1] with #Hinv
  · unfold s0Body
    iright
    iframe Hc
    iexists S0Ph.image S
    iframe Hp1
    unfold s0ArmAt s0Arm2At
    isplitl [HrS Htk Hw Hrl Hb1]
    · iexists x, BrSt.closed
      iframe Hm HrS Htk Hrl Hb1
      iExactEq Hw
      rfl
    · iexists md
      iexact Hsv
  imodintro
  iexists γs
  iframe Hinv Hs Hm
  unfold s0SW
  ileft
  iexists S
  iframe Hp2 Hb2

/-- **The shape check** (E's S0a item): arm (ii) as the slot laws return it is exactly `compCrashPreRaft.law`'s
input: raft's state, the arm's crash token at the crashed generation, and `compArmII`; (finding 9 (a)) beside the
receipt, whole and unlent, which `I_comp_crash` spends refuting a lent member invariant. -/
theorem s0_preRaftShape (C : MemberCl) (id : w64) (L : GooseLocalGS etcdDistGF) (n : CompRN etcdDistGF)
    (S : RaftState) (x : CrashNames) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    raftState C.γ.cl id S ∗ nodeCrashTok C.γ.cl id x ∗ compArmII C id n S ∗ ghostVar n.γrl (1 : Qp) false ⊢
      (raftState C.γ.cl id S ∗
        (letI : CrashGS etcdDistGF := (atCtx L).goose_crashGS; nodeCrashTok C.γ.cl id x) ∗
        compArmII C id n S) ∗ ghostVar n.γrl (1 : Qp) false := by
  iintro ⟨HrS, Htk, Hw, Hrl⟩
  iframe HrS Htk Hw Hrl

/-- **S0a**: the slot laws at one `P`. -/
theorem s0_gate (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (cl : DataClF etcdDistGF) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop) (dd : GoString)
    (rows : GooseLocalGS etcdDistGF → ImgRowsK etcdDistGF)
    (Bt : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (BtF : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → List (List w8) → IProp etcdDistGF) :
    compSWAlloc.law C id (s0SrvK C id walA) (s0SW C id walA) ∧
    compSrvCrash.law C id (s0P C id cl walA dd rows Bt BtF) ∧
    compSrvBorn.law C id (s0P C id cl walA dd rows Bt BtF) ∧
    memBootFK.law C cfg id (s0P C id cl walA dd rows Bt BtF) :=
  ⟨s0_compSWAlloc C id walA, s0_compSrvCrash C id cl walA dd rows Bt BtF,
    s0_compSrvBorn C id cl walA dd rows Bt BtF, s0_memBootFK C cfg id cl walA dd rows Bt BtF⟩

end s0

end Robust
end etcd_dist
end EtcdGrove
end Perennial
